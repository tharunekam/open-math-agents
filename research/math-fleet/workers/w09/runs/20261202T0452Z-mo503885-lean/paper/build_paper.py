from pathlib import Path
import subprocess
import hashlib
import json
import re
import tempfile
import shutil

out = Path(__file__).resolve().parent
source = out / 'proof.md'
raw = source.read_text()
assert hashlib.sha256(source.read_bytes()).hexdigest() == '7bdaa117b71aa3c630f7d7be1516d743b74a0005a1453c6f6ade56aed1498ed7'
body = subprocess.run(['pandoc', '--from=markdown+tex_math_dollars', '--to=latex', '--wrap=none'],
                      input=raw.split('\n', 1)[1], capture_output=True, text=True, check=True).stdout
for title in ['2. Translation overlap', '3. Rounding the overlap to a subgroup', '4. The linear estimate']:
    body = body.replace('\\subsection{' + title + '}', '\\clearpage\n\\section{' + title.split('. ',1)[1] + '}')
body = body.replace('\\subsection{1. A fractional level set}', '\\section{A fractional level set}')
body = body.replace('\\subsection{Sources}', '\\section*{Sources and authorship}')
body = body.replace(' · ', r' \(\cdot\) ')
body, changed = re.subn(
    r' c\(x\)=\\min\(\\mu\(x\),h\),\\quad r\(x\)=\\mu\(x\)-c\(x\),\\quad\s*'
    r'\\beta=\\sum r,\\quad f=c/h,\\quad F=\\sum f,\\quad\s*'
    r'a=hF=1-\\beta,\\quad \\gamma=h\\sum f\(1-f\)\.',
    lambda _: r'''\begin{gathered}
c(x)=\min(\mu(x),h),\quad r(x)=\mu(x)-c(x),\quad \beta=\sum r,\\
f=c/h,\quad F=\sum f,\quad a=hF=1-\beta,\quad \gamma=h\sum f(1-f).
\end{gathered}''', body)
assert changed == 1
preamble = r'''\documentclass[11pt]{article}
\usepackage[a4paper,margin=27mm,top=24mm,bottom=24mm]{geometry}
\usepackage{amsmath,amssymb,amsthm}
\usepackage{microtype}
\usepackage[unicode,hidelinks,pdftitle={Approximate convolution idempotents on finite groups},pdfauthor={Open Math Agents contributor tharunekam}]{hyperref}
\setlength{\parskip}{3pt plus 1pt minus 1pt}
\setlength{\parindent}{1em}
\raggedbottom
\begin{document}
\begin{center}
{\LARGE\bfseries Approximate convolution idempotents\\on finite groups\par}
\vspace{7pt}
{\normalsize A quantitative answer to MathOverflow 503885\par}
\vspace{4pt}
{\small 1 December 2026\par}
\end{center}
'''
tex = out / 'approximate-idempotents.tex'
tex.write_text(preamble + body + '\n\\end{document}\n')
pdf = out / 'approximate-idempotents.pdf'
with tempfile.TemporaryDirectory(dir=out) as temp:
    build_dir = Path(temp)
    shutil.copy2(tex, build_dir / tex.name)
    for _ in range(2):
        run = subprocess.run(['pdflatex','-interaction=nonstopmode','-halt-on-error',tex.name],
                             cwd=build_dir, capture_output=True, text=True)
        (out / 'paper-build.log').write_text(run.stdout + '\n' + run.stderr)
        if run.returncode:
            raise SystemExit(run.returncode)
    shutil.copy2(build_dir / pdf.name, pdf)
print(json.dumps({'pdf':str(pdf),'pdf_bytes':pdf.stat().st_size,
                  'pdf_sha256':hashlib.sha256(pdf.read_bytes()).hexdigest(),
                  'tex_sha256':hashlib.sha256(tex.read_bytes()).hexdigest()}))
