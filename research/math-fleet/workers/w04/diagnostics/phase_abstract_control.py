"""Build phase diagnostics from an unchanged conditional control module."""
from hashlib import sha256
from pathlib import Path
import re
import argparse

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("control", nargs="?", type=Path, default=here / "Green15ControlDiagnostic.lean")
parser.add_argument("output", nargs="?", type=Path, default=here / "phases")
args = parser.parse_args()
source = args.control.read_text(encoding="utf-8")
assert sha256(source.encode()).hexdigest() == "3d5924f7ce0dbdf2e1f27ea1d33863c75320f6988d42891fe480c3ddeefc1c8b"
markers = [
    ("after-imports", "/-! The bitmask"),
    ("initial-state-defined", "private def HasRed"),
    ("before-avoid-correct", "private lemma avoid_correct"),
    ("before-choose-compatible", "private lemma choose_compatible"),
    ("before-base-hit", "private lemma base_hit"),
    ("after-base-hit", "private lemma hits"),
    ("before-raw-sound", "private lemma raw_sound"),
    ("before-1024-word-hints", "private def splitHints"),
    ("after-1024-word-hints", "private def fallback"),
    ("after-next-action", "private lemma nextAction_sound"),
    ("before-check-sound", "private lemma check_sound"),
    ("after-check-sound", "private lemma splitClosed"),
    ("before-cut-states", "private def cutState0 :"),
    ("after-100-states", "private def cutState101 :"),
    ("after-200-states", "private def cutState201 :"),
    ("after-300-states", "private def cutState301 :"),
    ("after-400-states", "private def cutState401 :"),
    ("before-215-evidence-fields", "/-- Diagnostic input"),
    ("after-215-evidence-fields", "private theorem cutProof3 ("),
    ("before-root-join", "private theorem cutProof0 ("),
    ("after-root-join", "private def Forces"),
    ("before-endpoint", "theorem endpointCase"),
    ("after-endpoint", "end OMA.W315Gap112"),
    ("before-axiom-print", "#print axioms"),
]
markers += [("before-abstract-action-sound", "private lemma preferAction_sound"), ("before-abstract-row-sound", "private lemma actionFromRow_sound"), ("before-abstract-check-sound", "private lemma checkWith_sound"), ("after-abstract-check-sound", "private def selectFlags")]
joins=list(re.finditer(r'^private theorem cutProof(\d+) \(evidence',source,flags=re.M))
for i in (75,150,225,300,375):
    m=joins[i]
    markers.append((f'after-{i}-joins',m.group(0)))
markers.sort(key=lambda t: source.index(t[1]))
out_dir=args.output
out_dir.mkdir(parents=True,exist_ok=True)
out=source
for i,(stage,anchor) in enumerate(markers,1):
    assert out.count(anchor)==1, anchor
    memo=f'#eval IO.FS.writeFile "green14-last-stage.txt" "{i:02d} {stage}"\n\n'
    out=out.replace(anchor,memo+anchor,1)
out+='\n#eval IO.FS.writeFile "green14-last-stage.txt" "complete"\n'
j=out_dir/'Green15StageControl.lean'
j.write_text(out)
print(j.name,len(out.encode()),sha256(out.encode()).hexdigest())
for short,anchor in [
    ('Guards','private def splitHints'),
    ('Hints','private def fallback'),
    ('Search','private def cutState0 :'),
    ('States','/-- Diagnostic input'),
    ('Evidence','private theorem cutProof3 ('),
    ('Joins','private def Forces'),
]:
    pref=source[:source.index(anchor)]+'end OMA.W315Gap112\n'
    fn=out_dir/f'Green15Prefix{short}.lean';fn.write_text(pref)
    print(fn.name,len(pref.encode()),sha256(pref.encode()).hexdigest())

imports = source.split("/-!", 1)[0].rstrip() + "\n\n#check OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1\n"
fn=out_dir/"Green15PrefixImports.lean"
fn.write_text(imports, encoding="utf-8")
print(fn.name,len(imports.encode()),sha256(imports.encode()).hexdigest())
