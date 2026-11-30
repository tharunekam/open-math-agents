from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

def stripped(text):
    result = []
    i = 0
    depth = 0
    string = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                result.extend('  ')
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                result.extend('  ')
                i += 2
            else:
                result.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif string:
            if text[i] == '\\':
                result.extend('  ')
                i += 2
            elif text[i] == '"':
                string = False
                result.append(' ')
                i += 1
            else:
                result.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif text.startswith('/-', i):
            depth = 1
            result.extend('  ')
            i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            j = len(text) if j < 0 else j
            result.extend(' ' * (j - i))
            i = j
        elif text[i] == '"':
            string = True
            result.append(' ')
            i += 1
        else:
            result.append(text[i])
            i += 1
    assert depth == 0 and not string
    return ''.join(result)


EXPECTED = {'LabelledOrbitFamilyCount.inc': 'de0695e4ed565834273d9490020e7e8240df83324696b677604d56e8bf5f5d94',
            'LabelledOrbitFamilyCount.lean': '84511bd355807e963c058342fc5517efd757ededdb12f1700cf8774a78a4b3d3'}

def metadata(path):
    data = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\x00' + data).hexdigest(),
            'bytes': len(data), 'lines': len(data.splitlines())}

checks = []
for filename, expected in EXPECTED.items():
    path = HERE / filename
    info = metadata(path)
    assert info['sha256'] == expected
    text = stripped(path.read_text())
    forbidden = re.findall(r'\b(?:sorry|admit|axiom|axioms|native_decide|run_tac|run_elab|unsafe|implemented_by)\b|\bOMA\.solution\b', text)
    assert not forbidden
    pairs = {'(': ')', '[': ']', '{': '}', '⟨': '⟩'}
    stack = []
    for ch in text:
        if ch in pairs:
            stack.append(ch)
        elif ch in pairs.values():
            assert stack and pairs[stack.pop()] == ch
    assert not stack
    imports = re.findall(r'(?m)^import\s+(.+)$', text)
    assert imports == ([] if filename.endswith('.inc') else ['Mathlib'])
    info.update({'role': 'assembly_fragment' if filename.endswith('.inc') else 'standalone_source_candidate',
                 'public_theorems': re.findall(r'(?m)^theorem\s+(\w+)', text),
                 'private_theorems': re.findall(r'(?m)^private theorem\s+(\w+)', text),
                 'definitions': re.findall(r'(?m)^(?:noncomputable )?def\s+(\w+)', text),
                 'abbreviations': re.findall(r'(?m)^abbrev\s+(\w+)', text),
                 'instances': re.findall(r'(?m)^instance\s+(\w+)', text),
                 'forbidden_token_matches': forbidden, 'balanced_delimiters': True, 'imports': imports})
    checks.append(info)

bundle = (HERE / 'LabelledOrbitFamilyCount.lean').read_text()
components = []
for rel, expected in [
    ('resume2-iterated-containers/TransitiveContainerCoverage.lean', 'd89905b8fe3d0baa9c559ab47c1ac6e1e9f1f46611c8f894d37d9d88ee23a41c'),
    ('resume2-counting/LabelledPartitionCount.lean', '23fe60aef00f829c01d5b495ce550e08f495e70aeced28cd595e0db1323db2c4'),
]:
    path = ROOT / rel
    info = metadata(path)
    assert info['sha256'] == expected
    text = path.read_text()
    assert text.startswith('import Mathlib\n')
    body = text[len('import Mathlib\n'):]
    assert bundle.count(body) == 1
    info['body_occurrences'] = 1
    components.append(info)
assert bundle.count((HERE / 'LabelledOrbitFamilyCount.inc').read_text()) == 1
assert 'open scoped BigOperators' in (HERE / 'LabelledOrbitFamilyCount.inc').read_text()
report = {'schema_version': 1, 'sources': checks, 'components': components,
          'new_theorems': 13, 'new_instance_proofs': 8,
          'new_definitions': 4, 'new_abbreviations': 4,
          'lexical_and_exact_assembly_checks_passed': True,
          'earlier_sources_changed': False, 'compiler_invoked': False, 'kernel_checked': False,
          'actual_axiom_audit_run': False, 'official_checker_run': False}
(HERE / 'SOURCE_CHECK.json').write_text(json.dumps(report, indent=2) + '\n')
print('Frozen hashes, exact source bodies, BigOperators scope and lexical checks passed.')
