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


EXPECTED = {
    'IteratedAffineContainers.inc': '27d0e01f052541741fe17aedf7a474f28eab72f234f69e91ed3df6ded2db78a7',
    'IteratedAffineContainers.lean': 'd450c676c8bb1aba3a90932e93ec6bd2aef5895bde07459da2ded5474a0c343d',
    'TransitiveContainerCoverage.inc': '72630ca39c99866c2ab057d396c1750c3b3b60e08faaaaacba83d1b04ee58c41',
    'TransitiveContainerCoverage.lean': 'd89905b8fe3d0baa9c559ab47c1ac6e1e9f1f46611c8f894d37d9d88ee23a41c',
}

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

inputs = [
    ('resume2-canonical-affine/CanonicalAffineFamily.lean', '8e1d3b6fc9b770792bfe7ee8b13b91dd8f176ad38b5f614cd2fcb4361a9eb82f', ['IteratedAffineContainers.lean', 'TransitiveContainerCoverage.lean']),
    ('resume2-wreath/ConcreteWreathAction.lean', '291eb746fce100586830388f0313394fd85f80675b3f8112f4c6e8c6ca8c65d2', ['IteratedAffineContainers.lean', 'TransitiveContainerCoverage.lean']),
    ('resume2-counting/FactorizationChainCount.lean', 'a4277d148c8384f2e61b97e1c3dafc0ff329ca730666f3ecbe756e9322f5830f', ['IteratedAffineContainers.lean', 'TransitiveContainerCoverage.lean']),
    ('resume2-primitive/PrimitiveSolubleRegular.lean', '7a0fef8590b57e91ddf096ccdb246db5feff654360ccf43d93fd09ec87bb4604', ['IteratedAffineContainers.lean', 'TransitiveContainerCoverage.lean']),
    ('resume2-block-coordinates/BlockSystemCoordinates.lean', '7c924eca620ef7ca59dfa755c4991f91c89c20d4d0feadfa4060f9a343fd4358', ['TransitiveContainerCoverage.lean']),
    ('resume2-minimal-block/MinimalInvariantRelation.lean', '00446f4f1c96b7f4d5cc17b69be3cdc98b83c11ce401914211ae722203a92209', ['TransitiveContainerCoverage.lean']),
    ('resume2-minimal-block/MinimalBlockPrimitive.inc', 'c3f1520a9d0004587c2b4bf6d9a6ff97cba03fc290050546f12cbd645f9fd1d8', ['TransitiveContainerCoverage.lean']),
]
components = []
for rel, expected, targets in inputs:
    path = ROOT / rel
    info = metadata(path)
    assert info['sha256'] == expected
    text = path.read_text()
    body = text[len('import Mathlib\n'):] if text.startswith('import Mathlib\n') else text
    occurrences = {name: (HERE / name).read_text().count(body) for name in targets}
    assert all(count == 1 for count in occurrences.values())
    info['body_occurrences'] = occurrences
    components.append(info)
for name in ['IteratedAffineContainers.lean', 'TransitiveContainerCoverage.lean']:
    assert (HERE / name).read_text().count((HERE / 'IteratedAffineContainers.inc').read_text()) == 1
assert (HERE / 'TransitiveContainerCoverage.lean').read_text().count((HERE / 'TransitiveContainerCoverage.inc').read_text()) == 1
assert (HERE / 'TransitiveContainerCoverage.lean').read_text().count((HERE / 'IteratedAffineContainers.lean').read_text()[len('import Mathlib\n'):]) == 1
report = {'schema_version': 1, 'sources': checks, 'components': components,
          'new_builder_theorems': 10, 'new_builder_instance_proofs': 5, 'new_coverage_theorems': 11,
          'lexical_and_exact_assembly_checks_passed': True,
          'earlier_sources_changed': False, 'compiler_invoked': False, 'kernel_checked': False,
          'actual_axiom_audit_run': False, 'official_checker_run': False}
(HERE / 'SOURCE_CHECK.json').write_text(json.dumps(report, indent=2) + '\n')
print('All four frozen hashes, exact component bodies, scopes and lexical checks passed.')
