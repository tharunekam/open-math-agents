from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
EXPECTED = {
    'MinimalInvariantRelation.lean': '00446f4f1c96b7f4d5cc17b69be3cdc98b83c11ce401914211ae722203a92209',
    'MinimalBlockPrimitive.lean': '59f4d27407a7c31df07ac01f365b4a7faad87059fa883ae4347420e1956a54ea',
    'MinimalBlockPrimitive.inc': 'c3f1520a9d0004587c2b4bf6d9a6ff97cba03fc290050546f12cbd645f9fd1d8',
}

def metadata(path):
    data = path.read_bytes()
    return {
        'path': str(path.relative_to(ROOT)),
        'sha256': hashlib.sha256(data).hexdigest(),
        'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\x00' + data).hexdigest(),
        'bytes': len(data),
        'lines': len(data.splitlines()),
    }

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
    info.update({
        'role': 'assembly_fragment' if filename.endswith('.inc') else 'standalone_source_candidate',
        'public_theorems': re.findall(r'(?m)^theorem\s+(\w+)', text),
        'definitions': re.findall(r'(?m)^(?:noncomputable )?def\s+(\w+)', text),
        'forbidden_token_matches': forbidden,
        'balanced_delimiters': True,
        'imports': imports,
    })
    checks.append(info)

bundle = (HERE / 'MinimalBlockPrimitive.lean').read_text()
inputs = [
    (ROOT / 'resume2-primitive/PrimitiveSolubleRegular.lean', '7a0fef8590b57e91ddf096ccdb246db5feff654360ccf43d93fd09ec87bb4604'),
    (ROOT / 'resume2-block-coordinates/BlockSystemCoordinates.lean', '7c924eca620ef7ca59dfa755c4991f91c89c20d4d0feadfa4060f9a343fd4358'),
    (HERE / 'MinimalInvariantRelation.lean', EXPECTED['MinimalInvariantRelation.lean']),
]
components = []
for path, expected in inputs:
    info = metadata(path)
    assert info['sha256'] == expected
    text = path.read_text()
    assert text.startswith('import Mathlib\n')
    body = text[len('import Mathlib\n'):]
    assert bundle.count(body) == 1
    info['body_included_exactly_once'] = True
    components.append(info)
assert bundle.count((HERE / 'MinimalBlockPrimitive.inc').read_text()) == 1
assert 'open scoped Classical commutatorElement' in bundle
report = {
    'schema_version': 1,
    'sources': checks,
    'components': components,
    'new_public_theorems': 18,
    'prior_sources_unchanged': True,
    'h3_classical_commutator_scope_preserved': True,
    'proof_bodies_present': True,
    'lexical_and_assembly_checks_passed': True,
    'compiler_invoked': False,
    'kernel_checked': False,
    'actual_axiom_audit_run': False,
    'official_checker_run': False,
}
(HERE / 'SOURCE_CHECK.json').write_text(json.dumps(report, indent=2) + '\n')
print('Exact source hashes, component inclusion, declarations, and lexical checks passed.')
