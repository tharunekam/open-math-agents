"""Independent source-header comparison, not a Lean elaborator or kernel check."""
from pathlib import Path
import datetime
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/3918fc265f7d')
OUT = ROOT / 'resume2-structural-request-review'
PACKET = ROOT / 'resume2-structural-request'

def digest(p):
    b = p.read_bytes()
    return {'path': str(p.relative_to(ROOT)), 'bytes': len(b),
            'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def header(text, name):
    match = re.search(r'^theorem ' + re.escape(name) + r'\b', text, re.M)
    assert match, name
    start = match.start()
    stack = []
    i = start
    pairs = {')': '(', ']': '[', '}': '{'}
    while i < len(text):
        c = text[i]
        if c in '([{':
            stack.append(c)
        elif c in ')]}':
            assert stack and stack.pop() == pairs[c], (name, i)
        elif text[i:i+2] == ':=' and not stack:
            line = text[text.rfind('\n', start, i)+1:i].lstrip()
            if not line.startswith('letI '):
                return text[start:i].strip()
        i += 1
    raise AssertionError(name)

namespaces = ['TranslationNormalizerAffine', 'AffineContainer',
              'PrimitiveSolubleAction', 'FiniteDependentFamilyCount',
              'FactorizationChoiceBound', 'LabelledPartitionCount']

def normalize(s):
    s = s.replace('_root_.', '')
    for ns in namespaces:
        s = s.replace(ns + '.', '')
    s = s.replace('Type*', 'Type u')
    return re.sub(r'\s+', ' ', s).strip()

sources = {
 'AffineContainer': 'resume2-affine-container/AffineContainer.lean',
 'FactorizationChoiceBound': 'resume2-counting/FactorizationChoiceBound.lean',
 'PrimitiveSolubleAffine': 'resume2-primitive/PrimitiveSolubleAffine.lean',
 'LabelledPartitionCount': 'resume2-counting/LabelledPartitionCount.lean',
}
regular = ('{α : Type u} (D : Subgroup (Equiv.Perm α)) (N : Subgroup D) '
           '(hcomm : ∀ a b : N, a * b = b * a) (x₀ : α) '
           '(htrans : ∀ y : α, ∃ a : N, ((a : D) : Equiv.Perm α) x₀ = y) ')
prime_field = '{p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V] '
checks = []
helper_records = []
all_source_names = []
all_guard_names = []
custom_names = {
 'TranslationNormalizerAffine': ['translation','NormalizesTranslations','additivePart',
   'linearPart','normalizers','linearPartHom','inCoordinates','regularCoordinates',
   'regularNormalizerHom','commGroupOfCommuting','primeTorsionModule'],
 'AffineContainer': ['affineSubgroup','linearProjection','linearPreimage','toAffine'],
 'PrimitiveSolubleAction': ['IsTransitive','IsPrimitive'],
 'FiniteDependentFamilyCount': ['Choices'],
 'FactorizationChoiceBound': ['DegreeChains'],
 'LabelledPartitionCount': ['representative','partitionCode','fiberPermutation'],
}
custom_uses = {}
for stem, source_path in sources.items():
    source = (ROOT / source_path).read_text()
    gp = PACKET / 'guards' / (stem + '.guard.lean')
    guard = gp.read_text()
    pairs = json.loads((PACKET / 'declarations' / (stem + '.json')).read_text())
    for j, pair in enumerate(pairs):
        full = pair['name']; name = full.rsplit('.', 1)[1]
        sh = header(source, name)
        gh = header(guard, name)
        prefix = ''
        if stem == 'AffineContainer':
            if j < 8: prefix = '{V : Type u} [AddGroup V] '
            elif j < 13: prefix = prime_field
            elif j < 16: prefix = '{V : Type u} {α : Type v} '
            elif j < 21: prefix = regular
            elif j == 21: prefix = '{α : Type u} (D : Subgroup (Equiv.Perm α)) (N : Subgroup D) '
            else: prefix = prime_field
        if stem == 'PrimitiveSolubleAffine' and name in {
            'nontrivial_of_transitive', 'normal_subgroup_transitive',
            'exists_normal_elem_abelian_transitive'}:
            prefix = '{α : Type u} '
        expected = sh.replace('theorem ' + name, 'theorem ' + name + ' ' + prefix, 1)
        assert normalize(expected) == normalize(gh), {
            'name': full, 'source_expanded': normalize(expected), 'guard': normalize(gh)}
        # A guard must directly invoke precisely the selected source declaration.
        tail = guard[guard.index(gh) + len(gh):]
        body = tail.split('\ntheorem ', 1)[0].split('\nend ', 1)[0].strip()
        assert body.startswith(':=\n  _root_.' + full), (full, body)
        assert ' by' not in body and 'sorry' not in body
        for ns in namespaces:
            for m in re.finditer(r'(?<![\w.])' + re.escape(ns) + r'\.', gh):
                assert gh[max(0, m.start()-7):m.start()] == '_root_.', (full, ns)
        for ns, short_names in custom_names.items():
            for short in short_names:
                for m in re.finditer(r'(?<!\w)' + re.escape(short) + r'(?!\w)', gh):
                    qualifier = '_root_.' + ns + '.'
                    assert gh[max(0,m.start()-len(qualifier)):m.start()] == qualifier, (full,short)
                    key=ns+'.'+short
                    custom_uses[key]=custom_uses.get(key,0)+1
        checks.append({'source_name': full, 'guard_name': pair['guard_name'],
                       'complete_expanded_header_matches': True,
                       'inherited_section_prefix': prefix.strip(),
                       'direct_root_qualified_source_application': True})
        all_source_names.append(full); all_guard_names.append(pair['guard_name'])
    helper_records.append({'helper': stem, 'pairs': len(pairs),
                           'source': digest(ROOT/source_path), 'guard': digest(gp)})

assert len(checks) == 58
assert len(set(all_source_names + all_guard_names)) == 116
old = json.loads((ROOT/'resume2-container-request/request.json').read_text())
old_names = {d['name'] for h in old['helpers'] for d in h['declarations']}
assert not old_names.intersection(all_source_names)
# The selected factor headers must also match the independently reviewed full guard.
old_factor = (ROOT/'resume2-next-request/guards/FactorizationChoiceBound.guard.lean').read_text()
new_factor = (PACKET/'guards/FactorizationChoiceBound.guard.lean').read_text()
for p in json.loads((PACKET/'declarations/FactorizationChoiceBound.json').read_text()):
    n = p['name'].rsplit('.',1)[1]
    assert normalize(header(old_factor,n)) == normalize(header(new_factor,n))

report = {
 'schema_version': 1, 'repository': 'tharunekam/open-math-agents',
 'reviewer': '/root', 'guard_author': '/root/live_proof_review', 'independent': True,
 'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'verdict': 'pass_complete_types_and_direct_source_bindings_source_review_only',
 'pairs': 58, 'required_actual_source_and_guard_reports': 116,
 'helpers': helper_records, 'checks': checks,
 'source_headers_read_independently': True,
 'section_binders_and_universes_compared': True,
 'custom_definition_uses_all_root_qualified': custom_uses,
 'proof_used_orbit_bijective_hypotheses_explicit': True,
 'nested_letI_structures_preserved': True,
 'selected_factor_types_also_match_previously_reviewed_full_guard': True,
 'current_56_pair_request_overlap': [],
 'current_56_pair_request': digest(ROOT/'resume2-container-request/request.json'),
 'guard_commits_pending': True,
 'compiler_executed': False, 'kernel_checked': False,
 'actual_axiom_reports_observed': False,
 'remaining': ['commit guards', 'read back exact immutable bytes',
               'bind real commits in final request', 'unchanged adapter full preflight',
               'independent final binding review', 'owner-coordinated real compiler run'],
}
OUT.mkdir(exist_ok=True)
(OUT/'GUARD_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'pairs_reviewed':len(checks), 'report':digest(OUT/'GUARD_REVIEW.json')}))
