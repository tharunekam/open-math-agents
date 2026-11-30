import datetime
import hashlib
import importlib.util
import json
import re
from pathlib import Path

root = Path('/workspace/scratch/3918fc265f7d')
folder = root / 'resume2-elementary-series'
source = (folder / 'ElementaryNormalSeries.lean').read_bytes()
assert hashlib.sha256(source).hexdigest() == '323239183d7a315301f24a8db30919d58999d9ac18f44465d1c09351085d1869'
parts = ['ReviewedNormalInputs.inc', 'ElementaryFactorSeries.inc', 'ElementaryFactorInterpretation.inc', 'ElementarySeriesExistence.inc']
assert source == b'import Mathlib\n\n' + b'\n'.join((folder / p).read_bytes() for p in parts)
assert all(source.count((folder / p).read_bytes()) == 1 for p in parts)
adapter_path = root / 'resume2-helper-request/adapter/verify.py'
assert hashlib.sha256(adapter_path.read_bytes()).hexdigest() == 'e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf'
spec = importlib.util.spec_from_file_location('series_review_adapter', adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
adapter.check_source_policy(source, 'source')
assert len(re.findall(r'^theorem\s+', source.decode(), re.M)) == 31
assert len(re.findall(r'^(?:noncomputable\s+)?def\s+', source.decode(), re.M)) == 11
report = {
    'repository': 'tharunekam/open-math-agents', 'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer': '/root', 'source_author': '/root/live_proof_review', 'independent': True,
    'source_sha256': hashlib.sha256(source).hexdigest(), 'source_bytes': len(source),
    'verdict': 'pass_mathematics_and_source_review_only', 'new_theorem_bodies_read': 28,
    'reused_theorem_bodies_read': 3, 'definitions_read': 11, 'structures_read': 1, 'inductive_families_read': 1,
    'exact_assembly_verified': True,
    'checks': [
        'The subgroup restricted-map kernel equivalence removes only subtype wrappers, and surjectivity justifies its actual codomain cardinality.',
        'Prime-field scalars are constructed by repeated addition modulo p; commutativity and p-torsion are explicit inputs to this canonical structure.',
        'Each layer stores actual ambient-normal endpoints, inclusion, commutator and power membership, positive dimension, and an exact cardinal identity.',
        'Surjective pullback preserves actual normal endpoints and layer cardinality using the proved kernel formula; the common kernel factor cancels through multiplication identities.',
        'Chain concatenation and pullback preserve indexed dimension sums and factor-order products; both endpoint normality and inclusion are proved.',
        'The factor interpretation is the actual quotient K/(L.comap K.subtype); its order uses positivity of the finite lower subgroup cardinality.',
        'Actual quotient representatives prove commutativity and p-torsion; the explicit module cardinality formula and strict growth of prime powers identify the stored dimension.',
        'Strong induction is on the actual quotient cardinality, which strictly decreases because the chosen elementary normal subgroup is nontrivial.',
        'The trivial group branch constructs the zero-length chain; the recursive branch concatenates the actual bottom layer with the pulled-back quotient chain.',
        'The final prime-power product is exactly |G| and 2^sum_dimensions <= |G|; the affine budget remains conditional only on its explicitly stated group-order bound.',
        'No elementary-series existence, induced-module generator estimate, ambient linear action, or normal-to-ordinary generator identification is assumed.',
    ],
    'corrections_requested': [], 'source_policy': 'pass',
    'compiler_executed': False, 'kernel_checked': False, 'actual_axiom_reports_observed': False,
    'next_checks': ['Guard all31 public theorems and all11 constructive definitions in bounded separate helpers.', 'Run the pinned compiler and inspect every actual diagnostic and selected axiom report.', 'Construct the actual ambient conjugation representation and the induced-module filtration.'],
}
out = root / 'resume2-elementary-series-review/REVIEW.json'
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'sha256': hashlib.sha256(out.read_bytes()).hexdigest(), 'new_theorems_reviewed': 28, 'definitions_reviewed': 11, 'kernel_checked': False}))
