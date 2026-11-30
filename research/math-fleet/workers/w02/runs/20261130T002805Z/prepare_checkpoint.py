from pathlib import Path
import hashlib
import json
from datetime import datetime, timezone

root = Path('/workspace/scratch/5cdebe249a4b')
base = 'research/math-fleet/workers/w02/runs/20261130T002805Z/'
previous_base = 'research/math-fleet/workers/w02/runs/20261130T000458Z/'
previous_commit = 'c9a5bb9bdf502734b4fd3c946533999497e6a5da'

def read(path):
    return json.loads((root / path).read_text())

def digest(path):
    return hashlib.sha256((root / path).read_bytes()).hexdigest()

def write(name, data):
    (root / 'continuation' / name).write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n')

now = datetime.now(timezone.utc).isoformat().replace('+00:00', 'Z')
pool_review = read('review/regular-pool-independent-review.json')
bridge_review = read('review/factor-bridge-independent-review.json')
assert pool_review['verdict'] == 'pass'
assert bridge_review['verdict'] == 'pass'
checks = {
    label: read('verification/' + label + '.json')
    for label in ['regular-pool-audit-01', 'independent-regular-pool-audit',
                  'bridge-final-audit', 'independent-factor-bridge-audit']
}
assert all(check['exit_code'] == 0 for check in checks.values())
full = 'verification/FactorRelationBridgeCheck.lean'
audit = 'verification/FactorRelationBridgeAudit.lean'
assert digest(full) == 'f5a5241901ed106146ae4593b237428bb80ed0c15ea683effc9e7a0b4172b7bf'
assert digest(audit) == '0db20af222b7213f56a83044044a1e45be87bdc6aae05073f43a657d31e7210d'
assert bridge_review['artifact']['composed_sha256'] == digest(full)
assert bridge_review['artifact']['audit_sha256'] == digest(audit)
assert bridge_review['kernel']['exit_code'] == 0
assert digest('continuation/RegularMatchingPool.lean') == pool_review['proof_sha256']
assert digest('work/HallFactor.lean') == '9cb1030106d4b9dd0e9b080eea64136b5a20aafe977e805f2e79b6676db1f808'
assert digest('work/FactorCutArithmetic.lean') == '9f04858a754f7e42d5b8cf11cb566b8cc6734d86a32841b2e86b528f64d81b3a'

pins = read('work/SOURCE_PINS.json')
pins.update({
    'continuation_upstream_main': 'cbaf9034fb0e7fbd8e79b19207cb29dce4155339',
    'continuation_candidate_audit_main': 'd241ce874b04b4853f3e9c95cdf26c02f9eef309',
    'official_checker_source_commit': 'cbaf9034fb0e7fbd8e79b19207cb29dce4155339',
    'seed_source_refreshed_at': 'cbaf9034fb0e7fbd8e79b19207cb29dce4155339',
    'w10_checkpoint_blob': '3e5c385881c3ab19dbb50ed204ccbf264dc06982',
    'w10_handoffs_relevant_to_w02': [],
    'prior_research_commit': previous_commit,
    'runtime_reused': True,
    'new_cache_module': 'Mathlib.Combinatorics.Enumerative.DoubleCounting',
    'formal_conjectures_used_in_new_checks': False,
})
write('SOURCE_PINS.json', pins)

verification = {
    'recorded_at': now, 'artifact_kind': 'helper', 'stage': 'kernel_checked',
    'target_id': 'Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H2',
    'proof_path': base + full, 'proof_sha256': digest(full),
    'audit_path': base + audit, 'audit_sha256': digest(audit),
    'scope': 'All-cut criterion plus simple endpoint identity implies a finite legal matching pool with pair count at most one and uniform frequency at most 1/k.',
    'new_public_helper_lemmas_checked': 7,
    'reused_prior_public_helper_lemmas_in_composition': 4,
    'prior_cut_arithmetic_reused_without_rechecking': {
        'commit': previous_commit,
        'path': previous_base + 'FactorCutArithmetic.lean',
        'sha256': digest('work/FactorCutArithmetic.lean'),
    },
    'checks': checks,
    'statement_guard': {
        'path': base + 'verification/bridge-guard.lean',
        'sha256': digest('verification/bridge-guard.lean'),
        'declaration': '_root_.FleetFactorBridge.exists_matching_pool_of_cut',
        'scope': 'exact conditional helper statement',
        'catalog_original_statement_guard': False,
    },
    'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
    'sorry_ax': False,
    'independent_reviews': [
        {'reviewer_id': '/root/eligibility', 'proof_sha256': pool_review['proof_sha256'],
         'verdict': 'pass', 'report': base + 'review/regular-pool-independent-review.json'},
        {'reviewer_id': '/root/runtime_audit', 'proof_sha256': digest(full),
         'verdict': 'pass', 'report': base + 'review/factor-bridge-independent-review.json'},
    ],
    'official_check': 'not_run_helpers_not_exact_catalog_proofs',
    'diagnostic_print_commands_retained': True,
    'parent_target_closed': False, 'new_submissions': 0, 'new_acceptances': 0,
    'limitations': [
        'All-cut inequalities remain assumptions; real cut counting estimates are not derived from H2.',
        'The frequency bound is uniform on the entire pool; arbitrary weighting, conditioning and surviving-subpool claims are not proved.',
        'Full H2 sequential guestwise injection and collision bounds remain unresolved and its exact proof file is occupied.',
        'The runtime has narrow pinned imports, not the complete official-checker environment.',
    ],
}
write('VERIFICATION.json', verification)

state = read('work/STATE.json')
run = read('continuation/run.json')
run.update({
    'target_acquisition_commit': 'dd514e5d285d142477e7a105b15da9e51590b3b4',
    'checkpoint_completed_at': now,
    'release_protocol': 'Checkpoint committed and read back before coordinator record/finish. CONTROL.json is authoritative for current and final ownership; do not infer a live lease from this historical run.',
    'new_submissions': 0, 'new_acceptances': 0,
})
state.update({
    'updated_at': now,
    'status': 'kernel_checked_integrated_matching_pool_parent_occupied',
    'active_run': None, 'active_target': None,
    'previous_run': state['last_run'], 'last_run': run,
    'previous_run_commit': previous_commit,
    'current_run_path': base.rstrip('/'),
    'evidence': {
        'new_exact_proofs_accepted': 0, 'new_submissions': 0,
        'stage': 'kernel_checked', 'artifact_kind': 'helper',
        'scope': verification['scope'],
        'proof_sha256': digest(full),
        'proof_path': base + full,
        'new_public_helper_lemmas_kernel_checked': 7,
        'kernel_check': 'passed_integrated_helper_and_root_qualified_guard',
        'independent_review': 'pass_same_hashes_with_independent_Lean_reruns',
        'verification_report': base + 'VERIFICATION.json',
        'independent_review_report': base + 'review/factor-bridge-independent-review.json',
        'official_check': verification['official_check'],
        'pending_pr': 112729,
        'pending_pr_head': 'f61f3dec97c2307f0ec233eb6776d079c390b475',
        'pending_pr_state': 'open_unmerged',
        'pending_pr_status_count': 0, 'pending_pr_workflow_runs': 0,
        'live_availability': 'occupied_pending_exact_proof',
        'parent_target_closed': False,
        'run_lease_generation': 3, 'target_lease_generation': 2,
    },
    'next_action': 'Reuse the exact checked integrated all-cut-to-matching-pool artifact. Refresh PR112729 and avoid a duplicate exact proof. Follow INTEGRATION_MAP.md for the token graph and missing surviving-cut/conditional-scheduling argument. If the pending proof merges, record closure. A different substantive w02 catalog target may be developed only after complete live solved/reduction/pending/claims/AGY eligibility checks; retain prior exclusions.',
    'hourly_continuation': {
        'title': 'Math 02 Graphs', 'enabled_readback': True,
        'timezone': 'America/Chicago', 'minute': 47, 'recurrence': 'hourly',
        'settings_receipt': base + 'HOURLY_TASK.json',
        'prompt': base + 'HOURLY_PROMPT.txt',
        'duplicate_task_created': False, 'model_selection_verified': False,
        'notify_only_confirmed_exact_completion': True,
        'announced_acceptances': [],
    },
    'candidate_queue': {
        'newly_audited': 6, 'already_proved': 5, 'occupied_exact_file': 1,
        'new_eligible_certified': 0,
        'active_claim_lookup': 'inconclusive; not permission to publish',
        'current_report': base + 'review/continuation-candidates.json',
        'prior_reports': [previous_base + 'eligibility.md', previous_base + 'review/eligibility-supplement.md'],
    },
    'artifacts': [base + full, base + audit, base + 'RegularMatchingPool.lean',
                  base + 'VERIFICATION.json', base + 'OBLIGATION.md',
                  base + 'INTEGRATION_MAP.md', base + 'review/factor-bridge-independent-review.json',
                  base + 'review/continuation-candidates.json'],
})
state['blockers'][0]['evidence'] = base + 'pr112729-refresh.json'
state['blockers'][1]['evidence'].append(base + 'review/continuation-candidates.json')
state['runtime']['new_cache_module'] = 'Mathlib.Combinatorics.Enumerative.DoubleCounting'
state['seed']['first_action'] = 'Read the live checkpoint and reuse its exact independently reviewed integrated cut-to-matching-pool artifact. Refresh PR112729 before further exact-target work; follow INTEGRATION_MAP.md for complementary counting/scheduling gaps and retain recorded candidate exclusions.'
write('STATE.json', state)

pairs = {}
for p in (root / 'continuation').iterdir():
    if p.is_file() and p.name not in {'STATE.json', 'commit-elements.json', 'ARTIFACTS.json'}:
        pairs[str(p.relative_to(root))] = base + p.name
for name in ['regular-pool-independent-review.md', 'regular-pool-independent-review.json',
             'factor-bridge-independent-review.md', 'factor-bridge-independent-review.json',
             'continuation-candidates.md', 'continuation-candidates.json', 'factor-decomposition-api.md']:
    pairs['review/' + name] = base + 'review/' + name
for p in (root / 'verification').iterdir():
    if p.is_file() and (any(t in p.name.lower() for t in ['decomp', 'matching-pool', 'regular-pool', 'bridge']) or p.name == 'run_check.py'):
        pairs[str(p.relative_to(root))] = base + 'verification/' + p.name
for name in ['runtime-env.sh', 'runtime-lean-check.sh']:
    pairs[name] = base + 'runtime/' + name
pairs['live/runtime_lock.sh'] = base + 'runtime/runtime_lock.sh'
pairs['continuation/STATE.json'] = 'research/math-fleet/workers/w02/STATE.json'
manifest = {'generated_at': now, 'files': [
    {'source_path': src, 'repository_path': dst, 'sha256': digest(src), 'bytes': (root / src).stat().st_size}
    for src, dst in sorted(pairs.items())
]}
write('ARTIFACTS.json', manifest)
pairs['continuation/ARTIFACTS.json'] = base + 'ARTIFACTS.json'
entries = [{'path': dst, 'mode': '100644', 'type': 'blob', 'content': (root / src).read_text()}
           for src, dst in sorted(pairs.items())]
payload = json.dumps(entries, ensure_ascii=False)
(root / 'continuation/commit-elements.json').write_text(payload)
print(json.dumps({'files': len(entries), 'characters': len(payload), 'proof_sha256': digest(full), 'audit_sha256': digest(audit)}))
