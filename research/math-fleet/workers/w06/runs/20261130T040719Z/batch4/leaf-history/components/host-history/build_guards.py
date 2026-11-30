from pathlib import Path
from hashlib import sha256
import json, re

directory = Path(__file__).resolve().parent
source = (directory / 'HostHistory.lean').read_text()
arguments = {
    'assigned_domain_after_step': 'host u done old choice hold hchoice',
    'legality_and_injectivity_after_step': 'host label admissible u old choice hold_legal hold_guest hold_host hchoice_legal hchoice_inj hfresh',
    'used_destinations_after_step': 'host label u old choice k hunassigned',
    'used_and_chosen_disjoint': 'host label u old choice k hfresh',
    'restricted_card_increment': 'host label u old choice k R hunassigned hfresh',
}
guards = ['/-! Literal statement guards for the uncompiled host-history candidate. -/\n',
          'noncomputable section\nopen scoped Classical\n\nnamespace FleetHostHistoryGuard\n']
declarations = []
for name, args in arguments.items():
    match = re.search(r'\btheorem ' + re.escape(name) + r'\b[\s\S]*? := by', source)
    assert match
    header = match.group(0)[:-len(' := by')]
    header = header.replace('theorem ' + name, 'theorem ' + name + '_guard', 1)
    header = header.replace('usedDestinations label (assignHost host u old choice) k',
        '(Finset.univ.filter fun y => ∃ x, label x = k ∧ (if host x = u then choice x else old x) = some y)')
    header = header.replace('usedDestinations label old k',
        '(Finset.univ.filter fun y => ∃ x, label x = k ∧ old x = some y)')
    header = header.replace('chosenDestinations host label u choice k',
        '(Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧ choice x = some y)')
    header = header.replace("assignHost host u old choice x'", "(if host x' = u then choice x' else old x')")
    header = header.replace('assignHost host u old choice x', '(if host x = u then choice x else old x)')
    assert not any(term in header for term in ('assignHost', 'usedDestinations', 'chosenDestinations'))
    classical_line = '' if name in ('used_destinations_after_step', 'restricted_card_increment') else '  classical\n'
    body = (' := by\n' + classical_line + '  simpa only [FleetHostHistory.assignHost, FleetHostHistory.usedDestinations,\n'
            '    FleetHostHistory.chosenDestinations] using\n'
            '    (_root_.FleetHostHistory.' + name + ' ' + args + ')\n')
    guards.append(header + body)
    declarations.append({'name': 'FleetHostHistory.' + name,
                         'guard_name': 'FleetHostHistoryGuard.' + name + '_guard'})
guards.append('end FleetHostHistoryGuard\n')
guard = '\n\n'.join(guards)
(directory / 'HostHistory.guard.lean').write_text(guard)
(directory / 'declarations.json').write_text(json.dumps(declarations, indent=2) + '\n')
identities = {name: {'sha256': sha256((directory / name).read_bytes()).hexdigest(),
                     'bytes': (directory / name).stat().st_size}
              for name in ('HostHistory.lean', 'HostHistory.guard.lean', 'declarations.json')}
(directory / 'SOURCE_FREEZE.json').write_text(json.dumps({'status': 'uncompiled_source_review_pending',
    'repository': 'tharunekam/open-math-agents', 'source_declarations': 5,
    'guards_expand_all_three_history_definitions': True, 'files': identities}, indent=2) + '\n')
print(json.dumps(identities, indent=2))
