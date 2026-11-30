"""Hash-bound independent source/arithmetic audit, without invoking Lean."""

from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import re


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    scratch = Path(__file__).resolve().parents[1]
    source = scratch / 'resume2-a350860'
    review = Path(__file__).parent
    proof = source / 'proofs/oeis-a350860.R1.H1.lean'
    expected_sha = 'f881c24381765efe08fad7058e8ce7bad8bc48e218db4497cd62d817e60f577b'
    raw = proof.read_bytes()
    assert sha256(proof) == expected_sha
    lines = raw.decode().splitlines()
    expected_prefix = [
        'import OMAReductions.R_oeis_a350860_R1',
        '',
        '/- Explicit witnesses for the existing finite range n <= 200.',
        '   Each arithmetic equation is discharged by ordinary norm_num.',
        '   This file proves only H1; the n > 200 step remains separate. -/',
        '',
        'set_option maxRecDepth 4096 in',
        'set_option maxHeartbeats 2000000 in',
        'theorem OMA.solution : OMA.R_oeis_a350860_R1.H1 := by',
        '  intro n hn',
        '  have hlow : 0 ≤ n := Nat.zero_le n',
        '  interval_cases n',
    ]
    assert lines[:12] == expected_prefix
    assert len(lines[12:]) == 201
    pattern = re.compile(r'  · exact ⟨(\d+), (\d+), (\d+), (\d+), by norm_num⟩')
    exact_rows = []
    for n, line in enumerate(lines[12:]):
        match = pattern.fullmatch(line)
        assert match is not None, (n, line)
        w, x, y, z = map(int, match.groups())
        lhs = 81 * n
        rhs = 81 * w**4 + x**4 + y*y + z*z
        assert lhs == rhs, (n, w, x, y, z, lhs, rhs)
        exact_rows.append({'n': n, 'w': w, 'x': x, 'y': y, 'z': z,
                           'lhs': lhs, 'rhs': rhs})
    author_json = source / 'witnesses.json'
    author = json.loads(author_json.read_text())
    assert len(author['rows']) == 201
    for row, claimed in zip(exact_rows, author['rows']):
        assert all(claimed[key] == value for key, value in row.items())

    independent_json = review / 'independent_witnesses.json'
    independent = json.loads(independent_json.read_text())
    assert [row['n'] for row in independent['witnesses']] == list(range(201))
    different_witnesses = sum(
        any(row[key] != alternate[key] for key in ('w', 'x', 'y', 'z'))
        for row, alternate in zip(exact_rows, independent['witnesses'])
    )
    blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    report = {
        'schema_version': 1,
        'reviewer_id': '/root/live_proof_review',
        'reviewed_at': datetime.now(timezone.utc).isoformat(),
        'independent_of_proof_author': True,
        'repository': 'tharunekam/open-math-agents',
        'target_id': 'oeis-a350860.R1.H1',
        'verdict': 'pass_semantic_source_and_independent_arithmetic_not_compilation',
        'artifact': {'path': 'proofs/oeis-a350860.R1.H1.lean',
                     'proof_sha256': expected_sha, 'git_blob': blob,
                     'bytes': len(raw)},
        'exact_source_files': {
            'reduction': {'path': 'reductions/oeis-a350860.R1.lean',
                          'sha256': sha256(source / 'reductions/oeis-a350860.R1.lean')},
            'statement': {'path': 'statements/oeis-a350860.lean',
                          'sha256': sha256(source / 'statements/oeis-a350860.lean')},
        },
        'ownership_context': {'owner': 'w09', 'worker_generation': 3,
                              'target_generation': 1,
                              'take_commit': '48bc9477bad1c1a672857e0cfef6996d4fe5ae08',
                              'evidence_scope': 'Receipt supplied by parent; reviewer made no ownership mutation.'},
        'exact_statement': 'forall n : Nat, n <= 200 -> exists w x y z : Nat, 81*n = 81*w^4 + x^4 + y^2 + z^2',
        'checks': {
            'exact_import_and_OMA_solution_target': True,
            'complete_source_parsed_with_no_unreviewed_lines': True,
            'all_201_source_witness_equations_checked': True,
            'author_witness_json_matches_exact_source': True,
            'all_coordinates_are_nonnegative_integers': True,
            'endpoints_included': [0, 200],
            'case_order_expected': 'ascending 0 through 200 from interval_cases',
            'no_placeholders_new_axioms_or_native_decide': True,
            'no_unproved_parent_theorem_invocation': True,
            'largest_equation_value': 16200,
            'maximum_witness_coordinate': max(row[k] for row in exact_rows for k in ('w', 'x', 'y', 'z')),
        },
        'independent_arithmetic_evidence': {
            'script': 'independent_arithmetic.py',
            'script_sha256': sha256(review / 'independent_arithmetic.py'),
            'report': 'independent_witnesses.json',
            'report_sha256': sha256(independent_json),
            'generated_independently_before_author_source_review': True,
            'cases': 201,
            'witnesses_different_from_author': different_witnesses,
        },
        'exact_source_arithmetic_verifier': {
            'script': 'verify_candidate.py',
            'script_sha256': sha256(Path(__file__)),
            'author_witness_json_sha256': sha256(author_json),
        },
        'boundary_witnesses_from_candidate': [exact_rows[0], exact_rows[-1]],
        'scope': 'Finite existing reduction step n <= 200 only. No result for n > 200 or the full conjecture is claimed.',
        'lean_compilation': {'performed': False, 'verdict': None},
        'official_checker': {'run_by_reviewer': False, 'verdict': None},
        'remote_mutations': 0,
        'required_next_step': 'Compile these exact proof bytes with the unmodified official checker and confirm the exact target and permitted-axiom audit.',
    }
    destination = review / 'REVIEW.json'
    destination.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({
        'verdict': report['verdict'], 'proof_sha256': expected_sha,
        'proof_git_blob': blob, 'cases_verified': 201,
        'different_independent_witnesses': different_witnesses,
        'review_path': str(destination), 'review_sha256': sha256(destination),
        'no_compilation_claim': True,
    }, indent=2))


if __name__ == '__main__':
    main()
