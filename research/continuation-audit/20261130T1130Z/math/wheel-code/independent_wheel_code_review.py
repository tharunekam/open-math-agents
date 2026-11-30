#!/usr/bin/env python3
"""Independent replay of the conditional wheel/self-orthogonality packet.

Uses matrix links and canonical RREF subspace enumeration. No author module
is imported or executed. --emit writes only this reviewer's receipt.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
PACKET_HASHES = {
    "WHEEL_CODE_SELF_ORTHOGONALITY.md": "8f56d01ac80c4ad29e467da7481c7e8bcea4460c2b0a08c545cf4aa0a22a0194",
    "verify_wheel_code.py": "70d8c9e861ca96fb31dd40b05a1ed1123be2259c7a42a1742c5bb8b54551bf50",
    "WHEEL_CODE_CERTIFICATE.json": "d0e926b97e35016641d4b290df1683c59863200f740e4d9f2aa3e5f25aad7ae1",
    "AUTHOR_MANIFEST.json": "2a125e42fc3bca07f99a463d64452a34b93515b6fe4e0e99bbbf47e3a378c3c2",
}
FROZEN_HASHES = {
    "binary-labels/BINARY_LABEL_ASSESSMENT.md": "ef09913a6796d741d9402b904268c2937c388d0f7e16157789c00cec0a724485",
    "binary-labels/INDEPENDENT_BINARY_LABEL_REVIEW.json": "ab671fc2daa2ab26824c44e76e0a3572babbdc9eb546bcc6f5b48634f6aa60a2",
    "parity-fans/SATURATED_FAN_PARITY_CONSTRAINT.md": "08015994e805251bb4b132b6e0231b2f47f27612dab4972635d4ce92969be7c6",
    "parity-fans/PARITY_INDEPENDENT_REVIEW.json": "0fcfe33c167f32d247570a46bafbf9fece8dd3c8cc700bf04ba84056002fc5ad",
}


def dot(a, b):
    return sum(x*y for x, y in zip(a, b)) % 2


def rank(vectors):
    rows = [list(row) for row in vectors]
    current = 0
    for column in range(len(rows[0]) if rows else 0):
        pivot = next((i for i in range(current, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[current], rows[pivot] = rows[pivot], rows[current]
        for i in range(len(rows)):
            if i != current and rows[i][column]:
                rows[i] = [(a+b) % 2 for a, b in zip(rows[i], rows[current])]
        current += 1
    return current


def span(basis):
    values = [(0,)*len(basis[0])]
    for row in basis:
        values += [tuple((a+b) % 2 for a, b in zip(old, row)) for old in values]
    assert len(set(values)) == 1 << len(basis)
    return tuple(sorted(values))


def hypergraph_check(n, faces):
    """Inspect one color class by its pair-incidence and link matrices."""
    faces = sorted(set(tuple(sorted(face)) for face in faces))
    pair_degree = [[0]*n for _ in range(n)]
    link_matrices = [[[0]*n for _ in range(n)] for _ in range(n)]
    for face in faces:
        assert len(face) == len(set(face)) == 3
        for u, v in combinations(face, 2):
            pair_degree[u][v] += 1
            pair_degree[v][u] += 1
        for apex in face:
            u, v = (x for x in face if x != apex)
            link_matrices[apex][u][v] = link_matrices[apex][v][u] = 1
    components = []
    for apex, matrix in enumerate(link_matrices):
        degrees = [sum(row) for row in matrix]
        unseen = {i for i, degree in enumerate(degrees) if degree}
        local = []
        while unseen:
            start = min(unseen)
            group, queue = {start}, [start]
            while queue:
                current = queue.pop()
                for v, edge in enumerate(matrix[current]):
                    if edge and v not in group:
                        group.add(v)
                        queue.append(v)
            unseen.difference_update(group)
            order = sorted(group)
            ds = sorted(degrees[v] for v in order)
            if len(order) >= 3 and all(d == 2 for d in ds):
                local.append(("cycle", order, None))
            elif len(order) == 3 and ds == [1, 1, 2]:
                local.append(("path", order, next(v for v in order if degrees[v] == 2)))
            else:
                return None
        components.append(local)
    assert all(pair_degree[u][v] <= 2 for u in range(n) for v in range(n))
    actual = [[0]*n for _ in range(n)]
    expected = [[0]*n for _ in range(n)]
    path_count = cycle_count = boundary_count = 0
    for apex, local in enumerate(components):
        for kind, vertices, middle in local:
            if kind == "path":
                path_count += 1
                actual[apex][middle] += 1
            else:
                cycle_count += 1
                rim = [(u, v) for u, v in combinations(vertices, 2) if link_matrices[apex][u][v]]
                boundary_flags = [pair_degree[u][v] == 1 for u, v in rim]
                assert len(rim) == len(vertices)
                assert not any(boundary_flags) or all(boundary_flags)
                if all(boundary_flags):
                    boundary_count += 1
                    for vertex in vertices:
                        expected[vertex][apex] += 1
    assert actual == expected
    return {"vertices": n, "faces": len(faces), "path_components": path_count,
            "cycle_components": cycle_count, "boundary_cycles": boundary_count,
            "boundary_pairs": sum(pair_degree[u][v] == 1 for u, v in combinations(range(n), 2))}


def graph_replay(claimed):
    all_faces = tuple(combinations(range(5), 3))
    valid, fingerprints = [], Counter()
    # Explicitly choose subsets of each possible size, rather than bitmask
    # filtering of the face list used in the author's checker.
    for size in range(11):
        for chosen in combinations(all_faces, size):
            result = hypergraph_check(5, chosen)
            if result is not None:
                valid.append(result)
                fingerprints[(result["faces"], result["path_components"], result["boundary_cycles"]) ] += 1
    assert len(valid) == 51
    assert claimed["five_vertex_hypergraphs_examined"] == 1024
    assert claimed["five_vertex_hypergraphs_meeting_link_hypothesis"] == len(valid)

    def wheel(center, rim):
        return {tuple(sorted((center, u, v))) for u, v in zip(rim, rim[1:]+rim[:1])}

    fixtures = {}
    for length in (6, 10, 12, 36):
        fixtures[f"wheel_{length}"] = hypergraph_check(length+1, wheel(0, list(range(1, length+1))))
    fixtures["two_wheels_common_center"] = hypergraph_check(13, wheel(0, list(range(1, 7))) | wheel(0, list(range(7, 13))))
    fixtures["two_wheels_common_rim_vertex"] = hypergraph_check(13, wheel(0, list(range(1, 7))) | wheel(7, [1, 8, 9, 10, 11, 12]))
    torus_faces = {tuple(sorted((i, (i+a) % 7, (i+b) % 7))) for i in range(7) for a, b in ((1, 3), (2, 3))}
    fixtures["abstract_closed_torus"] = hypergraph_check(7, torus_faces)
    assert fixtures == claimed["explicit_abstract_families"]
    assert fixtures["abstract_closed_torus"]["cycle_components"] == 7
    assert fixtures["abstract_closed_torus"]["boundary_cycles"] == 0
    return {"hypergraphs_examined": 1024, "meeting_link_hypothesis": len(valid),
            "valid_family_fingerprints": [{"faces": key[0], "paths": key[1], "boundary_cycles": key[2], "count": count}
                                          for key, count in sorted(fingerprints.items())],
            "explicit_fixtures": fixtures}


def rref_even_bases(dimension):
    """Every subspace of F2^7 once, then append its parity coordinate."""
    for pivots in combinations(range(7), dimension):
        free = [(i, j) for i, pivot in enumerate(pivots)
                for j in range(pivot+1, 7) if j not in pivots]
        for choices in product((0, 1), repeat=len(free)):
            rows = [[int(j == pivot) for j in range(7)] for pivot in pivots]
            for (i, j), value in zip(free, choices):
                rows[i][j] = value
            yield tuple(tuple(row+[sum(row) % 2]) for row in rows)


def code_replay(claimed):
    results, two_bit_patterns = {}, Counter()
    expected_examined = {1: 127, 2: 2667, 3: 11811, 4: 11811}
    for dimension in range(1, 5):
        examined = accepted = 0
        distributions = Counter()
        unique_codes = set()
        for basis in rref_even_bases(dimension):
            examined += 1
            if any(sum(word) < 4 for word in basis):
                continue
            if any(dot(a, b) for a, b in combinations(basis, 2)):
                continue
            code = span(basis)
            if any(0 < sum(word) < 4 for word in code):
                continue
            assert code not in unique_codes
            unique_codes.add(code)
            accepted += 1
            distribution = tuple(sorted(Counter(sum(word) for word in code).items()))
            distributions[distribution] += 1
            if dimension >= 3:
                assert all(sum(word) != 6 for word in code)
            if dimension == 2:
                labels = Counter(zip(*basis))
                pattern = tuple(sorted(labels[label] for label in ((1, 0), (0, 1), (1, 1))))
                two_bit_patterns[pattern] += 1
        assert examined == expected_examined[dimension]
        expected_dist = {tuple(sorted((int(weight), count) for weight, count in row["weights"].items())): row["codes"]
                         for row in claimed[str(dimension)]["weight_distributions"]}
        assert dict(distributions) == expected_dist
        assert accepted == claimed[str(dimension)]["codes"]
        results[str(dimension)] = {"even_subspaces_examined_by_unique_RREF": examined,
                                   "self_orthogonal_codes_with_minimum_distance_at_least_four": accepted,
                                   "weight_distributions": [{"weights": dict(distribution), "codes": count}
                                                            for distribution, count in sorted(distributions.items())]}
    assert two_bit_patterns == Counter({(0, 4, 4): 35, (2, 2, 2): 420, (2, 2, 4): 210})
    assert {",".join(map(str, key)): count for key, count in two_bit_patterns.items()} == claimed["two_bit_patterns"]
    results["two_bit_patterns"] = [{"pattern": list(pattern), "codes": count} for pattern, count in sorted(two_bit_patterns.items())]
    return results


def matrix_replay(claimed):
    projection = claimed["projection_on_B"]
    assert len(projection) == 8 and all(len(row) == 8 and all(v in (0, 1) for v in row) for row in projection)
    assert rank(projection) == 4
    assert [[sum(projection[i][k]*projection[k][j] for k in range(8)) % 2 for j in range(8)] for i in range(8)] == projection
    matrix = [[0]*37 for _ in range(37)]
    for i, row in enumerate(projection):
        matrix[29+i][29:] = row
        matrix[29+i][0] = 1
    columns = list(zip(*matrix))
    assert all(matrix[i][i] == 0 for i in range(37))
    assert all(sum(row) % 2 == 0 for row in matrix)
    assert all(sum(column) % 2 == 0 for column in columns)
    full_fan_rows = [tuple(int(i != a) for i in range(37)) for a in range(29)]
    assert rank(full_fan_rows) == 29
    reports = []
    for witness in claimed["witnesses"]:
        basis8 = [tuple((number >> i) & 1 for i in range(8)) for number in witness["H_basis_on_B"]]
        assert rank(basis8) == witness["dimension_H"]
        assert all(dot(a, b) == 0 for a in basis8 for b in basis8)
        code = span(basis8)
        assert min(sum(word) for word in code if any(word)) == 4
        basis37 = [(0,)*29+word for word in basis8]
        constraints = [(1,)*37]+basis37
        dimension = 37-rank(constraints)
        assert dimension == witness["rank_W"]
        assert all(dot(column, constraint) == 0 for column in columns for constraint in constraints)
        assert all(dot(row, constraint) == 0 for row in full_fan_rows for constraint in constraints)
        for word8 in code:
            word = (0,)*29+word8
            assert tuple(dot(row, word) for row in matrix) == word
            assert all(dot(word, column) == 0 for column in columns)
        reports.append({"rank_W": dimension, "dimension_H": len(basis8),
                        "H_codewords_checked": len(code), "column_membership_in_W": True,
                        "I_acts_as_identity_on_H": True, "H_left_annihilates_I": True,
                        "full_fan_row_rank": 29})
    assert [row["rank_W"] for row in reports] == [32, 33]
    return {"projection_rank": 4, "projection_is_idempotent": True,
            "zero_diagonal": True, "even_row_and_column_parity": True,
            "witnesses": reports, "scope": "Binary matrices only, not integer middle counts or actual global colorings."}


def review(packet, frozen):
    bindings = []
    for kind, root, hashes in (("packet", packet, PACKET_HASHES), ("frozen", frozen, FROZEN_HASHES)):
        for name, expected in hashes.items():
            data = (root/name).read_bytes()
            assert sha256(data).hexdigest() == expected, (kind, name)
            bindings.append({"source_root": kind, "path": name, "bytes": len(data), "sha256": expected})
    manifest = json.loads((packet/"AUTHOR_MANIFEST.json").read_text())
    for name, item in manifest["author_files"].items():
        assert item["sha256"] == PACKET_HASHES[name]
        assert item["bytes"] == (packet/name).stat().st_size
    for name, expected in manifest["frozen_parent_notes"].items():
        assert FROZEN_HASHES[name] == expected
    claimed = json.loads((packet/"WHEEL_CODE_CERTIFICATE.json").read_text())
    graphs = graph_replay(claimed["graph_checks"])
    codes = code_replay(claimed["code_checks"])
    matrices = matrix_replay(claimed["binary_matrix_limits"])
    for kind, root, hashes in (("packet", packet, PACKET_HASHES), ("frozen", frozen, FROZEN_HASHES)):
        for name, expected in hashes.items():
            assert sha256((root/name).read_bytes()).hexdigest() == expected, (kind, name)
    return {
        "status": "PASS_INDEPENDENT_WHEEL_SELF_ORTHOGONALITY_REVIEW",
        "scope": "Ordinary conditional theorem for actual globally consistent triple colors and the stated link inventory; no GP37 realization, elimination of all ranks/inventories, H3 proof, or Lean acceptance.",
        "author_code_imported_or_executed": False,
        "bindings": bindings,
        "analytic_review": {
            "boundary_path_wheel_bijection": "PASS, integer multiplicities and fixed center preserved",
            "column_identity": "Only boundary cycles, not all link cycles",
            "endpoint_identity": "Complete K36 partition and exactly18 two-edge paths give C_av+I_av=17",
            "self_orthogonality": "Columns in W and Ih=h imply h^T I=0 and h dot g=0",
            "weight_six_lemma": "PASS, dimension at least3 would yield a weight-two word",
            "binary_matrix_scope": "PASS, rank32/33 examples satisfy only the explicitly stated binary conditions",
        },
        "independent_hypergraph_replay": graphs,
        "independent_RREF_code_replay": codes,
        "independent_binary_matrix_replay": matrices,
        "review_note_sha256": sha256((packet/"INDEPENDENT_WHEEL_CODE_REVIEW.md").read_bytes()).hexdigest(),
        "reviewer_script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, default=HERE)
    parser.add_argument("--frozen-root", type=Path, default=HERE.parent,
                        help="Prior math/erdos827 root containing binary-labels and parity-fans")
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    result = review(args.packet.resolve(), args.frozen_root.resolve())
    data = json.dumps(result, indent=2, sort_keys=True)+"\n"
    receipt = args.packet/"INDEPENDENT_WHEEL_CODE_REVIEW.json"
    if args.emit:
        receipt.write_text(data)
    else:
        assert receipt.read_text() == data
    print(json.dumps({"status": result["status"], "valid_local_hypergraphs": 51,
                      "codes_dimensions_2_3_4": [665, 345, 30], "remaining_binary_ranks": [32, 33],
                      "receipt_sha256": sha256(data.encode()).hexdigest()}))
