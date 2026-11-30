# Exact positive factorial-pair attainment at 720

The candidate proves the existing `oeis-a108069.R1.H1`: four belongs to the range of the sequence counting ordered positive pairs with `i! * j! = n`.

At `n = 720`, the proof first establishes the universal cutoff: any index at least seven has factorial at least 5040, while the other factorial is at least one. Thus both indices are below seven. The filter equality retains the two positive lower bounds and reduces the original interval product to the 36 pairs in `1..6`. Ordinary kernel reduction verifies exactly the pairs `(1,6), (3,5), (5,3), (6,1)`.

Proof SHA256: `b355b5905abe4b964c77ad3869023e70fffa835ec2c1bbe5fba10bd7ded9a615`. The source explicitly credits the accepted A108068 cutoff argument. Independent source review and unchanged local lint pass; actual hosted Lean compilation remains pending here.

This is attainment only. The universal upper bound H2 and full maximum conjecture remain unresolved. The [primary OEIS entry](https://oeis.org/A108069) uses ordered positive indices, matching the formal statement.

The independent reviewer inspected the unbounded cutoff argument separately from the 36-case enumeration. Read `REVIEW.json` and `REVIEW.md` for the exact scope. `verify_finite_pairs.py` reproduces the ordinary finite enumeration; it is not a replacement for Lean.

The isolated verifier reuses the same unchanged checker and runtime pins as A350012. Both workflows share one concurrency group to serialize this worker's checks, and neither changes w10.
