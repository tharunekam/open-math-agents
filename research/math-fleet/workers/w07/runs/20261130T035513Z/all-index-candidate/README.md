# Complete all-index integrality candidate

These five modules add 44 named declarations to the 154-declaration partition
candidate. The combined 198-declaration proof is source complete, including
all mathematical dependencies, but has not yet passed its native compiler run.
The preceding all-even integrality result remains separately verified.

The final statement has exactly the assumptions n>=2, q prime, and n<q.
It concludes that the literal rational cyclotomic expression is an integer.
No coefficient identity, finite expansion, divisor pairing, prime availability,
or numerator parity is left as an assumption of that final theorem.

The chain uses formal power-series units to prove the normalized cyclotomic
Mobius product, identifies finite factors through the requested coefficient
degree, proves the actual cyclotomic coefficient expansion, and discharges the
previously explicit finite-model hypothesis. The raw-support prime toggle
then supplies parity for n>=5; exact small cases cover 2, 3, 4.

The normalization C1=1-X is handled explicitly. Its degree 0 and degree 1
coefficients are not identified with Phi1; agreement is used only at n>=2.
The q>n hypothesis ensures q avoids every positive part up to n, while q
coprime to the actual divisor follows from the primorial index.

Each component has ordinary/source review, linked by exact hashes in
MANIFEST.json. A native Lean compile, literal root-qualified target guard,
and complete audit of all 198 named declarations are still required.

This is a formalization of a known integrality result, not a claim of a new
mathematical theorem. General nonnegativity remains unresolved. No official
catalogue acceptance, parent closure, submission, or device execution is
claimed by this source checkpoint.
