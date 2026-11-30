# Every even index: verified integrality

The literal A086811 integrality formula is now kernel checked for every even
n >= 2 and every prime q > n, with no auxiliary coefficient, pairing, prime
existence, or numerator-parity assumptions. The exact n = 2 value is 3.

[Native run 46357410448](https://github.com/tharunekam/open-math-agents/actions/runs/46357410448)
checked commit e4a884b2acd629840d40532801c87c9a497bd891 and manifest
24379472803db0b6fb1e3318a855fa241b1912128c87e6c294ef58da44f59635.
All 17 source modules and AxiomAudit exited zero. The 114 unique actual axiom
reports matched the manifest and used only propext, Classical.choice, and
Quot.sound (or no axioms). The independent review and redacted evidence are
preserved under review/ci-114-success-review.json and ci/46357410448.

The proof combines exact integer/rational normalization, actual cyclotomic
coefficient identities, a divisor pairing, primorial/Bertrand arithmetic, and
a symbolic boundary computation. The w10 coefficient/divisor sources were
reused from this same repository and recompiled in w07's isolated public
Mathlib project. The older w10 runtime/bootstrap was not copied or executed.

This proves the even-index integrality conjunct. General odd-index Lean
integrality and general nonnegativity remain separate obligations. The
ordinary all-index integrality reconstruction is a known mathematical result,
not an originality claim. No official complete-catalogue acceptance, new
submission, or parent closure is asserted.

The next 154-declaration candidate preserves every one of these 17 source
files byte-for-byte and extends the finite partition route. Hosted execution
is recorded separately from device execution: no connected device run has
been observed.
