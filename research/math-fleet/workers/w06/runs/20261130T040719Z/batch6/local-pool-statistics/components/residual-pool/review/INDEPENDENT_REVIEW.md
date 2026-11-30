# Run-4 residual repair: independent review

**PASS for the narrow source repair. Actual Lean rerun remains pending.**

The reviewed new source is `bac57b0570e03caf95cb8030c6812509f167ac6b7381430709bb27ebec231137`; the unchanged raw guard is `7674f70835d925dc06cdb156529d716d866a67da56378740e43e905dc9b0ab90` and declaration map is `8e58614b03bc0fcfb0ada118658c6891fd928d60e38eb3ceb62e296e6ffbcad0`. The actual failed run is `46363804420`, helper `residual-pool`, with diagnostic log SHA256 `cfd7e648464c6f8fe484bfff22efd40aa9317340cc926d967d2db151f3912573`. The prior source bytes were compared directly with the retained actual input.

Add exactly one pair of parentheses around the sum of two indicator terms in the private filter-loss decomposition, keeping both occurrences of x within the finite-sum binder.

The actual compiler reported the two out-of-scope x occurrences at line 1406. The added parentheses give the intended sum of the two per-element indicators, so sum_congr and subsequent sum_add_distrib apply to the intended equality. The private calculation has the same mathematical content; all public statements, guards, declaration names, and dependency bytes are unchanged.

The literal statement headers are unchanged. Pure source/guard policy and audit assembly pass, yielding 2 expected paired axiom reports and assembled SHA256 `69245d092489799fdbb291ed8f2c286bbe5b66e2830095a638f9237eef81bc40`. The actual failed artifact and recovery reports remain unaltered. No compiler, extra test suite, author-file change or remote mutation was performed. No further definite source defect was found by inspection; neither source review nor the repair itself confers kernel acceptance.
