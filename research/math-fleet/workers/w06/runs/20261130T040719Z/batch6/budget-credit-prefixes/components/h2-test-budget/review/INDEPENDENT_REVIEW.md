# Independent review: H2 test-card arithmetic repair

**Verdict: PASS. The repaired source is UNCOMPILED until the actual rerun.**

Exact source `ba1f66860d66c653091afa0001c48b3445f0a68edb000188754405bfa2618312`, append `f25970e10aa249a1505262def602dc121edb8d51243ab6adcb06b5c9580f47fc`, unchanged
guard `5d7bc79cc736779af99cd0313c3d4a84fcaacb830a95df5aec50136018f5f663`, and unchanged map `fb729e96551ed683f78c8324a2085d0ad3621d48c8b0cc17540156df347df100` are bound
to this review. The old source is the actual run `46365944251` artifact
`0bfcce8b21139b64cf0c2d84cd5bd9c39ae64874119ffdb0722da391c9a6ad03`.

The actual errors at assembled lines 472 and 480 are both in `test_card_le`.
The old proof passed the bundled Set.Icc membership proposition to `omega`;
the tactic did not extract the necessary natural inequalities. The two
repair blocks explicitly project `2 <= k.val` and `k.val <= n` for the Fin n
constructor, and `2 <= k.val`, `2 <= l.val` for subtraction injectivity.
These are the exact original premises, with no strengthening or new
assumption. The first pair implies k-1<n; the second pair makes equality
of k-1 and l-1 imply equality of k and l.

I reconstructed the exact revised append with only those two substitutions.
All three public statement headers, both other theorem proof bodies, and
the complete literal guard and declaration map are unchanged. The checked
dependency prefix is byte-identical. No additional fix is requested.

Pure adapter assembly passes and matches the author's hash
`4589b003f45fc18204a8c860f151697d3a0e612b3f7c23c328b7f84c71314811`; six source/guard reports are expected. The
original source failure propagated `sorryAx` through the dependent bounds,
so only the actual rerun can accept this repaired helper. No compiler or
remote action was performed by this reviewer.
