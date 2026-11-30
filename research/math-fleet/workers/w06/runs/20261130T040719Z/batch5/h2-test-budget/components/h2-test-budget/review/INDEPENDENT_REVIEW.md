# Independent review: H2 finite tests and strict loss budget

**Verdict: PASS for mathematics, literal guards, source inspection, and exact
assembly binding. Kernel status: UNCOMPILED. No fix requested.**

Source `0bfcce8b21139b64cf0c2d84cd5bd9c39ae64874119ffdb0722da391c9a6ad03`, append `aec19eb00c5a59849b4f622d1ae2818c50d207c0a7d501ec99e34c2161eadb41`, guard
`5d7bc79cc736779af99cd0313c3d4a84fcaacb830a95df5aec50136018f5f663`, and declaration map `fb729e96551ed683f78c8324a2085d0ad3621d48c8b0cc17540156df347df100` are the exact
frozen files reviewed. The reviewer did not author or edit them.

## Three statements

1. `test_card_le`: the guest index map sends k to k-1. The interval premises
   2 <= k <= n justify both its Fin n bound and subtraction injectivity.
   This argument also covers n=0 and n=1, where the interval is empty. The
   row-test/cardinality product and the column-test product add to at most
   2*n^2. Both actual test families are present.
2. `loads_below_deletion_budget`: n>=2 gives positive W and positive
   C=2*n^2. The exact checked potential theorem yields the per-test upper
   load bound; the exact checked logarithmic budget theorem makes that bound
   strictly smaller than mu^2*p*n/256. Ring arithmetic identifies this with
   mu^2*(p*n/2)/128. No hidden nonnegative-credit or mu<=1 hypothesis is used.
3. `row_column_losses_below_budget`: the row term is the literal triple
   intersection D(u) intersect A(k) intersect used(u,k). The column term
   keeps membership in D(u), eligibility in A(k), and used-set membership.
   Selecting the respective Sum constructors gives precisely the stated
   local-pool loss premises. No schedule or freezing theorem is assumed
   proved by this wrapper; each host may receive its own frozen used set.

## Literal guards and provenance

All three guard headers match the source statements after exactly expanding
`Test n` into `(Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)` and ignoring
formatting whitespace. No premise or conclusion changes. Root-qualified
applications target the named source declarations.

The full source contains the exact checked potential prefix
`17244f225fa92ff7a2150c0356114f54fe948e4bd5f65d7f7834d6bb275c75e2` and the checked budget source
`03a3d8991235fbdc9d9839d2aedc7be8c2cb43f14b3614c9c38a2b1f42d840cd` with only its duplicate leading Mathlib import
removed. There are 2 separator newline bytes before the normalized budget and
2 afterward, followed by the exact new append. This equality was checked
byte-for-byte. The cited dependency APIs and constants match the proof calls.

Pure adapter policy and assembly checks pass. Assembled SHA256:
`288b7a0c5bae51a0ec1468bc4f4161feac0071a5b7458b20588d93c1cfec2477`. Six paired source/guard reports are expected.
No compiler invocation or remote action was performed for this review.
