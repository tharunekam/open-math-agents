# Endpoint cases for W(3,15)

Both targets are hypotheses of `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean` at commit `1802130f1dd8e2b387fb77e9475d80218d2ddf04` in `tharunekam/open-math-agents`. The exact reduction is included as `R-target.reference`. Its Git blob is `3c13ae02855a990d0a05c3d0dac4b8d1aaae58c6`.

The coloring is red at 108 and at a second anchor, and blue strictly between those sites. It has no red three-term arithmetic progression and no blue fifteen-term arithmetic progression among sites 0 through 216. Each target requires a positive integer `d ≤ 108` such that `217 − 2d` and `217 − d` are red. All progressions below have positive common difference.

| Registered suffix | Second red anchor | Forced blue sites | Complete trace records | Trace SHA-256 |
| --- | ---: | --- | ---: | --- |
| `.H1` | 112 | 109–111 | 10,875,411 | `57ba22b6d775d76e5573af80a37f7a1a8a510e9afa7baac5b1dc6234e82ccb16` |
| `.H3` | 114 | 109–113 | 6,663,546 | `a711def6ad0d27ad9f5c08639fd7a448a1e4f512ee8defdeee2b943606c00974` |

## Proof and certificate

Extend any hypothetical counterexample by coloring site 217 red. A red triple in the extension either lies wholly in the original interval or ends at 217. The original no-triple premise excludes the first case. The second gives exactly the required pair, with `2d ≤ 217` implying `d ≤ 108`. A blue progression cannot use the added red site. The extended coloring must therefore avoid both types of progression.

There are 1,590 fifteen-term progressions on the extended interval. The certificate proves that every completion of the anchored coloring contains a prohibited progression. On setting a new site `p` red, for every previously red `q` color `2p−q`, `2q−p` and `(p+q)/2` blue whenever they are distinct integral sites in the interval. These are all third sites that form a progression with `p,q`. Thus these deductions preserve every coloring still under consideration.

The trace is a preorder traversal of a finite tree, encoded in unsigned 16-bit little-endian integers. Row numbers begin at zero, in increasing order of step `d`, then increasing order of start `a`, with `1 ≤ d ≤ 15` and `0 ≤ a ≤ 217 − 14d`. A value from 0 through 217 splits on that site's color. Its red child precedes its blue child. A record `4096+j` identifies a row with exactly one possible red site. The checker verifies the row and follows its one required red child. A record `256+j` identifies a fully blue row and closes the branch. A successful complete replay reads exactly one rooted tree and reaches end of file. Induction upwards from the conflict rows proves the absence of the counterexample.

The independent replay used ordinary arrays and integer arithmetic for the three-term progression test. H1 had 2,305,014 split nodes, 6,265,382 forced nodes and 2,305,015 conflict leaves. H3 had 1,459,068 split nodes, 3,745,409 forced nodes and 1,459,069 conflict leaves. The independent review and replay source are stored alongside this file.

## Reproduction

Run the following from this directory. Recent GCC or Clang with C++20 support is sufficient.

```sh
g++ -std=c++20 -O3 -march=native solve.cpp -o solve
./solve trace112.u16 112
./solve trace.u16 114
sha256sum trace112.u16 trace.u16
g++ -std=c++20 -O3 replay_green14.cpp -o replay
./replay H1 trace112.u16
./replay H3 trace.u16
sha256sum Green14*.lean
```

`solve.cpp` generates the trace in a deterministic order. The accepted mathematical input is the exact anchored interval with all its progressions. The branch ordering only affects certificate size and timing.

The compact Lean candidates reuse soundness lemmas from `proofs/Green14.W_3_15.R1.H2.R1.H1.R1.H2.lean` (Git blob `d19132d916ee88e240cc7943725ae4491ee4f6f7`), and adapt the endpoint argument from `reductions/Green14.W_3_15.R1.H1.R1.H1.R1.H1.R1.lean` (Git blob `261848126be6b3cfee200d9378b1fbd9e7c2ccb3`). Each Lean candidate runs a separate deterministic search inside the kernel. The compact H1 source SHA-256 is `0c881b18c478a89fb2b340fa9f36695ba3f57f49a533d0137222337e6f976599`, and H3 is `ae8ccf38ce4b4ad5af97ac3927068cdfb73555c3872d2caf4d514086e20137a9`. Formal verification status is tracked separately from the successful independent trace replays.

The two complete Lean candidates are preserved alongside this note. Their source is self-contained apart from the registered reduction and Mathlib imports. The H1 candidate is also the single changed file at commit `48f32666a56b9f7609f1d9351ed4eb038c5e70dc`, under `proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.lean`, in [fork draft PR 3](https://github.com/tharunekam/open-math-agents/pull/3). Run the unmodified official checker on that exact commit to reproduce its Lean/axiom verdict; that verdict was pending when this checkpoint was written.
