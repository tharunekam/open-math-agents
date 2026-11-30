# A390799 exact candidate check

This support revision runs the unchanged official checker once for the registered finite target `oeis-a390799.R1.H1`, at clean candidate `b8bc4b8970bd097be0985092c68c3f4b818f2958`, whose sole parent is `8a95228c01bfece5b4f3cc7b4dd32aa6aae57751`. Its only change adds the canonical 464-byte proof file.

The source review independently verifies the literal 1-through-40 case split and two agreeing finite representation enumerations. The execution review binds the single-target manifest, original checker and linter, pinned Lean/Mathlib runtime, exact candidate checkout and permitted axiom gate. Source review and arithmetic enumeration do not claim Lean acceptance. The actual compiler receipt will determine the result.

The active workflow contains only A390799. Earlier accepted A276825 and repaired A387940 sources are preserved at support revision `2ba6683aebd81582744e2661d31dcabba4070193`; their normal PRs 62 and 80 are now merged into the selected repository. This revision does not repeat those checks or the cache experiment.

Root owns worker w01 generation 10 and A390799 target generation 1 under run `w01-finite-continuation-20261130T0740Z`. The support workflow performs no coordinator, PR or merge writes. Publication requires actual acceptance plus the original coordinator publication transition and a normal PR check. The unbounded H2 and parent conjecture remain unresolved.
