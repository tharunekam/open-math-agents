# PR 38 source and mathematical review

**Pass.** The submitted proof establishes the exact H1 leaf for the case red at positions 74 and 83. These colors are hypotheses. The theorem concludes that a red extension at position 217 would complete a three-term red arithmetic progression. It uses zero-based positions.

The reviewed head of tharunekam/open-math-agents is f9f2ab872609a019488b01ba0354882f820b08af. Its sole changed path is proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean, Git blob 4307fad8fbffdda72f12c125b6801e0b8f90bac4, SHA-256 07e67395986fac248f2f0a615e10032744e4b123068799de1993ff3e71d15f33. The immediate registered reduction is Git blob e7eca2d401cd73182a19a5b41e8d4c3421c7c513, SHA-256 29d9ae752c7db35fed715c60cf703908d982750ef490740bc5c4e8970dd8302f. The declared endpoint type is textually identical to that reduction's H1 body; the final OMA.solution applies the endpoint at exactly that type.

## Endpoint and projection

Let the coloring on \(0,\ldots,216\) be red at \(74,83,108,112\) and blue at \(109,110,111\). Assume it avoids red 3-term progressions and blue 15-term progressions of positive common difference. The conclusion is that for some \(d\in\{1,\ldots,108\}\), both \(217-2d\) and \(217-d\) are red.

Color 217 red. The finite obstruction shows that the extended board must have a forbidden progression. A blue progression ending before 217 contradicts prefix avoidance, and a blue progression ending at 217 contradicts the assigned red color. A red triple ending before 217 also contradicts prefix avoidance. Therefore its last term is exactly \(a+2d=217\), giving \(1\le d\le108\). Its first two terms are \(a=217-2d\) and \(a+d=217-d\). Both lie on the original prefix. Thus the Fin 217 projections do not wrap, the natural subtractions do not truncate, and the resulting \(d\) belongs to Fin 109. Values of the extension above 217 are unused.

The source's introductory comment says "(108,120)". Its formal hypotheses, mask, initial red choices, gap proof, and registered statement all use the open interval \((108,112)\). This is a comment error. The immediate reduction also needs its H2, H3 and H4 branches covering red74/blue83, blue74/red77 and blue74/blue77. This submitted file proves one child directly. Its endpoint and evidence do not establish the modular parent or the full van der Waerden number.

## All 168 finite checks

The ordinary replay parsed every explicit source state, matched each parent to its exact ordered children, and verified that all 340 states are reachable from the cited root. The outer proof has 167 binary splits, five checked single-red forces, and 168 calls to the recursive checker with fuel 218. All 168 returned true. Their internal searches contained 55,447 binary splits, 154,837 forced-red steps, and 55,615 contradiction leaves. The per-call record includes every leaf state number and starting heap index.

The replay independently reconstructed all 1,590 fifteen-term AP masks, the nibble-packed convolution kernel, the mark update for every board point, and the decode lookup on every one of the 1,604 relevant slots. It tested the 240 possible selector-threshold/count pairs and all 47,524 two-point cases of the red-triple exclusion mask. The geometric exclusions are \(2p-r,2r-p\), and the integer midpoint \((p+r)/2\). These account for every possible role of the new point in a forbidden red triple.

The proof's compatibility predicate contains every genuinely red point among the remaining candidates. Erasing a known nonred point preserves this property; choosing a known red point removes only points that would complete red triples with known reds. Every legal 15-term AP must contain a red point by the no-blue hypothesis. A row with zero remaining candidates contradicts compatibility. A row with exactly one candidate forces that point red. A split checks both red and nonred branches. The helper rechecks row bounds and actual remaining masks before declaring a conflict or force; its selection hints do not supply mathematical hypotheses. Fuel exhaustion and an unknown action both return false.

A separate clause-based search derived unsatisfiability directly from 11,772 red-triple clauses, 1,590 blue-progression clauses and eight fixed colors. Its separately written verifier checked 2,068,345 unit reasons, both descendants of 50,430 splits and all 50,431 contradiction leaves. The uncompressed trace SHA-256 is b23cc9421421bf0923f1b6b76d2f0adeae49e93f10be0078cb26ec723694dcfd.

Run python replay_certificates.py /path/to/checkout at the reviewed head to regenerate REPLAY.json. The separate clause-based computation is documented in independent_coloring_review.md. These are source and ordinary mathematical checks. The controller separately handles hosted workflow run 46374304483 and its artifact and axiom binding; no additional Lean compilation or hosted artifact download is claimed here.
