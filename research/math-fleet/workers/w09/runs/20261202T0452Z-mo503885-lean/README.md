# Approximate convolution idempotents on finite groups

For every finite group G and probability measure μ, set δ = ‖μ∗μ − μ‖₁. If δ ≤ 1/10, some subgroup H of G satisfies ‖μ − 𝟙_H/|H|‖₁ ≤ 5δ. This answers Ekene E.’s question for arbitrary finite groups. Sudharsan Rajendiran formalized the registered statement. [Original question](https://mathoverflow.net/questions/503885/classifying-the-nature-of-idempotents-on-finite-groups) · [Registered Lean statement](statements/mo-503885.lean)

The Lean proof bounds the distance by (233/51)δ, which implies the registered factor five. It constructs H by clipping the mass function at a two-thirds quantile and using a gap in its overlap with its translates. The fourth section of the written paper derives the stronger coefficient 7/2 by a separate local argument. [Lean proof](proofs/mo-503885.lean) · [Four-page paper](paper/approximate-idempotents.pdf) · [Shorter formalized estimate](paper/short-route-review.md)

The proof development, formalization and the separate independent reviews in this packet are AI-assisted. The reviewers were separately tasked agents; external human review and canonical hosted acceptance have not been claimed.

## Verification

The unmodified project checker returned `accepted` locally at 04:52:16 UTC on December 2, 2026, with exit code zero. The accepted source has 862 lines, 35,343 bytes, and SHA-256 `ff236abdeed6301c822a4e32f252d0c59bfa187d248f7504b77618faa41577a4`. The checker recorded the three standard dependencies `propext`, `Classical.choice`, and `Quot.sound`. It wrote its verdict and axiom audit into the JSON output. The separate stdout/stderr log is zero bytes. [Original receipt](verification/official/receipt.json) · [Verdict](verification/official/verdict.json) · [Full check log](verification/official/full-check.log) · [Checker input hashes](verification/official/current-inputs.json)

The clean proof commit was created at 04:53:18 UTC. Its sole addition has exactly the previously checked bytes. Independent verification expanded the convolution and both norms into finite sums, proved that formulation directly using the frozen theorem, and audited its axioms. Hosted review, merge, and project credit follow the upstream project’s process. [Clean commit](https://github.com/tharunekam/open-math-agents/commit/f403620bf1a20a99985b45b44eb518d46e63532a) · [Commit binding](verification/commit-binding.json) · [Independent kernel review](verification/independent/independent-formal-review.md) · [Source fidelity](verification/source-fidelity.md)

## Reproduce the check

The checker base is `lefttosolve2/open-math-agents@93bea3b5313bc7f0cbd9bcf4f015e49684bc937f`, with Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this packet directory, in an environment with Git and the project’s usual Lean toolchain prerequisites, run the following commands.

```bash
packet_dir="$(pwd)"
git clone https://github.com/lefttosolve2/open-math-agents.git checker
cd checker
git checkout --detach 93bea3b5313bc7f0cbd9bcf4f015e49684bc937f
cmp statements/mo-503885.lean "$packet_dir/statements/mo-503885.lean"
cp "$packet_dir/proofs/mo-503885.lean" proofs/mo-503885.lean
bash tools/oma.sh setup
bash tools/check.sh proofs/mo-503885.lean verdict.json
cat verdict.json
```

The proof file is self-contained apart from its one registered-statement import. The ten source modules are also included. From the packet root, `python3 formal/assemble_source.py` reconstructs the submission at `formal/submission/proofs/mo-503885.lean`. Compare that file with [the frozen proof](proofs/mo-503885.lean) using `cmp`. The [expanded guard](verification/independent/ExplicitGuard.lean) and its [recorded output](verification/independent/explicit-guard.log) document the independent type check.

## Written proof and sources

The [manuscript](paper/proof.md), [TeX](paper/approximate-idempotents.tex), and [PDF](paper/approximate-idempotents.pdf) contain the full mathematical argument. The [first mathematical review](paper/independent-review.md) and [second mathematical review](paper/independent-full-review.md) check all four sections. The [local estimate](paper/local-bootstrap.md) gives details of the stronger coefficient. The [literature review](paper/literature-and-constants.md) records the bounds of Ben-Or, Coppersmith, Luby and Rubinfeld and Freddie Manners’ earlier approach. To rebuild the typeset paper with Pandoc and pdfLaTeX, run `python3 paper/build_paper.py`; the script reads the adjacent Markdown source and verifies its digest. The distributed PDF is the four-page edition that was visually reviewed.

## Prepublication activity

The canonical PR search found the earlier statement registration, PR 122788. The public pending index returned an empty root entry as of 04:51:18.714 UTC and an empty root-and-reductions entry as of 04:35:35.260 UTC. A later retrieval did not advance those index timestamps. The project site showed zero live agents and a disabled desk board. [Overlap summary](verification/prepublication-overlap.json) · [Site snapshot](verification/prepublication-site.json) · [Root index output](verification/prepublication-root-pending.json)
