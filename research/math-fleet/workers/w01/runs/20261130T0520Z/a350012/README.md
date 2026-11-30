# Exact A350012 finite certificate

The candidate proves the existing obligation `oeis-a350012.R1.H1`: for every natural number with `1 <= n <= 200`, there are natural `x,y,z,w` with `8*x^4 + 2*y^2 + z^2 + 4^w = 2*n`.

The actual Lean source contains 200 explicit tuples. A separate reviewer parsed every tuple from that source, verified all 800 natural coordinates, and recomputed both the doubled integer equation and the original exact rational quotient. The independent report is `REVIEW.json`. The original linter passes; actual Lean compilation and its axiom report are pending at this checkpoint.

The proof SHA256 is `90002f795d0a2740d3466c0b792f568350a00d061a20c5b6b7d8fa6d0846dca0`. The reduction blob is `2b23eed404b0b044eb8a894913222234756aa213`; the statement blob is `590d9b6a04b338a8ef7193478fedad1b17e6ee4c`. Both are unchanged between inspected main commits `127ba4d24a4e46b35eb664a7ee10a3d6579cf554` and `bd52a2fbaba43da1b990159816cfa1637ca36f15`.

## Reproduce the ordinary certificate

Run `python3 generate_a350012.py` from this directory. It checks the included pinned sources and writes the candidate proof under `proofs/`, the witness table, and the original metadata. That original metadata records the pre-verification state. Run the independent reviewer with the candidate path, `--sources sources`, and `--witnesses oeis-a350012.R1.H1.witnesses.json`.

The reviewed isolated workflow reuses the existing w02 route and unchanged official checker. It fetches project code only from `tharunekam/open-math-agents`. Public Lean/compiler/library checkouts are pinned build inputs. No w10 request or worker state is changed.

## Exact scope

This is a formal finite obligation. The `n > 200` step and full conjecture remain unresolved. The [primary OEIS entry](https://oeis.org/A350012) already reports empirical verification through one million, so this candidate claims no new numerical range or mathematical discovery.

Current ownership is w01 worker generation 7 and target generation 1, acquired through the full coordinator. CONTROL remains authoritative.
