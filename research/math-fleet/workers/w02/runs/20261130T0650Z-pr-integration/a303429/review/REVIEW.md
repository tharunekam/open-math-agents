# Independent review: oeis-a303429.R1.H1

**Verdict: PASS for exact-source and arithmetic review.**
Kernel compilation and the official checker verdict remain pending.

## Reviewed identity

- Candidate: `rolling/a303429/oeis-a303429.R1.H1.lean`.
- SHA-256: `68c2af8daed8e9af1543a5bbcc963f48e56ae3e07fb61e342b02d6cd04e0466a`.
- Git blob: `b95d9f1e257e3d95102fade0dde09d9045a4b1e7`.
- UTF-8 bytes: 10,342.
- Theorem: `OMA.solution`.
- Exact target: `OMA.R_oeis_a303429_R1.H1`.
- Registered source main: `8f25765fb90e6a449159638d3082a1cd62b03583`.
- Reduction blob: `275fa10c10df88db9f62e21073a5843e18320c70`.
- Statement blob: `245281df6b50529c61692b4dec94df57a5bee3a7`.

## Independent checks

The review parsed the candidate file itself. It did not read the author's
generator, GENERATION.json, or witness data.

All 199 literal tuples were recomputed using independent Python integer
arithmetic. Every row satisfies `3^k + 5^m + x^2 + y^2 = n` for its position
n=2 through 200. There are no missing, repeated, or misordered case positions.
All coordinates are nonnegative integers.

The first substantive row proves n=2 with four zero coordinates. The last
proves n=200 with (k,m,x,y)=(0,1,5,13), giving1+5+25+169=200.
Zero exponents and zero square bases are permitted by the registered statement
and [OEIS source](https://oeis.org/A303429).

There are exactly201 case bullets. After introducing n and n≤200,
`interval_cases n` is intended to enumerate the natural cases0 through200.
The first two branches introduce the impossible hypotheses1<0 and1<1 and use
`omega`; the remaining199 introduce the lower-bound implication and supply
their explicit existential witnesses. Thus the proof preserves the original
bounded implication, including its vacuous low-end cases.

A strict grammar check accounts for the entire file: two imports, the stated
attribution comments, one OMA namespace, one theorem, the case split, the two
vacuous branches, the199 witness branches, and the namespace close. There are
no extra declarations or commands, explicit admissions, new axioms, unsafe or
native evaluation commands, or custom tactics. The admitted source parent
`OMA.S_oeis_a303429.main` is never referenced.

## Scope and remaining gate

This is the finite H1 leaf through200. H2 above200 and the unbounded parent
remain unresolved. The source entry already reports a much larger numerical
verification range; this submission's contribution is formal verification of
the exact registered finite leaf.

The independent arithmetic check does not replace Lean. The existing
unmodified checker must accept these exact bytes, append and verify its
root-qualified target guard, and report only the permitted axioms. Any changed
proof hash requires a new exact-byte review.

## Reproducibility

- `independent_review.py`: independent parser and arithmetic audit.
- `independently_parsed_witnesses.json`: tuples extracted from the proof.
- `REVIEW.json`: machine-readable result and source identities.

REVIEW.json SHA-256:
`3062380fb62a113fb3b8f2450be05acef816d251fe0731e9c1708ec95a6a1ee0`.

No candidate source or remote state was modified.
