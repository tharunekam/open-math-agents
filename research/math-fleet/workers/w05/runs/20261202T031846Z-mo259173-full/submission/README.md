# A degree classification over finite cyclic rings

**Proposed catalogue ID `mo-259173-ideal-degree`**. The candidate answers the arbitrary-function question in MathOverflow 259173 under all four properties proposed by its author. This ID awaits maintainer registration. The existing project entry `mo-259173` poses a separate question about ordinary polynomials modulo a prime square. [Original question](https://mathoverflow.net/questions/259173/chevalley-warning-for-finite-rings-the-degree-of-a-non-polynomial) · [Existing catalogue entry](https://lefttosolve.com/p/mo-259173)

For every \(m\ge2\), the proposed degree exists in every arity over \(\mathbb Z/m\mathbb Z\) **if and only if \(m\) is a prime power**. The degree is defined on all functions, is bounded above by the total degree of every ordinary polynomial representative, obeys the sum and product inequalities, and costs at most \((m-1)s\) on functions determined by \(s\) coordinates. A system with degree sum below the number of variables cannot have a unique common zero.

## Proof guide

1. **Prime powers.** Replace each coordinate by a sum of \(m-1\) Boolean inputs plus an anchor. The formal proof represents the pullbacks by finite sums of Boolean predicates with bounded coordinate supports. Finite sums preserve the maximum support bound, and products add support bounds. Expanding each polynomial in monomials proves compatibility with its ordinary total degree.
2. **The zero count.** The shifted binomial coefficient \(\binom{m-1+h}{m-1}\) modulo \(p\) detects whether \(m=p^a\) divides \(h\). If a system had a unique root, anchoring there would give a Boolean indicator supported at a single point. Its degree must equal the dimension of the Boolean cube. This forces the original degree sum to be at least the arity. The restricted-variable prime-power result is due to Brink. [Brink, *Chevalley’s theorem with restricted variables*](https://www.davidbrink.dk/Chevalley.pdf)
3. **Moduli divisible by two distinct primes.** For two distinct prime divisors \(p,q\) of \(m\), choose powers \(A=p^a\) and \(B=q^b\) exceeding \(m\). Two low-degree tests applied to the number of nonzero coordinates detect its divisibility by \(A\) and \(B\). Multiplication by \(m/p\) and \(m/q\) places their values in additive subgroups with trivial intersection. In the chosen dimension the combined test vanishes only at the origin, yet the locality and addition bounds force its degree below that dimension. This uses the Boolean weak-OR construction of Barrington, Beigel, and Rudich. [Barrington–Beigel–Rudich, Theorem 2.1](https://www.cs.umd.edu/~gasarch/TOPICS/CRT/BBR.pdf)

The Lean declarations `admissible_prime_power` and `prime_power_of_admissible` prove the two implications. `OMA.solution` proves the exact type of the proposed statement `OMA.S_mo_259173_ideal_degree.main`.

## Replay

Use Bash, `lake` on `PATH`, and a `formal-conjectures` checkout with its cached dependencies. The checked versions are Lean `v4.33.1`, `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

```bash
bash replay.sh /path/to/formal-conjectures
```

The script builds the statement under `OMAStatements.S_mo_259173_ideal_degree` in a temporary directory. Its one statement placeholder produces the expected warning. The proof compiles with warnings treated as errors. An independent type guard checks `OMA.solution` against the root-qualified declaration, and the axiom audit checks for exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Catalogue review

The candidate consists of `statements/mo-259173-ideal-degree.lean` and `proofs/mo-259173-ideal-degree.lean`. Maintainers can assign the proposed ID, review the statement translation, and then run the project proof checker against the merged statement. The local replay records kernel verification of the candidate pair. The project’s normal statement and proof reviews determine catalogue acceptance.
