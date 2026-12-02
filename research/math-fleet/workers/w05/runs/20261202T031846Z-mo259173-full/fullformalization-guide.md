# Reading the full Lean proof

The final declaration, `MO259173.Positive.full_classification`, classifies every modulus $m\ge2$. Its left-hand side asks for a degree on **all** residue-valued functions in each arity. Its right-hand side says that $m$ is a positive power of a prime. The arity, system size, equations and polynomial representatives are all quantified. Read `Registration.Admissible` and `Registration.Classification` first, at lines 36 and 48 of [FullClassification.lean](FullClassification.lean).

## How the Boolean representation works

The manuscript uses the unique multilinear polynomial for a function on a Boolean cube. Lean uses a sum of predicates on small sets of coordinates. A Boolean input is the finite set of its true coordinates. Each `Atom` has a predicate, a determining set, and a proof that agreement on that set determines its truth value. A finite family represents a residue-valued function when its count of true predicates equals that function modulo $m$. The certificate bound $d$ bounds the size of **each** determining set. The family can have arbitrarily many members.

The two descriptions have the same degree bounds. A predicate on $s$ bits has a multilinear expansion in those $s$ bits, by subset inversion over the coefficient ring. Conversely, a monomial is the predicate that all bits in its support are true. Repeating that predicate a number of times matching its coefficient modulo $m$ represents its contribution. This correspondence explains the two presentations. Lean proves every required inequality directly from the predicate certificates.

| Part of the argument | Lean declarations | What to verify |
| --- | --- | --- |
| Addition, product and local functions | `Represents` (350), `Represents.add` (377), `Represents.mul` (416), `represents_of_dependsOn` (430) | Concatenation adds counts. Pairing two true predicates multiplies counts and uses the union of their supports. Every function of $s$ bits has a certificate of bound $s$. |
| Indicator of one equation | `choose_indicator` (60), `represents_zero_indicator` (581) | Put $m=p^a$ and $b=m-1$. If the family has $H$ true predicates, adjoin $b$ always-true predicates and count its $b$-element true subfamilies. This gives $\binom{b+H}{b}$, the manuscript’s coefficient of $z^b$. Modulo $p$ it is 1 precisely when $m\mid H$. Each chosen subfamily uses at most $bd$ coordinates. |
| A unique common zero | `cube_singleton_lower_bound` (501), `boolean_system_bound` (622), `degree_no_singleton` (796) | A predicate missing a coordinate has alternating sum zero by pairing inputs that differ at that coordinate. The indicator of the empty input has alternating sum one. Multiplying the individual zero indicators therefore gives a lower bound equal to the number of bits. |
| Degree on the original ring | `expand` (704), `AnchoredBound` (728), `degree` (754), `represents_polynomial` (665), `admissible_prime_power` (822) | For each anchor $u$, replace coordinate $i$ by $u_i$ plus its block’s Hamming weight. Each block has $m-1$ bits, so only the empty input maps to the anchor. The least certificate bound valid at every anchor exists by locality. Every coordinate substitution has degree at most one, which bounds the degree of each ordinary polynomial representative. |
| Obstruction for two prime divisors | `degree_detector` (177), `scaled_sum_zero_iff` (207), `incompatible_of_prime_divisors` (267), `prime_power_of_admissible` (308) | Choose coprime prime powers $A,B>m$. The combined detector vanishes exactly when $AB$ divides the number of nonzero coordinates. The arity $n=(m-1)\max(A-1,B-1)+1$ lies below $AB$, so only the origin is a root. Its terms each depend on at most $\max(A-1,B-1)$ original coordinates, forcing degree below $n$. |

The positive proof works for arbitrary finite systems, including the empty system. The negative proof needs only one equation. In both directions the locality cap applies to a determining set of coordinates inside the original ambient space. The formal statement starts at $m=2$. The manuscript separately treats the one-element ring.

## Reproduce the check

Use a built Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474` with Lean `4.33.1`, or the formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned dependencies built. From the directory containing this guide, give the checkout path to the standalone replay script.

```bash
bash check.sh /path/to/formal-conjectures
```

The script uses Bash, Lake and a writable temporary directory. It compiles a fresh copy of the proof with warnings treated as errors, then checks the declarations in `Audit.lean` against the three expected transitive axioms. The supplied historical verification receipts record the original runs. The later package replay is recorded in `portable-replay.json`.

The audit lists the transitive axioms for both directions and the final equivalence. The exact standalone source has SHA-256 `fe1ebb8205b867a0827f99a4dbfb9e40d6ffe8641c2eb8e135b930db06f7e5a9`. Its three declarations report only `propext`, `Classical.choice` and `Quot.sound`. [Independent verification receipt](independent-verification.json)

## Scope and attribution

The existing project theorem on ordinary polynomials modulo $p^2$ follows from Aichinger and Moosbauer and already has a credited formalization. The classification checks the degree requirements for arbitrary functions and every integer modulus $m\ge2$. Brink’s restricted-variable theorem and the Boolean composite-modulus construction of Barrington, Beigel and Rudich provide context for the two directions. The replay establishes the stated Lean theorem. Historical priority and project acceptance require separate evidence. [Original question](https://mathoverflow.net/questions/259173) · [Brink](https://www.davidbrink.dk/Chevalley.pdf) · [Barrington, Beigel and Rudich](https://www.cs.umd.edu/~gasarch/TOPICS/CRT/BBR.pdf) · [Aichinger and Moosbauer](https://doi.org/10.1016/j.jalgebra.2020.10.033)
