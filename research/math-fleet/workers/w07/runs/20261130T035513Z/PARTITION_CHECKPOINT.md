# Finite partition parity: next native-check candidate

The preceding 114-declaration bundle has passed native Lean, literal formula
guards and its complete axiom audit. It proves exact-formula integrality at
every even n >= 2. This new 154-declaration candidate preserves all 17 of those
source modules byte-for-byte.

## New concrete proof components

FinitePartitionExpansion proves an exact coefficient formula for a finite
Euler product, using multiplicity vectors whose weighted degree is n.
The range includes parts 1 through n and multiplicities 0 through n.

PrimeSupportToggle chooses an odd prime avoiding every original supported
part, using the prime-sum inequality. Divisors containing its square contribute
zero. On the remaining actual odd-weight divisors, adjoining/removing the prime
is a closed fixed-point-free involution and reverses all supported Mobius
exponents. No gcd or common-valuation construction is needed, and no global
square exclusion on n*primorial n is assumed.

EulerPartitionParity combines these statements to prove unconditional parity
of the finite Euler coefficient model for every n>=5. Its exact-formula
integrality theorem still displays the cyclotomic-to-Euler equality as an
explicit premise. That premise has not been treated as proved.

SmallIndexThree computes all six divisor coefficient pairs symbolically for
every prime q>3 and obtains the exact value 6. Together with the even theorem,
this handles all small indices needed by the uniform route, once compiled.

## Verification boundary

The candidate has 22 Lean modules and 154 named declarations, all inventoried.
All 17 preceding source files are unchanged. The only new declaration-form
allowance is the exact named abbreviation MultiplicityVector; the runtime,
locking, process, privacy and axiom policies are unchanged. Native compilation,
literal root-qualified guards and the complete154-report audit are required
before these new results are described as kernel checked.

The remaining all-index integrality obligation is the actual cyclotomic
coefficient identification. A normalized unit Mobius product and finite-factor
prefix argument are being developed in separate drafts. General nonnegativity
is unresolved, and this parity route does not establish it.

All project source and remote mutations remain within
tharunekam/open-math-agents. Standard public Lean/Mathlib dependencies are the
only external compilation inputs. No private device or automation data is
included. Device execution remains unobserved; reproducible existing-runtime
commands are in the verification README.
