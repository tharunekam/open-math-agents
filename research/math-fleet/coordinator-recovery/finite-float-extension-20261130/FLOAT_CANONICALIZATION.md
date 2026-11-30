# Finite non-integral binary64 support: implementation and evidence

## Decision

The portable worker-only planner can preserve the existing fractional evidence
values 1800.307 and 1460.627 with Python-compatible canonical bytes. This candidate
supports finite, non-integral binary64 values throughout otherwise supported
JSON data. It deliberately does not support every Python float.

The frozen integer-only adapter, original Python coordinator, CONTROL, worker
prompts, workflows, and coordinator transport are unchanged. This directory is
an isolated source revision and local validation packet. No remote mutation was
performed and no deployment or live ownership is established by its tests.

## Supported numeric domain

| Input | Result |
| --- | --- |
| Integer token within ±9007199254740991 | Original exact integer behavior |
| Integer token outside that range | Reject |
| 1800.307, 1460.627, 1.5, negative non-integral values | Accept as binary64 floats |
| Non-integral exponent token, such as 1e-5 | Accept; canonical spelling 1e-05 |
| Nonzero subnormal, including 5e-324 | Accept |
| Float token whose binary64 result is integral, including 1.0 and 1e0 | Reject |
| Float tokens 0.0 or -0.0 | Reject |
| Float token which underflows to either zero | Reject |
| Overflow, NaN, or Infinity | Reject |
| Raw integer token -0 | Normalize to integer zero, as before |
| Primitive JavaScript -0 in an object | Inherited integer-zero normalization; input stays unchanged |

The last row is not support for a Python negative-zero float. Primitive
JavaScript numbers have no float-versus-integer type tag. As in the old adapter,
an integral primitive means a Python integer in this API's supported domain.
Raw CONTROL text is always parsed by the adapter, so an integral float token
cannot silently become an integer in a snapshot. A caller needing the same
protection for an action or proposal must pass the raw JSON string.

Rejecting integral float tokens avoids an invasive tagged-number representation.
Such wrappers would change exposed proposal values and could lose their tags
during ordinary tool/JSON transport. No values are converted to strings inside
the state, and no evidence is discarded.

## The exact formatter

The implementation does not call JavaScript's floating-point string conversion
or JSON.stringify to render numbers. JSON.stringify remains confined to checked
scalar strings, as before.

### 1. Recover the binary rational and its rounding interval

DataView reads the positive magnitude's exact binary64 exponent and significand.
Write the value as \(M2^E\). For normal numbers \(M=2^{52}+f\) and
\(E=e_{\rm bits}-1075\); for subnormals \(M=f\), \(E=-1074\).
The implementation uses a common denominator and the integer numerators
\[
v=4M,\qquad u=4M+2,\qquad
\ell=\begin{cases}
4M-1,&f=0,\ e_{\rm bits}>1,\\
4M-2,&\text{otherwise}.
\end{cases}
\]
All three are multiplied by \(2^{E-2}\). The lower and upper values are the
midpoints to the preceding and following binary64 values. The exceptional lower
gap is exactly the binade boundary. The smallest normal shares the subnormal
spacing and therefore correctly uses the ordinary lower gap.

Both interval endpoints are included exactly when \(M\) is even, implementing
round-to-nearest, ties-to-even. A negative value is handled by reflecting the
positive interval and restoring the sign after formatting.

In this supported domain \(E<0\), so the denominator construction is a positive
BigInt shift. Zero, infinities, and integer-valued floats cannot reach this code.

### 2. Find the shortest admissible decimal

The decimal exponent is bracketed using exact BigInt digit lengths, then
corrected with rational comparisons to powers of ten. No floating-point logarithm
chooses this exponent.

For each precision from one through seventeen, the algorithm intersects the
binary64 rounding interval with the decimal grid
\[
q\,10^{e-\text{precision}+1},\qquad q\in\mathbb Z.
\]
Exact floor/ceiling divisions retain the appropriate open or closed endpoints.
When the intersection is nonempty, the nearest grid point to the exact binary
value is selected; an exact decimal tie selects the even integer \(q\).
If nearest rounding falls outside the asymmetric interval, it is clamped to the
nearest admissible endpoint.

Searching precision in increasing order establishes shortest significand length.
A candidate crossing a power of ten cannot create an overlooked shorter case:
the intervening power of ten is closer and lies in the same interval, and would
already have been found at precision one. Trailing zeros are then removed while
adjusting the decimal scale.

Seventeen significant decimal digits suffice. The nearest point on that grid is
at relative distance at most \(5\cdot10^{-17}<2^{-54}\); every supported binary64
value has at least this relative room to either rounding boundary. Subnormals
have no smaller relative room. The code nevertheless fails closed if no
candidate is found.

### 3. Apply Python's notation

The chosen decimal is rendered in fixed notation for scientific exponents -4
through 15, and scientific notation otherwise. Scientific exponents have an
explicit sign and at least two digits. Thus the formatter distinguishes, for
example, 0.0001 from 1e-05. Mantissa digits, exponent choice, and exponent padding
are all part of the bytes hashed by the coordinator.

This implements the shortest-nearest, ties-to-even representation used by the
pinned Python oracle's JSON float rendering. The tests compare its actual
json.dumps output, not a second hand-written Python formatter.

## Deliberately small source delta

The patch changes only:

1. The strict raw-number grammar and dispatch: integer tokens still use BigInt
   and the old safe-integer bound; decimal/exponent tokens take the new restricted
   finite, non-integral branch.
2. The clone operation's number admissibility: finite non-integral primitives
   are retained. Unsafe integral primitives and nonfinite values still fail.
3. Numeric canonical rendering and its private exact formatter.

The code from daysBeforeYear through the end of the adapter is byte-identical
to the old source. This includes timestamps, schema/config validation, worker
and target lease relationships, fences, revision/generation increments, action
whitelisting, transition logic, exact snapshot checks, complete proposal
rebuilding, CAS preconditions, and the external protocol string. Unicode key
ordering, scalar string encoding, duplicate-key rejection, and both hash
implementations are also unchanged.

Fractional values do not become valid revisions, generations, or fences:
their existing Number.isSafeInteger checks still reject them. Integral float
tokens such as a revision written 0.0 are rejected before validation. Raw
integer overflow and counter-increment overflow retain their old rejection.

## Author validation

The oracle is the exact archived original coordinator at
../review/fixtures/reference_coordination.py, SHA256
d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0,
Git blob 065eb9ba371c29a2939d478e430c22b78ea36a1b.

The deterministic author suite passed:

* All 182 inherited cases. The only changed expectation is the old rejection
  of retained fractional metadata; that case now matches the full Python
  proposal exactly. All other guard/rejection expectations remain unchanged.
* 18,845 numeric cases: 18,819 accepted, 26 rejected. Accepted cases match Python
  canonical text, SHA256 digest, and Git blob SHA. Cases cover all binary
  exponent regions which contain non-integral values, adjacent significands,
  both signs, subnormal boundaries, decimal notation boundaries, exact
  halfway decimal input spellings and nearby spellings, and deterministic
  seeded binary64 coverage.
* 17 focused plan/verification cases, including metadata-carrying acquire,
  heartbeat, finish, verification, altered evidence/content/head, fractional
  counters/schema/config/fences, and an offline plan against the already captured
  actual fractional snapshot.
* Eight unsupported object/value cases and the inherited primitive-negative-zero
  normalization/nonmutation case.

The tests run the adapter in a fresh Node VM lacking crypto, TextEncoder, atob,
btoa, and structuredClone. The actual source uses only ordinary ECMAScript
builtins, including BigInt, ArrayBuffer, and DataView. A separate independent
native functions.exec check is distinct evidence and is not claimed by this
author packet.

Run from this directory:

    python test_float_adapter.py

The suite reads the original archived tests and oracle; it does not modify them.
It stores a compact result and bindings, not a new copy of CONTROL or private
registry identifiers. The actual-snapshot check is included only when the
already captured sibling snapshot is available. Synthetic cases and numeric
coverage remain reproducible without a live GitHub read.

## Limits and remaining deployment work

This is not unrestricted float support and is not a replacement for the full
Python coordinator. Python remains required for unsupported operations and
numeric values. A future need to preserve integral float tokens requires a
separate reviewed design, not deletion of the current rejection.

The algorithm is bounded and its decisions use exact integer arithmetic, but
finite differential tests do not exhaust every binary64 bit pattern. Independent
source review and a native-runtime check complement those tests. The tests
do not exercise a live GitHub CAS race or authorize deployment.

The source must be published under a new immutable pin after independent review.
Existing workers, prompts, CONTROL, and workflows were not changed here. A
proposal still requires the original external branch-head CAS and readback
before it establishes a lease.
