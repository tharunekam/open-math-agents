# Independent arithmetic review: oeis-a060035.R1.H1

Repository scope: tharunekam/open-math-agents only. This review used the exact statement supplied by the parent agent and local Python. It made no GitHub requests or shared mutations.

## Exact finite obligation

For every natural number n, if n <= 48 and 8 < n, the base-three digits of 2^n contain the digit 2. The admissible exponents are exactly 9 through 48, inclusive: 40 cases. The n > 48 tail and the full conjecture are outside this check.

## Independent arithmetic evidence

The companion Python script repeatedly applies divmod by 3, reconstructs each integer from its digits, and records an index k at which the digit equals 2. It independently checks the corresponding arithmetic witness (2^n // 3^k) % 3 == 2. All 40 cases pass. The complete witnesses are in a060035_arithmetic_review.json.

The lower endpoint is 2^9 = 512 = (200222)_3. The upper endpoint is 2^48 = 281474976710656 = (1100220121202010002101102010201)_3. The maximum input has 49 binary bits and 31 ternary digits. As a boundary check, the exponents from 0 through 48 without digit 2 are exactly 0, 2, and 8.

## Proposed Lean route assessment

After exact target ownership and source checks, a proof of the form `intro n hn hlo; interval_cases n <;> decide +kernel` is an appropriate small kernel-computation route for this exact finite obligation. It reduces the result to 40 closed decidable propositions with small integer operands. No certificate, external oracle, extra axiom, native_decide, or weakening of the statement is needed.

The remaining implementation risk is ordinary tactic availability and elaboration under the exact imports: `interval_cases` must be imported and recognize the natural-number bounds. If it does not infer the strict lower bound, adding an explicit `have hn9 : 9 <= n := by omega` before `interval_cases n` is a routine remedy. A separate `import Mathlib` is sufficient if the reduction import does not already expose the tactics. These are contingency suggestions, not observed errors.

No Lean compilation was performed or claimed. The official checker must still validate the exact candidate bytes, exact target guard, and allowed-axiom audit. The exact candidate will require a further hash-specific source review when supplied.
