# Factorization-chain repair after actual CI

## Status

This packet contains a minimal source repair prompted by the actual Lean failure
in helper run `46372248995`, attempt `1`. The original helper was **rejected**:
the compiler returned exit code `1`. This repaired source has **not** been
compiled, kernel checked, or given an actual transitive-axiom result. It is ready
for independent review and the coordinator's bounded CI rerun.

The source is a standalone helper for `tharunekam/open-math-agents`. It does not
declare a catalogue solution or claim the unconditional finite-group target.
No local Lean installation, runtime probe, external repository read, or remote
write was performed to prepare this repair.

## Observed failure and exact repair

The retained actual log is `inputs/compile.log`; its invocation is recorded in
`inputs/invocation.json`. There is one reported error, at line 229 of the
original assembled source:

```text
Application type mismatch: The argument
  heq
has type
  toPositive l = toPositive m
but is expected to have type
  l = m
in the application
  congrArg Subtype.val heq
```

The final theorem maps a factorization list to the same list considered as a
positive list with bounded sum. In the injectivity proof, `heq` is an equality
in the **codomain** subtype. After `apply Subtype.ext`, the expected result is
an equality between the two source lists. With the projection's domain omitted,
elaboration inferred the source subtype and then expected `heq : l = m`.

The only changed proof expression supplies the codomain subtype explicitly:

```lean
    exact congrArg
      (fun z : {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} => z.1) heq
```

Applying this projection to the actual equality yields equality of the lists
underlying `toPositive l` and `toPositive m`. By unfolding the local map, these
are definitionally `l.1` and `m.1`, exactly the required conclusion. This changes
elaboration information only: it does not change the mathematical argument,
the finite-family injection, the boundary cases, or the public interface.

`CHANGES.patch` records the entire one-site difference. The nonblocking
`unnecessarySimpa` warning at original assembled line 132 is left unchanged.

## Preserved interfaces and original evidence

The original source is retained byte for byte in
`inputs/FactorizationChainCount.original.lean`, with SHA256
`a4277d148c8384f2e61b97e1c3dafc0ff329ca730666f3ecbe756e9322f5830f`.
It is identical to the actual CI artifact's `source.lean` and the unchanged
project source in `resume2-counting`.

The repaired source is `FactorizationChainCount.lean`, SHA256
`919c815cffb460cf738aeeb50ff7b5aaf63960d52cc5d9503cbc1c984d1bc300`,
9,187 bytes. All 13 public theorem statements, the private helper statement,
the two definitions, and all other proof bytes are unchanged.

`FactorizationChainCount.guard.lean` is an unchanged copy of the independently
prepared original guard, SHA256
`f53e7fe7c319a1711e3616d7e7182dc4552d8aa8932ba6d402cdd1f0a3bc0c0f`.
There was no guard-specific elaboration error in the actual log. The repair
does not weaken, replace, or regenerate any expected theorem type.

`inputs/ORIGINAL_HELPER_REQUEST.json` preserves the exact original helper
entry, including committed source and guard identities and all 13 declaration
pairs. It is historical evidence, **not** a request to compile the repair and
not a claim that the new source has already been committed. The coordinator
must bind the repaired source's actual commit and blob when preparing a new
request.

`inputs/SELECTED_CI_EVIDENCE.json` preserves the original rejection, run identity,
toolchain/dependency pins, and CI adapter/workflow identities. The actual run
used Lean `4.33.1` at commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`.

The log prints permitted axioms for the first twelve theorem/guard pairs and
`sorryAx` for the final pair after the elaboration failure. Those partial prints
do not make the rejected helper kernel checked, and they are not an axiom
verdict for the new source.

## Reproducible local checks

Run:

```sh
python3 verify_repair.py
```

The script derives all paths from its own location and performs no network or
Lean invocation. It checks:

- Hash identities for the original source, repaired source, and unchanged guard.
- Exact equality to the original source after the single specified replacement.
- Byte-identical public and private theorem statement headers.
- All 13 source/guard headers match after removing the guard's root namespace
  qualification and normalizing whitespace.
- The original declaration-pair list is unchanged.
- The source and guard pass the pure lexical policy functions in an unchanged,
  reviewed adapter snapshot, including source/guard byte limits.
- The audit commands match the original artifact, and assembly follows the
  observed source-plus-guard-plus-audit convention.
- The original retained diagnostic is a non-timeout compiler failure with one
  reported error.
- When the surrounding project tree is available, the original source, original
  guard, original artifact source/guard, and the frozen 56-pair and 58-pair
  requests remain at their original hashes.

The policy snapshot is retained as `inputs/adapter.policy.snapshot.py`, SHA256
`e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`.
It is the unchanged reviewed w10 adapter snapshot; it is **not** asserted to be
the actual w09 CI adapter's byte identity. Only its pure policy and assembly
functions are called. No adapter execution phase, dependency setup, source
fetch, compiler invocation, or remote request is run.

The successful local results are recorded in `SOURCE_CHECK.json`. The generated
`assembled.lean` uses the repaired source, unchanged guard, and unchanged audit
commands; it has SHA256
`6ca97bd003586c4df816cf7f62f0c772283a74cc813223a76c9ead83592ea112`.
It is a preparation artifact, not compiled evidence.

## Remaining gate

Independent source review should confirm that the typed projection addresses
the observed mismatch without changing any statement. The coordinator must
then rerun the unchanged native helper verification gate on the new exact
source and the original exact guard, checking successful elaboration and all
13 transitive-axiom pairs. Until that result is observed, the repaired helper
remains an uncompiled candidate.

## Independent repair review

The coordinator independently reviewed the exact one-site repair and all 13
unchanged theorem headers, with no correction requested. The review is
`resume2-ci-repair-review/REVIEW.json`, SHA256
`88a432455a375d59404bb14f6d466aa819ad8f2bd6ab6a2e4ef97b30ee7fa8ae`,
verdict `pass_minimal_repair_source_review_only`. This review does not replace
the still-required actual Lean rerun.
