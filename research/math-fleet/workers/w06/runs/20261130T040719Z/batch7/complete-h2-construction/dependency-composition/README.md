# Exact final H2 assembly utility

This directory stages source bytes only. It does not invoke Lean, access the network, publish repository changes, or claim that the final H2 theorem has passed the kernel.

The current composition with the three independently reviewed round-6 repairs is **251,169 bytes**, leaving **10,975 bytes** below the deployed adapter's **262,144-byte source limit**. It has 126 explicit public declarations, including dependencies and definitions. The actual final request will select only the newly requested declarations; these catalog counts are not new kernel credit.

The current source includes the independently reviewed local-host, statistics, and choice-lift repairs, with their review bindings pinned in `COMPONENTS.json`. The root completion append remains unchanged at SHA256 `59030a638d914d3ab5c8eb7535ca92e40f4563a0331b1f2cd9f5c1c9216e6b46`, and the optional-pool append remains unchanged at `c09c59488684b5c73fed21013dfbec7d1baa8131f7088f968d8c76839d90b7ec`. The resulting source SHA256 is **`fb515f271b83471cade5cab448091e0270b39b8f069148e39b410fcab13a6f95`**. It still requires actual compilation. The pre-repair 249,789-byte composition is separately archived and must not be confused with this input.

## Files and operation

- `COMPONENTS.json` pins the exact input paths, SHA256s, permitted import removal, dependency order, and provided families.
- `assemble.py` reads the pinned files, checks each hash, verifies dependency order, joins the selected bytes, and records source and output ranges.
- `assembled/source.lean` is the full source with independently reviewed repairs, awaiting actual compilation.
- `assembled/ASSEMBLY_MANIFEST.json` records every component's original range, selected hash, output range, and total size.
- `assembled/PUBLIC_DECLARATIONS.json` catalogs explicit public declarations with output line numbers. Its lexical duplicate check supplements the actual compiler; it is not Lean elaboration and does not enumerate generated declarations.
- `provisional-run6-inputs/` preserves the first composition and its manifest independently of future rebuilt output.

Rebuild from the pinned manifest:

```bash
python fleet_w06_w10/continuation/final_h2_assembly/assemble.py
```

The script refuses changed input hashes, dependencies placed before their providers, duplicate explicit public declaration names, policy-forbidden source text, outputs outside this isolated directory, or a source above 256 KiB. It permits anonymous sections extending to the end of the file, as Lean does. Named namespace/section stacks must close.

To bind a reviewed literal guard and declaration map as well, supply all four options with workspace-relative paths and exact hashes:

```bash
python fleet_w06_w10/continuation/final_h2_assembly/assemble.py \
  --guard PATH --guard-sha256 SHA256 \
  --declarations PATH --declarations-sha256 SHA256
```

This also enforces the 64 KiB guard limit and calls only the adapter's pure `assembled_bytes` function. It saves the exact source, guard, declaration map, adapter assembly, and paired axiom-print suffix. It does not run or finalize the verifier.

## Exact deduplication

The full local-host bundle already contains the parameter and token proofs. The utility checks each complete reference body, after removing its single leading `import Mathlib` line, occurs exactly once in that bundle and records its exact final output range. It does not append those families again.

The remaining selected components are the checked matching source, statistics append, checked potential source, host-history source, concrete-schedule append, frozen-test append, history-load append, choice-lift append, checked scalar-budget source, test-budget append, checked credit-totals source, credit-prefix append, accounting append, optional-pool append, and root completion append.

The temporary standalone `TestDefinition.lean` and `AccountingDefinitions.lean` fragments used by the optional-pool author's smaller packet are omitted. Their declarations are supplied by the full test-budget and accounting appends. The statistics standalone source is likewise omitted in favor of its exact append, since its dependencies are already present.

The only selected-byte transformation is removal of explicitly pinned duplicate leading `import Mathlib` lines. Components are joined with exactly two newline bytes. No proof body is shortened, rewritten, synthesized, or guessed.
