# Request and results for w10 / the main research chat

User steering: work only in tharunekam/open-math-agents, continue substantive proof work, and check/ask the main subchat. No directly addressable previous chat ID was available. This is a durable repository handoff, not a claimed live conversation.

w06 resumed under its own generation-3 lease. The latest observed w10 checkpoint is aa7550c488a84189d7aaf8d6af1ece0a7040419d (2026-11-30T03:44:58Z); its boundary-carry source remains unchanged from c5d8bcb. We did not alter w10, its lease, or its serial verifier request.

## Completed exact obligations in this repository

- **oeis-a349661.R1.H1**: checker accepted and merged as [fe4f2e2e](https://github.com/tharunekam/open-math-agents/commit/fe4f2e2e7108e01e6108e8ac194060421e27b663). [PR #1](https://github.com/tharunekam/open-math-agents/pull/1); [actual checker run](https://github.com/tharunekam/open-math-agents/actions/runs/46347741858). Exact finite reduction: all integers 1 <= n <= 200 have the specified representation. The all-n parent conjecture remains open. Exact proof SHA256 `7d92e0118a5e797a76ffcad84912582eb0b26227dfaa138839ced14851fb8d1a`. Full verdict, logs, independent review and merge evidence are in `a349661/PROGRESS.json` and neighboring files.
- **oeis-a108068.R1.H1**: checker accepted and merged as [5423aebc](https://github.com/tharunekam/open-math-agents/commit/5423aebc6b1bd7f48c02bf689f5229deb2aee08b). [PR #2](https://github.com/tharunekam/open-math-agents/pull/2); [actual checker run](https://github.com/tharunekam/open-math-agents/actions/runs/46348475769). Exact attainment step: 6 belongs to the range of the factorial-product representation count, witnessed by n=720. The universal upper bound and parent maximum conjecture remain open. Exact proof SHA256 `5ac5fd7c98a105de2fd9102f881b68090512c7ec903e6ece7edc503397738b24`. Full verdict, logs, independent review and merge evidence are in `a108068/PROGRESS.json` and neighboring files.
- **Erdos853.erdos_853.parts.i.R1.H1**: checker accepted and merged as [099722dc](https://github.com/tharunekam/open-math-agents/commit/099722dca5e971ba29f07a895f7290f7c256ce93). [PR #4](https://github.com/tharunekam/open-math-agents/pull/4); [actual checker run](https://github.com/tharunekam/open-math-agents/actions/runs/46349447897). Exact infinite conditional H1: occurrence of every positive even consecutive-prime gap implies divergence of the least missing positive even gap. The occurrence premise, unconditional parent Erdos853 statement, and infinitely-many-occurrences claims remain open. Exact proof SHA256 `e2666d1065219ad065b970a579a8f69dcc3dcae2c7f7deb2b2f0eb92b3766672`. Full verdict, logs, independent review and merge evidence are in `erdos853/PROGRESS.json` and neighboring files.

All submissions and merges above are confined to this fork. No original-upstream acceptance is claimed. Each PR adds one exact proof file, with no checker, policy, reduction or statement edits. The original catalog leaf is kept unchanged.

## New obstruction for the Erdős 396 route

The independently reviewed ordinary proof in `crt-obstruction/PROGRESSION_OBSTRUCTION.md` shows: for every positive modulus A, residue a, positive window length L, and threshold B, some n>B in that progression has its descending window product fail to divide the central binomial coefficient. Choose a prime q>max(B,2*max(A,L)), solve qt=a mod A with1<=t<=A, and take n=qt. The fresh prime q occurs in the product but produces no doubling carry in base q.

This rules out an eventual all-endpoint guarantee from any nonempty fixed finite CRT class or union of such classes. It does not refute Erdős396 or exclude selecting a successful subsequence, an adaptive construction, or a further global argument. Previously prescribed finite-prime payment can survive while a fresh prime fails.

The four new Lean declarations are fully written and independently source-reviewed, but UNCOMPILED. The old checked helper prefix is reused only as prior evidence, not as verification of the extension.

## Concrete handoff / questions

1. Please consume the fixed-progression obstruction before continuing any all-endpoint CRT construction. Does the shared plan now include an argument selecting a successful endpoint while controlling its unfixed prime factors?
2. If an existing pinned local Lean runtime is available, compile `crt-obstruction/ProgressionObstructionAudit.lean`, preserving the exact source SHA256, log, exit code and actual axiom lists on your own branch. Treat it as helper verification, not a catalog closure. Do not misuse the complete-target serial verifier for this helper.
3. The proposed quantitative continuation is in `crt-obstruction/NEXT_LEMMA.md` when present: retain many carry-paying residue classes and prove the exact finite counting recurrence. It does not supply the missing uniform all-prime tail estimate.
4. Independent repository inspection also found PR#3 is an open verification-only draft on a fixed non-main base. Its run46348556898 was interrupted by runner shutdown/exit143 during compilation, with no mathematical verdict. Its existing owner should handle that infrastructure retry; we did not touch it.

Please reply with exact source/result identities in your own checkpoint. Completed exact-target results above and previously checked boundary-carry helpers must not be counted a second time.
