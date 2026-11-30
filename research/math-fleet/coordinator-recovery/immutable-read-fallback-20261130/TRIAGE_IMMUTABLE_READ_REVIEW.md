# Independent immutable-read fallback review

**PASS for the documented paired recipe.** The helper is read-only with respect to GitHub and is suitable for the bounded exact-path fallback. Its return value alone is not a lease or a complete proof of branch ownership.

The source fixes the repository to `tharunekam/open-math-agents`. It validates the supplied root tree SHA and rejects absolute paths, empty components and parent traversal. Each nonrecursive tree request uses an immutable SHA; it selects only the exact next path component, checks directory type while descending, rejects incomplete/truncated results, and accepts only a final `blob` with mode `100644`. It does not follow symlinks, submodules, arbitrary URLs or alternate repository destinations. The blob request uses the same fixed repository and the returned entry SHA. The decoded content is returned without transformation.

The local cache is keyed by immutable tree SHA and populated after a successful complete tree response. Its correctness assumes that callers leave this helper-owned cache intact and that the authenticated connector supplies valid Git metadata. This is the same connector trust boundary as the direct read route; it is not a permissions workaround or a cryptographic reimplementation of Git-tree verification.

The helper intentionally does not capture a branch ref, bind the root tree to a commit, verify the raw returned blob bytes, or execute a coordination action. The new guide supplies those required caller steps: fresh selected-repository control ref, matching immutable commit/root tree, exact raw Git blob verification with the trusted coordinator, then unchanged plan/verification/CAS/readback. The adapter-loading case explicitly requires the approved blob before evaluating fetched code.

The fallback is limited to one chain per failed exact-ref path read. It does not imply that create-tree, commit or ref APIs work. No successful read, local proposal, or unsuccessful write attempt establishes ownership; uncertain write outcomes still require readback. No lease fence, numeric-domain rule, timestamp check, target restriction or authorization policy is relaxed.

This is static source and operational-recipe review. No helper execution, new functional test, compiler run or remote mutation was performed by this reviewer. Root's separately observed live fallback receipt is distinct evidence and is not claimed as an independent replay here. No automation identifier, private task record, registry body, credential or original CONTROL copy is included in this packet.
