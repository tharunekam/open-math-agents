# Publication isolation audit

The audited repository is `tharunekam/open-math-agents`. The comparison runs from `5819fbacc7926a631dbf771c80e0a55a69333c45` to `51ed53d68cf754df7d223ff4b6edfbe3392f5021`. This audit performed only read operations against that repository. No external citation was opened. The excluded scratch directories were never inspected.

## Publication and staging

The repository comparison reported one commit ahead and zero behind, with the specified base as merge base. Its changed paths matched both the head commit's changed-file list and a separately specified list covering worker w02's state and 13 checkpoint files. The state was modified and 13 files were added. The changed-file lists contained no renamed or deleted paths. Every published file was fetched at the immutable head and compared byte for byte with its local counterpart. For each file the locally calculated Git blob SHA-1 also matched the value from GitHub. The sole additional file in the staging directory was the previous state, which matched the base commit's state bytes and blob hash. No local staged file was binary or a symlink. The individual path and hash records are in `remote_verification.json`.

The sole newly added Lean source and the BHP mathematical transfer note were also fetched by their recorded original paths at commit `e17b5373d5b294fea8ef72bf52888989104b31d7` within the same repository. Both matched the copies in the audited commit byte for byte, including the Lean file published under a different basename.

## Findings

- Four new JSON records contained three distinct internal reviewer or reporter role paths. One exposed an excluded task's basename. The affected fields were the reviewer in each JSON review, the eligibility scope note and its four graph-confirmation role fields, and one pending-proof reporter field in the continuity record. These values identify agent tasks. The inspected records do not contain evidence that the excluded tasks' code was published.
- Six serialized values under the historical runtime object in the state included an absolute scratch-workspace path. The six lines predate this commit. All UUID-shaped values found in the changed files were labeled run IDs. The state already contained those run UUIDs in the base version.
- Pattern scans of the changed file contents identified no recognizable private keys, common provider credentials, bearer tokens, credential assignments, embedded URL credentials, signed URLs, email addresses, or private-host markers. Source URLs included historical mathematical references outside the authorized repository. They were treated only as text. Their accessibility and ownership were not tested.
- This review identified no unrelated proprietary source code or credential in the 14 changed files. Content-pattern coverage cannot establish ownership of every passage, detect every possible credential format, or support a conclusion about other commits or repositories. The audit did not compare any material against excluded directories. Ordinary GitHub commit metadata is outside the changed-file payload scan.

## Proposed metadata cleanup

The `clean/` directory contains six replacement files against the audited head. Four provenance records replace the internal labels with three stable public role descriptions. The same reviewer keeps the same role in both the cutoff review and graph confirmations. The historical runtime record replaces its workspace-specific prefix with a named runtime-directory variable. The old checkpoint manifest updates byte lengths, SHA-256 digests and Git blob hashes wherever affected. All 12 manifest entries were verified against the proposed final bytes. The three source snapshots, mathematical text, target identities and source evidence hashes retain their original bytes or values.

`guarded_edits.json` gives the old file and field hashes plus each replacement value. For a newer state, apply only runtime operations whose old-value hashes still match. The full state image under `clean/` is specific to the audited head and would overwrite a subsequent lease if used wholesale. The proposed cleanup affects future tree contents. The historical commit remains addressable by its existing hash.
