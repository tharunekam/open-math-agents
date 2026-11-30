#!/usr/bin/env bash
set -euo pipefail
source /workspace/scratch/5cdebe249a4b/runtime-env.sh
python3 - <<'PY'
from pathlib import Path
import hashlib,json
root=Path('/workspace/scratch/5cdebe249a4b/runtime-lean-4.33.1')
lean=root/'lean-4.33.1-linux';before=hashlib.sha256((lean/'bin/lean').read_bytes()).hexdigest()
removed=[]
for p in lean.rglob('*'):
 if p.is_file() and p.suffix in {'.a','.ilean'}:
  removed.append({'path':str(p.relative_to(root)),'size':p.stat().st_size});p.unlink()
after=hashlib.sha256((lean/'bin/lean').read_bytes()).hexdigest();assert before==after
report={'reason':'Only optional native static-link libraries and editor information removed for workspace capacity; compiler binary, shared libraries, all olean/olean.server/olean.private/ir/ir.sig files retained. Native linking unavailable until restoring official archive. Existing cache executable already built.','compiler_sha256':after,'removed_bytes':sum(x['size'] for x in removed),'files':removed}
(root/'logs/optional-files-removed.json').write_text(json.dumps(report,indent=2)+'\n')
print('Removed optional bytes',report['removed_bytes'])
PY
cd "$task_runtime/mathlib"
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring.Basic
lake exe cache clean!
df -B1 "$task_runtime"
