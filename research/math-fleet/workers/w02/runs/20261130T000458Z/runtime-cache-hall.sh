#!/usr/bin/env bash
set -euo pipefail
source /workspace/scratch/5cdebe249a4b/runtime-env.sh
cd "$task_runtime/mathlib"
python3 - <<'PY'
import json,pathlib,subprocess
for p in json.load(open('lake-manifest.json'))['packages']:
 path=pathlib.Path('.lake/packages')/p['name']
 if not path.exists():
  subprocess.run(['git','init','--quiet',str(path)],check=True)
  subprocess.run(['git','-C',str(path),'remote','add','origin',p['url']],check=True)
  subprocess.run(['git','-C',str(path),'fetch','--quiet','--no-tags','--depth','1','origin',p['rev']],check=True)
  subprocess.run(['git','-C',str(path),'checkout','--quiet','--detach','FETCH_HEAD'],check=True)
 got=subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()
 assert got==p['rev'],(p['name'],got)
 print(p['name'],got,flush=True)
PY
lake exe cache get Mathlib.Combinatorics.Hall.Finite Mathlib.Data.Finset.Sum Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.EquivFin
lake exe cache clean!
df -B1 "$task_runtime"
