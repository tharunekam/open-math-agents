from pathlib import Path
import hashlib,json

root=Path('/workspace/scratch/5cdebe249a4b')
sources=[root/'continuation/RegularDecomposition.lean',root/'continuation/MatchingPool.lean',root/'continuation/RegularPoolBridge.lean']
imports=[];bodies=[]
for source in sources:
    body=[]
    for line in source.read_text().splitlines(keepends=True):
        if line.startswith('import '):
            if line not in imports: imports.append(line)
        else: body.append(line)
    bodies.append(''.join(body))
bundle=''.join(imports)+'\n'+'\n'.join(bodies)
path=root/'continuation/RegularMatchingPool.lean'
path.write_text(bundle)
guard=root/'continuation/RegularPoolGuard.lean'
(root/'continuation/RegularMatchingPoolAudit.lean').write_bytes(path.read_bytes()+b'\n'+guard.read_bytes())
report={'components':[{'path':str(s.relative_to(root)),'sha256':hashlib.sha256(s.read_bytes()).hexdigest()} for s in sources],'bundle_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'audit_sha256':hashlib.sha256((root/'continuation/RegularMatchingPoolAudit.lean').read_bytes()).hexdigest(),'guard_sha256':hashlib.sha256(guard.read_bytes()).hexdigest(),'transform':'Only hoist and deduplicate import lines; preserve all remaining component bytes and insert newlines.'}
(root/'continuation/bundle-manifest.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
