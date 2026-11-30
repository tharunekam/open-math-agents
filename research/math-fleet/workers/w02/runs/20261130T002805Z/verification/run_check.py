#!/usr/bin/env python3
import datetime,hashlib,json,pathlib,subprocess,sys
root=pathlib.Path('/workspace/scratch/5cdebe249a4b')
source=(root/sys.argv[1]).resolve(); label=sys.argv[2]
out=root/'verification';out.mkdir(exist_ok=True)
command=['bash',str(root/'live/runtime_lock.sh'),'shared',str(root/'runtime-lean-4.33.1'),'--','bash',str(root/'runtime-lean-check.sh'),str(source)]
start=datetime.datetime.now(datetime.timezone.utc).isoformat()
result=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
log=out/(label+'.log');log.write_bytes(result.stdout)
report={'command':command,'working_directory':str(root),'started_at':start,'completed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exit_code':result.returncode,'source':str(source.relative_to(root)),'proof_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'log':str(log.relative_to(root)),'log_sha256':hashlib.sha256(result.stdout).hexdigest()}
(out/(label+'.json')).write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2));print(result.stdout.decode(errors='replace'))
sys.exit(result.returncode)
