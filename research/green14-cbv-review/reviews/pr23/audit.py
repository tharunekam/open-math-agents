#!/usr/bin/env python3
"""Recheck this small saved official artifact and source-identity packet. No network or Lean."""
from pathlib import Path
import hashlib, json, re, zipfile
ROOT=Path(__file__).resolve().parent
def sha(data): return hashlib.sha256(data).hexdigest()
def save(name,data): (ROOT/name).write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
m=json.loads((ROOT/"api_evidence.json").read_text())
manifest=json.loads((ROOT/"source_manifest.json").read_text())
pr=m["pr"]
assert pr in (23,25)
expected_target={23:"OMA.R_oeis_a108069_R1.H1",25:"OMA.R_Erdos324_erdos_324_R1.H1"}[pr]
assert m["target"]==expected_target and m["changed_files"]==[m["proof_path"]]
sources={}
for name,item in manifest.items():
    data=(ROOT/name).read_bytes()
    blob=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
    assert blob==item["git_blob_sha1"] and sha(data)==item["sha256"] and len(data)==item["bytes"]
    sources[name]={k:item[k] for k in ("bytes","sha256","git_blob_sha1","path","url")}
proof=(ROOT/"proof.lean").read_text()
assert f"theorem OMA.solution : {expected_target} := by" in proof
assert sources["proof.lean"]["sha256"]==m["proof_identity"]["owner_recorded_sha256"]
assert (m["proof_identity"]["head_blob"]==m["proof_identity"]["checked_blob"]
        ==m["proof_identity"]["merged_blob"]==sources["proof.lean"]["git_blob_sha1"])
assert m["proof_identity"]["head_checked_merged_content_identical"] is True
assert m["gate_blobs"]=={
    "checker":"0863c4994bab16c572c45e96c10ce850144e9a47",
    "linter":"914bb07844255fbc60d56444be5cb9542ddf0823",
    "workflow":"4fae001ee37ca1939c5f26e07aab927b2a77c91f"}
run,art=m["official_run"],m["artifact"]
assert run["event"]=="pull_request" and run["path"]==".github/workflows/check-proof.yml"
assert run["head_sha"]==m["clean_head"] and run["status"]=="completed" and run["conclusion"]=="success"
assert art["workflow_run"]["id"]==run["id"] and art["workflow_run"]["head_sha"]==m["clean_head"]
assert art["name"]=="verdict"
raw=(ROOT/"official/verdict.zip").read_bytes()
assert len(raw)==art["size_in_bytes"] and art["digest"]=="sha256:"+sha(raw)
with zipfile.ZipFile(ROOT/"official/verdict.zip") as z:
    assert len(z.namelist())==2 and set(z.namelist())=={"verdict.json","pr.txt"}
    vbytes,pbytes=z.read("verdict.json"),z.read("pr.txt")
assert pbytes==f"{pr}\n".encode()
assert vbytes==(ROOT/"official/verdict.json").read_bytes()
assert pbytes==(ROOT/"official/pr.txt").read_bytes()
v=json.loads(vbytes)
assert v["target"]==expected_target and v["theorem"]=="OMA.solution"
assert v["file"]==m["proof_path"] and v["ok"] is True
assert v["verdict"]=="accepted" and v["errors"]==[]
matches=re.findall(r"'OMA.solution' depends on axioms:\s*\[([^\]]*)\]",v["log"])
assert len(matches)==1
axioms=[x.strip() for x in matches[0].split(",")]
assert len(axioms)==3 and set(axioms)=={"propext","Classical.choice","Quot.sound"}
assert "sorryAx" not in v["log"] and "error:" not in v["log"]
checked,merged=m["checked_merge"],m["merged_commit"]
assert checked["tree"]==merged["tree"]
assert checked["parents"]==[merged["parents"][0],m["clean_head"]]
assert len(merged["parents"])==1
assert m["pr_snapshot"]["merged"] is True and m["pr_snapshot"]["base"]=="main"
assert m["pr_snapshot"]["head"]==m["clean_head"]
assert m["pr_snapshot"]["merge_commit"]==merged["sha"]
assert m["job"]["checkout_merge"]==checked["sha"]
log=(ROOT/"official/job_checkout_excerpt.log").read_text()
assert f"+{checked['sha']}:refs/remotes/pull/{pr}/merge" in log
assert f"Merge {m['clean_head']} into {merged['parents'][0]}" in log
assert f"SHA256 digest of uploaded artifact zip is {sha(raw)}" in log
assert f"Artifact ID {art['id']}" in log
receipt={
 "schema":"independent-merged-proof-finalization-v1",
 "reviewer":m["reviewer"],"observed_utc":m["observed_utc"],
 "repository":m["repository"],"pr":pr,"result":"pass",
 "target":expected_target,"clean_head":m["clean_head"],
 "sources":sources,"source_scope":m["source_scope"],
 "official_run":run,"actual_job":m["job"],
 "actual_artifact":{
   "id":art["id"],"zip_bytes":len(raw),"zip_sha256":sha(raw),
   "matches_api_digest_and_actual_job_upload_digest":True,
   "verdict_json_bytes":len(vbytes),"verdict_json_sha256":sha(vbytes),
   "pr_txt":pbytes.decode(),"verdict":v["verdict"],"target":v["target"],
   "errors":v["errors"],"actual_transitive_axioms":axioms},
 "checked_merge":checked,"merged_commit":merged,
 "entire_checked_and_merged_tree_identical":True,
 "head_checked_merged_proof_bytes_identical":True,
 "unchanged_gate_blobs":m["gate_blobs"],
 "pr_snapshot":m["pr_snapshot"],"review_limits":m["review_limits"],
 "api_evidence_sha256":sha((ROOT/"api_evidence.json").read_bytes()),
 "job_excerpt_sha256":sha((ROOT/"official/job_checkout_excerpt.log").read_bytes()),
 "audit_script_sha256":sha(Path(__file__).read_bytes()),
 "new_lean_run_by_reviewer":False,"numerical_enumeration_rerun_by_reviewer":False,
 "remote_mutations_by_reviewer":False,"leases_claimed_by_reviewer":False}
save("INDEPENDENT_FINALIZATION.json",receipt)
print(json.dumps({"pr":pr,"result":"pass","verdict":v["verdict"],"actual_axioms":axioms,
"receipt_sha256":sha((ROOT/"INDEPENDENT_FINALIZATION.json").read_bytes()),
"packet_bytes":sum(p.stat().st_size for p in ROOT.rglob("*") if p.is_file())}))
