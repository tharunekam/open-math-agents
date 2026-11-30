"""Independent frozen-byte, assembly and conditional-target checks; no Lean run."""
from pathlib import Path
import hashlib, importlib.util, json, re
ROOT=Path(__file__).resolve().parents[1]
OUT=Path(__file__).resolve().parent

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def item(path):
    raw=(ROOT/path).read_bytes()
    return {"path":path,"bytes":len(raw),"sha256":sha(raw),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

paths={
 "source":("resume2-global-count-transfer/GlobalSolubleCountTransfer.lean","4762ecfdd6199b03dbdd1d1c8a4e2adf58259b509f77ae574acc3d69958af351"),
 "extension":("resume2-global-count-transfer/GlobalSolubleCountTransfer.inc","d0bf669eaeccfe7eb8460cda9868215540e7f8fff5732ba59894d942b8d0b611"),
 "arithmetic":("resume2-global-count-transfer/ElementaryContainerOverhead.lean","220972c5d8d61e55624fbe4a3df87559c294fd591bed14ecc3de389edd4f5ab9"),
 "containers":("resume2-labelled-orbit-containers/LabelledOrbitContainers.lean","7eacdf8cb79441ead7d62f02d950bd86ab5f39074ee97ed4bb045d0a45caaafd"),
 "exponent":("resume2-counting/BoundedOrbitExponent.lean","13042841c7038cbb93e0c9095e00b519bd7ac0e0360092fda5a036ba40d0dbb9"),
 "target":("resume2-global-count-transfer/inputs/target-reduction.lean","a1dd496150dc4c80083fef30c8eacaaf2383a80ffc4997f309982b26d237e6c5"),
 "adapter":("resume2-helper-request/adapter/verify.py","e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf"),
 "container_review":("resume2-labelled-orbit-containers-review/REVIEW.json","40c3446089ffc570317c801240e3372f57d57352c2a183699a783268307a7c59"),
 "exponent_review":("resume2-exponent-review/REVIEW.json","ed3bdffef24784ff802b8a9eb2509b909514799cf000ef9b23a90877f850cd85")
}
data={}
records={}
for key,(path,expected) in paths.items():
    records[key]=item(path)
    assert records[key]["sha256"]==expected,key
    data[key]=(ROOT/path).read_text()
bodies=[]
for key in ("containers","exponent","arithmetic"):
    assert data[key].startswith("import Mathlib\n")
    bodies.append(data[key][len("import Mathlib\n"):].strip())
bodies.append(data["extension"].strip())
assert data["source"]=="import Mathlib\n\n"+"\n\n".join(bodies)+"\n"
assert all(data["source"].count(body)==1 for body in bodies)
assert len(re.findall(r"^import ",data["source"],re.M))==1

# Extract the displayed conclusion independently of the author's source checker.
expected_target=data["target"].split("def H2 : Prop :=",1)[1].split("/--",1)[0].strip()
conditional=data["extension"].split("theorem conditional_target_H2",1)[1]
actual_target=conditional.split(":\n",1)[1].split(":= by",1)[0].strip()
squash=lambda s:re.sub(r"\s+","",s)
assert squash(expected_target)==squash(actual_target)
conditional_header=conditional.split(":\n",1)[0]
assert "(hper : PerContainerTransfer C)" in conditional_header
assert "theorem conditional_target_H2" in data["source"]
assert "theorem OMA.solution" not in data["source"]

global_names=re.findall(r"^theorem ([A-Za-z0-9_]+)",data["extension"],re.M)
arithmetic_names=re.findall(r"^theorem ([A-Za-z0-9_]+)",data["arithmetic"],re.M)
instances=re.findall(r"^instance ([A-Za-z0-9_]+)",data["extension"],re.M)
assert len(global_names)==11
assert len(arithmetic_names)==5
assert len(instances)==2

spec=importlib.util.spec_from_file_location("existing_global_count_adapter",ROOT/paths["adapter"][0])
adapter=importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
adapter.check_source_policy(data["source"].encode(),"source")
adapter.check_source_policy(data["arithmetic"].encode(),"source")

# Exact elementary boundary constants; these do not stand in for real proofs.
assert 0**0==1
assert 65+2*4==73
out={
 "status":"independent_exact_bytes_assembly_and_conditional_statement_only",
 "inputs":records,
 "assembly":{"normalized_only":"remove initial shared imports; strip outer body whitespace; join with two newlines",
             "body_occurrences":[1,1,1,1],"single_import":True,"matches_exactly":True},
 "new_global_declarations":["GlobalSolubleCountTransfer."+n for n in global_names],
 "new_arithmetic_declarations":["ElementaryContainerOverhead."+n for n in arithmetic_names],
 "new_finite_instances":["GlobalSolubleCountTransfer."+n for n in instances],
 "conditional_H2_conclusion_matches_exact_pinned_target_modulo_whitespace":True,
 "explicit_remaining_premise":"GlobalSolubleCountTransfer.PerContainerTransfer C",
 "source_policy":"pass",
 "standalone_arithmetic_source_policy":"pass",
 "arithmetic_boundary":{"zero_to_zero":1,"overhead_constant":73},
 "source_modified":False,"compiler_executed":False,"kernel_checked":False,
 "actual_axiom_reports_observed":False,"unconditional_H2_claimed":False,
 "remote_mutations":False
}
(OUT/"BYTE_AND_INTERFACE_CHECKS.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({"status":out["status"],"checks_sha256":sha((OUT/"BYTE_AND_INTERFACE_CHECKS.json").read_bytes()),
                  "new_global_theorems":len(global_names),"new_arithmetic_theorems":len(arithmetic_names),
                  "new_instances":len(instances),"conditional_target_match":True},indent=2))
