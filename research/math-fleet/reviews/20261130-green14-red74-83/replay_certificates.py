"""Replay the 168 PR 38 finite obligations, including the enclosing certificate tree."""
from collections import Counter
from hashlib import sha1, sha256
from pathlib import Path
import argparse
import json
import re

BOARD=218
STRIDE=4
TARGET="Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1"
PROOF="07e67395986fac248f2f0a615e10032744e4b123068799de1993ff3e71d15f33"
REDUCTION="29d9ae752c7db35fed715c60cf703908d982750ef490740bc5c4e8970dd8302f"
POINT=[1<<(STRIDE*p) for p in range(2*BOARD)]
def identity(b):
    return {"sha256":sha256(b).hexdigest(),
            "git_blob":sha1(f"blob {len(b)}\0".encode()+b).hexdigest()}


def replay(proof, reduction):
    lines=proof.decode()
    assert identity(proof)["sha256"]==PROOF and identity(reduction)["sha256"]==REDUCTION
    endpoint=lines.split('def endpointCase :\n',1)[1].split(' := by\n',1)[0]
    registered=reduction.decode().split('def H1 : Prop :=\n',1)[1].split('\n\ndef H2 :',1)[0]
    assert endpoint==registered and lines.rstrip().endswith("theorem OMA.solution : OMA.R_"+TARGET.rsplit(".",1)[0].replace(".","_")+".H1 := OMA.W315Gap112Heap3.endpointCase")
    def const(name):
        return int(re.search(r"private def "+name+r" : Nat := (0x[0-9a-f]+)\n",lines)[1],16)
    base=[sum(POINT[t*d] for t in range(15)) for d in range(1,16)]
    constants=re.search(r"private def bases : Array Nat := #\[(.*?)\]",lines,re.S)[1]
    assert base==[int(a,16) for a in re.findall(r"0x[0-9a-f]+",constants)]
    rail=const("rails")
    kernel=const("kernel")
    decode=const("decode")
    blank=const("blankMask")
    valid_rows=[(a,d) for d in range(1,16) for a in range(BOARD-14*d)]
    slot=lambda a,d: (d-1)*BOARD+a+14*d
    assert rail==sum(1<<(STRIDE*slot(a,d)) for a,d in valid_rows)
    assert kernel==sum(b<<(STRIDE*BOARD*i) for i,b in enumerate(base))
    assert blank==sum(POINT[p] for p in range(BOARD) if p not in (109,110,111))
    relevant=set(range(BOARD))|{slot(a,d) for a,d in valid_rows}
    for i in relevant:
        h=pow(2,STRIDE*i,6547)
        assert (decode>>(12*h))%4096==i
    assert decode%4096==0
    hints={}
    for lo,hi,value,offset in re.findall(r"if (\d+) ≤ i ∧ i < (\d+) then \((0x[0-9a-f]+) >>> \(8\*\(i-(\d+)\)\)\) % 256 else",lines):
        lo,hi,offset=map(int,(lo,hi,offset))
        assert lo==offset and hi<=131072
        v=int(value,16)
        for i in range(lo,hi):
            assert i not in hints
            hints[i]=v%256
            v>>=8
        assert v==0
    assert lines.count("then (0x")==len(re.findall(r"if (\d+) ≤ i ∧ i < (\d+) then \((0x[0-9a-f]+) >>> \(8\*\(i-(\d+)\)\)\) % 256 else",lines))
    # Check the exact Boolean formulas of the Lean selector at all 16 nibble values.
    threshold_exprs=re.findall(r"let at(\d+) := good (.*)\n",lines)
    assert [int(k) for k,_ in threshold_exprs]==list(range(15))
    for t,expr in threshold_exprs:
        tokens=re.findall(r"b[0-3]|\|\|\||&&&|[()]",expr)
        assert "".join(tokens)==expr.replace(" ","")
        for count in range(16):
            bits={f"b{i}":(count>>i)&1 for i in range(4)}
            stack=[]
            for token in tokens:
                if token in bits: stack.append(bits[token])
                elif token==")":
                    last=stack.pop()
                    if stack[-1]=="(": stack.pop()
                    else:
                        op=stack.pop()
                        first=stack.pop()
                        assert stack.pop()=="(" and op in ("&&&","|||")
                        last=first&last if op=="&&&" else first|last
                    stack.append(last)
                else: stack.append(token)
            assert len(stack)==1
            value=stack[0]
            assert (not value)==(count<=int(t))
    board_mask=sum(POINT[:BOARD])
    for r in range(BOARD):
        for p in range(BOARD):
            encoded=(((POINT[BOARD-1-r]<<(8*p))>>(4*(BOARD-1))) |
                     (POINT[2*r]>>(4*p)) |
                     ((POINT[r//2]<<(4*((p+1)//2))) if r%2==p%2 else 0))
            geometric={2*p-r,2*r-p}
            if (r+p)%2==0: geometric.add((p+r)//2)
            assert encoded&board_mask==sum(POINT[q] for q in geometric if 0<=q<BOARD)
    assert len([d for d in range(1,BOARD) if 0<=217-2*d<217-d<217])==108
    marks=[(kernel<<(STRIDE*p))&rail for p in range(BOARD)]
    for p in range(BOARD):
        assert marks[p]==sum(1<<(STRIDE*slot(a,d)) for a,d in valid_rows
                             if a<=p<=a+14*d and (p-a)%d==0)
    def choose(state,p):
        c,m,r,z,e,o=state
        banned= ((r<<(8*p))>>(4*(BOARD-1))) | (z>>(4*p)) | ((o if p%2 else e)<<(4*((p+1)//2)))
        return ((c&~banned)|POINT[p],m|marks[p],r|POINT[BOARD-1-p],z|POINT[2*p],
                e if p%2 else e|POINT[p//2], o|POINT[p//2] if p%2 else o)
    def erase(state,p):
        return (state[0]&~POINT[p],*state[1:])
    def close(state,i,fuel,cnt):
        while fuel:
            fuel-=1
            c,m,*_=state
            rows=rail&~m
            # Lexicographically minimize the four candidate-count bit planes.
            packed=c*kernel
            for bit in (3,2,1,0):
                smaller=rows&~(packed>>bit)
                if smaller: rows=smaller
            index=((rows&-rows).bit_length()-1)//4 if rows else 0
            d=index//BOARD+1
            a=max(0,index%BOARD-14*d)
            assert 1<=d<=15 and a+14*d<BOARD
            left=c&(base[d-1]<<(4*a))
            if not left:
                cnt['conflicts']+=1
                return True
            p=((left&-left).bit_length()-1)//4
            assert 0<=p<BOARD
            if left==POINT[p]:
                cnt['forces']+=1
                state=choose(state,p)
                continue
            encoded=hints.get(i,0)
            if encoded: p=encoded-1
            assert 0<=p<BOARD
            cnt['splits']+=1
            return close(choose(state,p),2*i+1,fuel,cnt) and close(erase(state,p),2*i+2,fuel,cnt)
        return False
    init=(blank,0,0,0,0,0)
    for p in (108,112,217,74,83): init=choose(init,p)
    assert "private def initial : State := choose (choose (choose ⟨blankMask, 0, 0, 0, 0, 0⟩ 108) 112) 217" in lines
    for name,body in [('prefix0','initial'),('prefix1','choose prefix0 74'),('prefix2','choose prefix1 83'),('s0','prefix2')]:
        assert f"private def {name} : State := {body}\n" in lines
    states=[init]
    provenance={}
    for idx,op,prior,p in re.findall(r"private def s(\d+) : State := (choose|erase) s(\d+) (\d+)\n",lines):
        idx,prior,p=map(int,(idx,prior,p))
        assert idx==len(states) and prior<idx and p<BOARD
        provenance[idx]=(op,prior,p)
        states.append((choose if op=='choose' else erase)(states[prior],p))
    total=Counter()
    tree=Counter()
    roots={}
    reached={0}
    entries={int(i):body for i,j,body in re.findall(r"private def c(\d+) : Closed s(\d+) :=\n  ([^\n]+)\n",lines) if i==j}
    assert set(entries)==set(range(len(states))) and len(states)==340
    for i,state in enumerate(states):
        assert i in reached
        body=entries[i]
        if (m:=re.fullmatch(r"splitClosed s(\d+) (\d+) c(\d+) c(\d+)",body)):
            parent,p,t,f=map(int,m.groups())
            assert parent==i and provenance[t]==("choose",i,p) and provenance[f]==("erase",i,p)
            assert t not in reached and f not in reached
            reached.update((t,f))
            tree['splits']+=1
        elif (m:=re.fullmatch(r"forceClosed s(\d+) (\d+) (\d+) (\d+) \(by decide \+kernel\) c(\d+)",body)):
            parent,a,d,p,child=map(int,m.groups())
            assert parent==i and 1<=d<=15 and a+14*d<BOARD
            assert state[0]&(base[d-1]<<(4*a))==POINT[p]
            assert provenance[child]==("choose",i,p) and child not in reached
            reached.add(child)
            tree['forces']+=1
        else:
            m=re.fullmatch(r"check_sound (\d+) s(\d+) (\d+) \(by decide \+kernel\)",body)
            assert m,body
            depth,parent,index=map(int,m.groups())
            assert depth==218 and parent==i
            cnt=Counter()
            assert close(state,index,depth,cnt),i
            assert cnt['conflicts']==1+cnt['splits']
            total.update(cnt)
            tree['checks']+=1
            roots[str(i)]={"heap_index":index,**cnt}
    assert tree=={'splits':167,'forces':5,'checks':168}
    return {"proof":identity(proof),"reduction":identity(reduction),
            "registered_endpoint_text_equal":True,"progressions15":len(valid_rows),
            "red3_progressions":sum(BOARD-2*d for d in range(1,109)),
            "finite_decode_entries":len(relevant),"selector_truth_table_cases":240,
            "single_mark_avoidance_checks":BOARD*BOARD,"blank_exclusions":[109,110,111],
            "red_prefix":[108,112,217,74,83],"certificate_states":len(states),
            "certificate_tree":dict(tree),"check_replay_total":dict(total),"individual_checks":roots}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo",nargs="?",type=Path)
    args=parser.parse_args()
    if args.repo:
        proof=args.repo/"proofs"/(TARGET+".lean")
        reduction=args.repo/"reductions"/(TARGET.rsplit(".",1)[0]+".lean")
    else:
        proof=Path("proof_snapshot.lean")
        reduction=Path("reduction_snapshot.lean")
    print(json.dumps(replay(proof.read_bytes(),reduction.read_bytes()),indent=2))
