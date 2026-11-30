"""Build the optimized H1 source from the exact repaired nine-bit proof and no other inputs."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re

def digest(data):
    return sha256(data).hexdigest()

def packed_digits(keys):
    return sum(1 << (4 * q) for q in keys)

def fourbit(source):
    board = 218
    rows = [(a, d) for d in range(1, 16) for a in range(board - 14 * d)]
    keys = [(d - 1) * board + a + 14 * d for a, d in rows]
    slots = [(d - 1) * board + t * d for d in range(1, 16) for t in range(15)]
    assert len(keys) == len(set(keys)) == 1590 and len(set(slots)) == 225
    all_coefficients = Counter(x + p for x in slots for p in range(board))
    assert max(all_coefficients.values()) == 15
    rails, kernel = packed_digits(keys), packed_digits(slots)
    prime = 6547
    assert all(prime % j for j in range(2, isqrt(prime) + 1))
    keys_through = max(keys)
    residues = [pow(16, q, prime) for q in range(keys_through + 1)]
    assert len(set(residues)) == len(residues)
    decode = sum(q << (12 * slot) for q, slot in enumerate(residues))
    assert all((decode >> (12 * slot)) % 4096 == q for q, slot in enumerate(residues))
    source=source.replace('private def stride : Nat := 9','private def stride : Nat := 4')
    source=re.sub(r'private def rails : Nat := .*?\n(?=private def firstBit)',
                  f'private def decode : Nat := {hex(decode)}\n\n',source,flags=re.S)
    source=source.replace('private def choose (s : State)',
        f'private def rails : Nat := {hex(rails)}\n\nprivate def kernel : Nat := {hex(kernel)}\n\nprivate def choose (s : State)')
    source=source.replace('s.marked ||| q,','s.marked ||| ((kernel <<< (stride*p)) &&& rails),')
    source=source.replace('x % 3299',f'x % {prime}').replace('findIndex (firstBit m <<< 8)','findIndex (firstBit m)')
    bases=[packed_digits(t*d for t in range(15)) for d in range(1,16)]
    source=re.sub(r'private def bases : Array Nat := .*?\n\n',
        'private def bases : Array Nat := #['+',\n  '.join(map(hex,bases))+']\n\n',source,flags=re.S)
    blank=packed_digits(p for p in range(board) if not 108<p<112)
    source=re.sub(r'private def blankMask : Nat := \w+',f'private def blankMask : Nat := {hex(blank)}',source)
    select='''private def selectRows (s : State) : Nat :=
  let counts := s.candidates * kernel
  let b0 := counts
  let b1 := counts >>> 1
  let b2 := counts >>> 2
  let b3 := counts >>> 3
  let live := rails ^^^ (rails &&& s.marked)
  let good := fun larger : Nat => live ^^^ (live &&& larger)
'''
    for limit in range(15):
        compare='0' if limit&1 else 'b0'
        for j in range(1,4):
            op='&&&' if limit&(1<<j) else '|||'
            if compare=='0':
                compare='0' if op=='&&&' else f'b{j}'
            else:
                compare=f'(b{j} {op} {compare})'
        select+=f'  let at{limit} := good {compare}\n  if at{limit} ≠ 0 then at{limit} else\n'
    select+='  live\n\n'
    a=source.index('private def selectFlags')
    b=source.index('private def splitHints',a)
    source=source[:a]+select+source[b:]
    return source.replace('readRow (selectFlags (activeMask s))','readRow (selectRows s)')

def packed_hints(source):
    start=source.index('private def splitHints : Array Nat := #[')
    stop=source.index('private def fallback (s : State)',start)
    table, old_decoder=source[start:stop].split(']\n\n',1)
    assert old_decoder=='private def splitHint (i : Nat) : Nat :=\n  ((splitHints[i/128]?.getD 0) >>> (8*(i%128))) % 256\n\n'
    words=[int(x,16) for x in re.findall(r'0x[0-9a-fA-F]+',table)]
    assert len(words)==1024 and all(w.bit_length()<=1024 for w in words)
    encoded=b''.join(w.to_bytes(128,'little') for w in words)
    assert digest(encoded)=='e3856d58d8ae16caa447470792ecc66aa34087db1e68d1653a4ac690f0857513'
    assert len(encoded)==131072 and encoded[-1]==0 and sum(b!=0 for b in encoded)==80715
    blocks=[int.from_bytes(encoded[i:i+4096],'little') for i in range(0,len(encoded),4096)]
    text=''.join(f'private def hintBlock{j:02d} : Nat := {hex(w)}\n\n' for j,w in enumerate(blocks))
    def selector(lo,hi,indent):
        if hi-lo==1:
            return ' '*indent+f'hintBlock{lo:02d}'
        mid=(lo+hi)//2
        return (' '*indent+f'if k < {mid} then\n'+selector(lo,mid,indent+2)+'\n'
                +' '*indent+'else\n'+selector(mid,hi,indent+2))
    text+='private def hintBlockAt (k : Nat) : Nat :=\n'+selector(0,32,2)+'\n\n'
    text+='private def splitHint (i : Nat) : Nat :=\n  if i < 131072 then\n    (hintBlockAt (i/4096) >>> (8*(i%4096))) % 256\n  else 0\n\n'
    return source[:start]+text+source[stop:]

def serialize(source):
    edits=Counter()
    def change(m):
        kind=m[1] or m[2]
        edits[kind]+=1
        return 'private def ' if m[1] else 'def '
    pattern=r'^(private (?:lemma|theorem)) (?=[^\n]+)|^(theorem) (?=force112\b|endpointCase\b)'
    new=re.sub(pattern,change,source,flags=re.M)
    assert edits=={'private lemma':16,'private theorem':432,'theorem':2}
    assert re.findall(r'^(?:private )?(?:lemma|theorem) (\S+)',new,re.M)==['OMA.solution']
    return new,edits

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repaired_ninebit',type=Path)
    parser.add_argument('output_proof',type=Path)
    parser.add_argument('output_manifest',type=Path)
    args=parser.parse_args()
    base=args.repaired_ninebit.read_bytes()
    assert digest(base)=='b3e60a2b09b537e2814a3126c3f7bae5969143bff82ba812d213b88c25c4246b'
    four=fourbit(base.decode())
    # This second fingerprint came from applying the generic oracle repair to the
    # previously reviewed four-bit source, in the opposite transformation order.
    assert digest(four.encode())=='788b76af4099b3cb355ae4c63e1f7af576e704530dc7cd07992fb90c6bd12ef2'
    blocked=packed_hints(four)
    final,edits=serialize(blocked)
    assert '(finiteObstruction ext)' in final
    assert final.count('check_sound 218 cutState')==215
    output=final.encode()
    assert len(output)<512*1024
    args.output_proof.parent.mkdir(parents=True,exist_ok=True)
    args.output_manifest.parent.mkdir(parents=True,exist_ok=True)
    args.output_proof.write_bytes(output)
    manifest={
        'target':'OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1',
        'input':{'sha256':digest(base),'bytes':len(base)},
        'fourbit_intermediate_sha256':digest(four.encode()),
        'block_hint_intermediate_sha256':digest(blocked.encode()),
        'final':{'sha256':digest(output),'bytes':len(output)},
        'hint_bytes':131072,'hint_bytes_sha256':'e3856d58d8ae16caa447470792ecc66aa34087db1e68d1653a4ac690f0857513',
        'native_unpadded_hint_sha256':'aa13483b02f641e14a636ed81089e9d9661ac3237007230e6330aae01b29bcd1',
        'nonzero_hints':80715,'block_count':32,'block_bytes':4096,'selector_depth':5,
        'declaration_kind_edits':dict(edits),'kernel_cuts':215,
        'semantic_deltas':[
          'Four-bit possible-point counts and separately represented covered-row flags. Raw conflict and forced actions retain mathematical guards.',
          'Split guidance uses 32 named naturals and a balanced selector. The signedness is unchanged, byte order is little-endian, and an out-of-range index yields zero.',
          'All 450 supporting proof names retain their types and bodies but use definition declarations. The canonical OMA.solution remains a theorem.',
          'The repaired abstract action-oracle soundness argument and application finiteObstruction ext remain in place.'],
        'standalone_lean_status':'uncompiled candidate'
    }
    args.output_manifest.write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps(manifest['final']))

if __name__=='__main__':
    main()
