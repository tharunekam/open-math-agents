"""Audit the standalone direct replay against the independently verified complete native trace."""
from array import array
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

verification = Path(__file__).resolve().parent
finite = verification.parent / "finite"
folder = finite / "diagnostics/direct-cut82"
standalone = folder / "Green15DirectCut82Standalone.lean"
source = standalone.read_text()
original = next((finite / "segmented-v2-abstract").glob("*.lean")).read_text()
digest = lambda path: sha256(path.read_bytes()).hexdigest()
assert digest(standalone) == "ee3d3f59cd285c906ba74ff31bfb31ffc6be79f42cc06885944c02dc8a1bf30c"
assert source.split("private def cutState0")[0] == original.split("private def preferAction")[0]
state_def = re.compile(r"^private def cutState(\d+) : State := (.+)$", re.M)
path = state_def.findall(source)
states = dict(state_def.findall(original))
assert len(path) == 12 and all(states[n] == body for n, body in path)
steps = []
parent = 0
for index, body in path[1:]:
    operation, previous, point = re.fullmatch(r"(choose|erase) cutState(\d+) (\d+)", body).groups()
    assert int(previous) == parent
    parent = int(index)
    steps.append((operation, int(point)))
assert parent == 82


def read_tree(lines):
    line = next(lines)
    if line.startswith("directBlock"):
        return int(line.removeprefix("directBlock"))
    pivot = int(re.fullmatch(r"if k < (\d+) then", line)[1])
    left = read_tree(lines)
    assert next(lines) == "else"
    return pivot, left, read_tree(lines)


section = source[source.index("private def directBlockAt"):source.index("private def directWord")]
lines = iter(x.strip() for x in section.splitlines()[1:] if x.strip())
tree = read_tree(lines)
assert not list(lines)
blocks = {int(k): int(h, 16) for k, h in re.findall(r"^private def directBlock(\d+) : Nat := (0x[\da-f]+)$",source,re.M)}
words = []
for i in range(5493):
    selector = tree
    while isinstance(selector, tuple):
        pivot, left, right = selector
        selector = left if i // 128 < pivot else right
    assert selector == i // 128
    words.append((blocks[selector] >> (24 * (i % 128))) % 2**24)
assert len(blocks) == 43
packed = folder / "h1-cut82.u24"
assert b"".join(w.to_bytes(3, "little") for w in words) == packed.read_bytes()
tracefile = finite / "trace112.u16"
assert digest(tracefile) == "57ba22b6d775d76e5573af80a37f7a1a8a510e9afa7baac5b1dc6234e82ccb16"
trace = array("H")
trace.frombytes(tracefile.read_bytes())
if sys.byteorder != "little":
    trace.byteswap()


def after_subtree(index):
    pending = 1
    while pending:
        word = trace[index]
        index += 1
        if word < 218:
            pending += 1
        elif 256 <= word < 4096:
            pending -= 1
        else:
            assert word >= 4096
    return index


def choose(state, point):
    reds, possible = state
    assert (possible >> point) & 1
    banned = set()
    for red in reds:
        banned.update([2 * point - red, 2 * red - point])
        if (point + red) % 2 == 0:
            banned.add((point + red) // 2)
    assert not banned.intersection(reds | {point})
    return reds | {point}, possible & ~sum(1 << q for q in banned if 0 <= q < 218)


state = (set(), (2**218 - 1) ^ sum(1 << p for p in [109, 110, 111]))
for mandatory in [108, 112, 217]:
    state = choose(state, mandatory)
start = 0
for operation, p in steps:
    assert trace[start] == p and p not in state[0] and (state[1] >> p) & 1
    if operation == "choose":
        start += 1
        state = choose(state, p)
    else:
        start = after_subtree(start + 1)
        state = state[0], state[1] & ~(1 << p)
end = after_subtree(start)
assert (start, end) == (1750747, 1756240)
rows = [(a,d) for d in range(1,16) for a in range(218-14*d)]
visited = set()
counts = Counter()
max_depth = 0


def replay(index, state, depth):
    global max_depth
    assert index not in visited and 0 <= index < len(words)
    visited.add(index)
    max_depth = max(max_depth, depth)
    word = words[index]
    source_word = trace[start + index]
    reds, possible = state
    if word % 4 == 1:
        point = (word // 4) % 256
        assert source_word == point and point not in reds and (possible >> point) & 1
        counts["split"] += 1
        next_index = replay(index + 1, choose(state, point), depth + 1)
        assert word // 1024 == next_index
        return replay(next_index, (reds, possible & ~(1 << point)), depth + 1)
    assert word % 4 == 2 and source_word >= 256
    a, d = divmod(word // 4, 16)
    forced = source_word >= 4096
    assert (a,d) == rows[source_word - (4096 if forced else 256)]
    row = set(range(a, a + 15*d, d))
    assert len(row) == 15 and max(row) < 218 and not reds.intersection(row)
    left = possible & sum(1 << p for p in row)
    if not forced:
        assert left == 0
        counts["conflict"] += 1
        return index + 1
    assert left.bit_count() == 1
    counts["forced"] += 1
    return replay(index + 1, choose(state, left.bit_length()-1), depth+1)


assert replay(0, state, 0) == len(words) == len(visited) and max_depth == 31
assert "directCheckWith_sound directStep directRight directStep_sound 32 cutState82 0 (by decide +kernel)" in source
assert "CutEvidence" not in source
print(json.dumps({"source":digest(standalone),"packed":digest(packed),"original_range":[start,end],"counts":counts,"depth":max_depth,"fuel":32}))
