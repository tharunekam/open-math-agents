"""Repair the three diagnostics without changing any claimed finite obligations."""
from pathlib import Path
from hashlib import sha256
import argparse

parser=argparse.ArgumentParser()
parser.add_argument('input',type=Path)
parser.add_argument('output',type=Path)
args=parser.parse_args()
s=args.input.read_text()
a=s.index('private def nextAction (s : State)')
b=s.index('private lemma splitClosed',a)
row='readRow (selectRows s)' if 'private def selectRows ' in s else 'readRow (selectFlags (activeMask s))'
assert ('let row := '+row) in s[a:b]

generic='''private def preferAction (first : Action) (later : Unit → Action) : Action :=
  match first with
  | .unknown => later ()
  | a => a

private lemma preferAction_sound (c : Nat → Bool) (first : Action) (later : Unit → Action)
    (hfirst : first.Sound c) (hlater : (later ()).Sound c) :
    (preferAction first later).Sound c := by
  cases first with
  | unknown => exact hlater
  | conflict _ _ => exact hfirst
  | forced _ _ _ => exact hfirst
  | splitAt _ => exact hfirst

private def actionFromRow (s : State) (row : Nat × Nat) (p : Nat) : Action :=
  preferAction (rawAction s (some row) 0 false) (fun _ => rawAction s none p true)

private lemma actionFromRow_sound (s : State) (row : Nat × Nat) (p : Nat)
    (c : Nat → Bool) (hc : Compatible s c) (hb : NoBlueRuns c) :
    (actionFromRow s row p).Sound c :=
  preferAction_sound c (rawAction s (some row) 0 false) (fun _ => rawAction s none p true)
    (raw_sound s (some row) 0 false c hc hb) (raw_sound s none p true c hc hb)

private def checkWith (step : State → Nat → Action) : Nat → State → Nat → Bool
  | 0, _, _ => false
  | n+1, s, i =>
    match step s i with
    | .unknown => false
    | .conflict _ _ => true
    | .forced _ _ p => checkWith step n (choose s p) i
    | .splitAt p => checkWith step n (choose s p) (2*i+1) &&
        checkWith step n (erase s p) (2*i+2)

private lemma checkWith_sound (step : State → Nat → Action)
    (sound : ∀ (s : State) (i : Nat) (c : Nat → Bool),
      Compatible s c → NoBlueRuns c → (step s i).Sound c)
    (n : Nat) (s : State) (i : Nat) (ok : checkWith step n s i = true) : Closed s := by
  intro c hr hb hc
  induction n generalizing s i with
  | zero =>
    change false = true at ok
    cases ok
  | succ n ih =>
    have good := sound s i c hc hb
    cases h : step s i with
    | unknown => simp only [checkWith, h, Bool.false_eq_true] at ok
    | conflict a d => simpa only [h, Action.Sound] using good
    | forced a d p =>
      have hp : HasRed c p := by simpa only [h, Action.Sound] using good
      exact ih (choose s p) i (by simpa only [checkWith, h] using ok)
        (choose_compatible hc hr hp)
    | splitAt p =>
      simp only [checkWith, h, Bool.and_eq_true] at ok
      by_cases hp : HasRed c p
      · exact ih (choose s p) (2*i+1) ok.1 (choose_compatible hc hr hp)
      · exact ih (erase s p) (2*i+2) ok.2 (erase_compatible hc hp)

'''
special='''private def selectedRow (s : State) : Nat × Nat := ROW

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private lemma nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private lemma check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

'''.replace('ROW',row)
s=s[:a]+special+s[b:]
before='private def selectRows ' if 'private def selectRows ' in s else 'private def selectFlags '
i=s.index(before)
s=s[:i]+generic+s[i:]
guard='force112 ext e108 e112 e217 gap finiteObstruction'
assert s.count(guard)==1
s=s.replace(guard,'force112 ext e108 e112 e217 gap (finiteObstruction ext)')
args.output.parent.mkdir(exist_ok=True,parents=True)
args.output.write_text(s)
print(len(s.encode()),sha256(s.encode()).hexdigest())
