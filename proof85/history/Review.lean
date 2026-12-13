import Pancakes.Words

/-!
Each historical word is a finite sequence of cuts and free contractions.
The old and new budgets differ by one unit per nonsingleton run. Gap
contents contribute the same amount at both ends of a word.
-/
namespace Pancakes.History
open List Tok

def pieces : Nat → Nat → View
  | 0, _ => []
  | n+1, r =>
    let x := r%256
    let y := (r >>> 8)%256
    (if x=0 then gap else run (x-1) (y-1)) :: pieces n (r >>> 16)

def contacts : Nat → Nat → Edges
  | 0, _ => []
  | n+1, r => (r%256,(r >>> 8)%256) :: contacts n (r >>> 16)

def instructions : Nat → Nat → Row
  | 0, _ => []
  | n+1, r => r%256 :: instructions n (r >>> 8)

structure Record where
  ts : View
  e : Edges
  cmd : Row

def decode (r : Nat) : Record :=
  let n := r%256
  let m := (r >>> 8)%256
  let k := (r >>> 16)%256
  ⟨pieces n (r >>> 24), contacts m (r >>> (24+16*n)),
    instructions k (r >>> (24+16*(n+m)))⟩

def oldValue : Tok → Nat
 | gap => 0
 | run a b => if a=b then 8 else 11

def old (s : View) := (s.map oldValue).sum

def Wins (x : Record) : Bool :=
  match execute x.e x.ts x.cmd with
  | none => false
  | some (us,k) => 0 < k && old x.ts + 1 == old us + 5*k && weight us + 5*k ≤ weight x.ts

def accepts (r : Nat) := Wins (decode r)

theorem progress {n w : Nat} {f : Env} {P : Guard} {p : Row} (x : Record)
    (ok : Wins x) (he : Holds n f x.e) (h : Fits n f P x.ts p w) :
    ∃ (q : Row) (us : View) (k : Nat), Flips p q k ∧ Fits n f P us q w ∧
      0 < k ∧ old x.ts + 1 = old us + 5*k ∧ weight us + 5*k ≤ weight x.ts := by
  unfold Wins at ok
  match eq : execute x.e x.ts x.cmd with
  | none => simp [eq] at ok
  | some (us,k) =>
    simp [eq] at ok
    obtain ⟨q,moves,fit⟩ := execSound x.cmd he h eq
    exact ⟨q,us,k,moves,fit,ok.1.1,ok.1.2,ok.2⟩

end Pancakes.History
