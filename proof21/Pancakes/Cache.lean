import Pancakes.Canonical
import Pancakes.Decode
namespace Pancakes
open Std List

abbrev Cache := HashSet State
def Sound (B : Nat) (m : Cache) := ∀ t ∈ m, Covered B t

def visitAll (f : State → Nat → Cache → Option Cache) :
    List State → List Nat → Cache → Option Cache
| [], [], m => some m
| t::ts, i::is, m =>
  match f t i m with
  | none => none
  | some m' => visitAll f ts is m'
| _, _, _ => none

/-- Cache only proofs of subtrees. Hash collisions still require full equality. -/
def verify (B : Nat) (prog : Program) : Nat → State → Nat → Cache → Option Cache
| 0, _, _, _ => none
| d+1, s, pc, m =>
  let (op,ids) := prog pc
  match op with
  | .pay cmd => if paid s.ts s.e cmd then some m else none
  | _ =>
    let t := normal s
    if m.contains t then some m else
    match expand B t op with
    | none => none
    | some kids =>
      (visitAll (verify B prog d) kids ids m).map (fun m' => m'.insert t)

def GoodStep (B : Nat) (f : State → Nat → Cache → Option Cache) :=
  ∀ s i m r, Sound B m → f s i m = some r → Sound B r ∧ Covered B s

variable {B : Nat} {m r : Cache} {kids : List State} {ids : List Nat}
theorem visitSound {f : State → Nat → Cache → Option Cache} (gf : GoodStep B f)
    (sm : Sound B m) (ok : visitAll f kids ids m = some r) :
    Sound B r ∧ ∀ s ∈ kids, Covered B s := by
  induction kids generalizing ids m with
  | nil =>
    cases ids with
    | nil =>
      simp only [visitAll,Option.some.injEq] at ok
      subst r
      exact ⟨sm,by simp⟩
    | cons => contradiction
  | cons s ts ih =>
    cases ids with
    | nil => contradiction
    | cons i is =>
      rw [visitAll] at ok
      split at ok
      · contradiction
      · rename_i m' eq
        obtain ⟨sm',g⟩ := gf _ _ _ _ sm eq
        obtain ⟨sr,rest⟩ := ih sm' ok
        exact ⟨sr,forall_mem_cons.mpr ⟨g,rest⟩⟩

theorem verifySound (prog : Program) (B d : Nat) : GoodStep B (verify B prog d) := by
  induction d with
  | zero => intro s i m r sm h; contradiction
  | succ d ih =>
    intro s i m r sm h
    rw [verify] at h
    generalize hprog : prog i = pair at h
    obtain ⟨op,ids⟩ := pair
    dsimp only at h
    split at h
    · rename_i cmd
      split at h
      · rename_i ok
        simp only [Option.some.injEq] at h
        subst r
        exact ⟨sm,fun _ _ _ _ he fit pm ind => paidSound ok he fit pm ind⟩
      · contradiction
    · split at h
      · rename_i mem
        simp only [Option.some.injEq] at h
        subst r
        exact ⟨sm,normalSound (sm _ (HashSet.contains_iff_mem.mp mem))⟩
      · split at h
        · contradiction
        · rename_i kids ex
          obtain ⟨m',all,eq⟩ := Option.map_eq_some_iff.mp h
          subst r
          obtain ⟨sm',go⟩ := visitSound ih sm all
          have good := expandSound ex go
          refine ⟨?_,normalSound good⟩
          intro t ht
          rcases HashSet.mem_insert.mp ht with eq|hit
          · exact eq_of_beq eq ▸ good
          · exact sm' t hit

def accept (B : Nat) (prog : Program) (depth pc : Nat) : Bool :=
  (verify B prog depth root pc ∅).isSome

theorem accepted {prog : Program} {depth pc : Nat} (ok : accept B prog depth pc) :
    Covered B root := by
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp ok
  exact (verifySound prog B depth root pc ∅ m (by intro t h; exact False.elim (HashSet.not_mem_empty h)) hm).2

end Pancakes
