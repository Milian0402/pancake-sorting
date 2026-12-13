import Direct.Last

/-! Check the exact address used by the executable, including every outgoing
edge and strict address descent. A cached entry for some other program
address, even a provably good one, cannot certify the current instruction. -/
namespace Pancakes.Direct
open List Std

def atOp (s : State) : Op → State
  | .pay _ => s
  | _ => normal s

def entry (prog : Program) (s : State) (pc : Nat) := atOp s (prog pc).1

def dispatch (t : State) : List State → Row → Nat
  | s::ss, i::is => if s == t then i else dispatch t ss is
  | _, _ => 0

/-- All the local facts needed by the interpreter at this exact address. -/
inductive Booked (prog : Program) : State → Nat → Prop
| valid {s : State} {pc : Nat} {kids : List State}
    (expansion : nextStates s (prog pc).1 = some kids)
    (lower : ∀ t ∈ kids, dispatch t kids (prog pc).2 < pc)
    (ready : ∀ t ∈ kids, let i := dispatch t kids (prog pc).2
                         Booked prog (entry prog t i) i) :
    Booked prog s pc

abbrev Ledger := HashSet (State × Nat)
def Clean (prog : Program) (m : Ledger) : Prop :=
  ∀ s i, (s,i) ∈ m → Booked prog s i

def edges (pc : Nat) (visit : State → Nat → Ledger → Option Ledger) :
    List State → Row → Ledger → Option Ledger
| [], [], m => some m
| t::ts, i::is, m =>
  if i < pc then (visit t i m).bind (edges pc visit ts is)
  else none
| _, _, _ => none

def audit (prog : Program) : Nat → State → Nat → Ledger → Option Ledger
| 0, _, _, _ => none
| d+1, s, pc, m =>
  let (op,ids) := prog pc
  match op with
  | .pay cmd => if funded s.ts s.e cmd then some m else none
  | _ =>
    let t := normal s
    if m.contains (t,pc) then some m else
    match nextStates t op with
    | none => none
    | some kids =>
      (edges pc (audit prog d) kids ids m).map (fun m' => m'.insert (t,pc))

def Precise (prog : Program) (visit : State → Nat → Ledger → Option Ledger) : Prop :=
  ∀ s i m r, Clean prog m → visit s i m = some r →
    Clean prog r ∧ Booked prog (entry prog s i) i

variable {prog : Program} {s : State} {pc d : Nat} {m r : Ledger} {kids : List State} {ids : Row}

theorem edgesSound {visit : State → Nat → Ledger → Option Ledger} (sound : Precise prog visit)
    (prior : Clean prog m) (ok : edges pc visit kids ids m = some r) :
    Clean prog r ∧ ∀ t ∈ kids, let i := dispatch t kids ids
                               i < pc ∧ Booked prog (entry prog t i) i := by
  induction kids generalizing ids m with
  | nil =>
    cases ids with
    | nil =>
      simp only [edges,Option.some.injEq] at ok
      subst r
      exact ⟨prior,by simp⟩
    | cons => contradiction
  | cons s ts ih =>
    cases ids with
    | nil => contradiction
    | cons i is =>
      rw [edges] at ok
      split at ok
      · rename_i hi
        obtain ⟨m',first,rest⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨sm',book⟩ := sound _ _ _ _ prior first
        obtain ⟨sr,tail⟩ := ih sm' rest
        refine ⟨sr,?_⟩
        intro t ht
        dsimp only
        rw [dispatch]
        split
        · rename_i eq; obtain rfl := eq_of_beq eq; exact ⟨hi,book⟩
        · rename_i ne
          exact tail t ((mem_cons.mp ht).resolve_left (by intro eq; subst t; simp at ne))
      · contradiction

theorem auditSound (prog : Program) (d : Nat) : Precise prog (audit prog d) := by
  induction d with
  | zero => intro s i m r sm h; contradiction
  | succ d ih =>
    intro s i m r sm h
    rw [audit] at h
    generalize hprog : prog i = pair at h
    obtain ⟨op,ids⟩ := pair
    dsimp only at h
    unfold entry
    rw [hprog]
    dsimp only
    split at h
    · rename_i cmd
      split at h
      · rename_i ok
        simp only [Option.some.injEq] at h
        subst r
        exact ⟨sm,.valid (kids:=[]) (by simp [nextStates,hprog,atOp,ok]) (by simp) (by simp)⟩
      · contradiction
    · rename_i other
      have eq : atOp s op = normal s := by cases op <;> first | rfl | exact False.elim (other _ rfl)
      rw [eq]
      split at h
      · rename_i mem
        simp only [Option.some.injEq] at h
        subst r
        exact ⟨sm,sm _ _ (HashSet.contains_iff_mem.mp mem)⟩
      · split at h
        · contradiction
        · rename_i kids ex
          obtain ⟨m',all,eq⟩ := Option.map_eq_some_iff.mp h
          subst r
          obtain ⟨sm',go⟩ := edgesSound ih sm all
          have good : Booked prog (normal s) i :=
            .valid (kids:=kids) (by rw [hprog];exact ex) (by rw [hprog]; exact fun t ht => (go t ht).1)
              (by rw [hprog]; exact fun t ht => (go t ht).2)
          refine ⟨?_,good⟩
          intro t j ht
          rcases HashSet.mem_insert.mp ht with eq|hit
          · have pair := eq_of_beq eq
            simp only [Prod.mk.injEq] at pair
            obtain ⟨rfl,rfl⟩ := pair
            exact good
          · exact sm' t j hit

def admissible (prog : Program) (d pc : Nat) : Bool := (audit prog d root pc ∅).isSome

theorem checked (ok : admissible prog d pc) : Booked prog (entry prog root pc) pc := by
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp ok
  exact (auditSound prog d root pc ∅ r
    (by intro t i h; exact False.elim (HashSet.not_mem_empty h)) hr).2

end Pancakes.Direct
