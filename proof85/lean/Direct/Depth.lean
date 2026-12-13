import Direct.Extend

/-!
A short word solves the current stack. When the word exceeds a tighter
budget, a small directory must contain the same stack. All extra work
at the next size can then be checked on that directory. The offset
distinguishes the possible positions of the next maximum.
-/
namespace Pancakes.Direct.Planes
open List
variable {n i j k d b m : Nat} {p q l r ms : Row}

variable {w a z o : Nat} {program : Plan} {u v : Matrix} {mods : Row}

def late : Nat → Plan → Nat
  | _, [] => 0
  | 0, m::rest => enabled m ||| late 0 rest
  | d+1, _::rest => late d rest

theorem over (h : d < (word i program).length) : (late d program).testBit i = true := by
  induction program generalizing d with
  | nil => simp [word] at h
  | cons m rest ih =>
    rw [word] at h
    cases d with
    | zero =>
      rw [late,Nat.testBit_or]
      split at h
      · simp [ih h]
      · rename_i hne
        simp [on hne]
    | succ d =>
      rw [late]
      apply ih
      split at h
      · omega
      · rw [length_cons] at h
        omega

def window (w a o : Nat) (v : Matrix) : Matrix := fun j =>
  (repeatTo (o+w) a v j).map (fun x => x >>> o)

theorem window_column (hi : i < w) (ha : 0 < a) :
    column (window w a o v j) i = column (v j) ((o+i)%a) := by
  rw [← copied (Nat.add_lt_add_left hi o) ha]
  simp only [window,column,map_map,Function.comp_def,Nat.testBit_shiftRight]

def misses (w o : Nat) (u v : Matrix) : Row → Nat
  | [] => ones w
  | a::as => mismatch w u (window w a o v) (range 4) &&& misses w o u v as

def sent (w z o d : Nat) (u v : Matrix) (program : Plan) (mods : Row) : Bool :=
  mods.all (fun a => decide (0 < a ∧ a ≤ z)) &&
    (late d program &&& misses w o u v mods == 0)

def route (p : Row) (v : Matrix) (i z o : Nat) (mods : Row)
    (hi : i < w) (addrOk : ∀ j < 4, column (u j) i = image p j)
    (good : ∀ a ∈ mods, 0 < a ∧ a ≤ z) (ok : (misses w o u v mods).testBit i = false) :
    {t // t < z ∧ ∀ j < 4, column (v j) t = image p j} := by
  match mods with
  | [] => simp [misses,bits_ones,hi] at ok
  | a::as =>
    have okA := good a (mem_cons_self ..)
    if hit : aligned p v ((o+i)%a) then
      exact ⟨(o+i)%a,Nat.lt_of_lt_of_le (Nat.mod_lt _ okA.1) okA.2, fun _ hj =>
        eq_of_beq (all_eq_true.mp hit _ (mem_range.mpr hj))⟩
    else
      refine route p v i z o as hi addrOk (fun a ha => good a (mem_cons_of_mem _ ha)) ?_
      rw [misses,Nat.testBit_and] at ok
      cases ht : (misses w o u v as).testBit i
      · rfl
      · simp only [ht,Bool.and_true] at ok
        apply False.elim
        apply hit
        apply all_eq_true.mpr
        intro j hj
        have e := equal_plane hi ok hj
        rw [window_column hi okA.1] at e
        exact beq_iff_eq.mpr (e.symm.trans (addrOk j (mem_range.mp hj)))

abbrev Stage (n d z : Nat) (p : Row) (v : Matrix) :=
  Script p (range n) d ⊕ {t // t < z ∧ ∀ j < 4, column (v j) t = image p j}

def part (pm : p.Perm (range n)) (limit : n ≤ 16) (hi : i < w)
    (addrOk : ∀ j < 4, column (u j) i = image p j)
    (ok : check n w u program) (pass : sent w z o d u v program mods) :
    Stage n d z p v := by
  if hard : d < (word i program).length then
    have pair := (Bool.and_eq_true ..).mp pass
    have e : late d program &&& misses w o u v mods = 0 := eq_of_beq pair.2
    have e' := congrArg (fun x : Nat => x.testBit i) e
    simp only [Nat.testBit_and,over hard,Bool.true_and,Nat.zero_testBit] at e'
    exact .inr (route p v i z o mods hi addrOk
      (fun _ hm => of_decide_eq_true (all_eq_true.mp pair.1 _ hm)) e')
  else
    exact .inl ⟨word i program,by omega,by
      intro k mem
      rw [pm.length_eq,length_range]
      exact legal_word ((Bool.and_eq_true ..).mp ok).1 mem,
      correct pm limit hi addrOk ok⟩


variable {delta : Nat} {bank : List Plan}

abbrev Layers (n d w : Nat) (u : Matrix) :=
  ∀ (p : Row), p.Perm (range n) → Stage n d w p u

def testLayer (n d w z delta : Nat) (u v : Matrix) (mods : Row)
    (g : Nat) (plan : Plan) : Bool :=
  check (n+1) w (raised n w g u) plan &&
    sent w z (delta*g) (d+2) (raised n w g u) v plan mods

def advance (layers : Layers n d w u)
    (limit : n+1 ≤ 16) (plans : Nat → Plan)
    (cert : ∀ g < n+1, testLayer n d w z delta u v mods g (plans g)) :
    Layers (n+1) (d+2) z v := by
  intro p pm
  have m := pm.symm.subset (mem_range.mpr (Nat.lt_succ_self n))
  obtain ⟨l,r,⟨eq⟩⟩ := splitAtValue p n m
  subst p
  match layers _ (previous pm) with
  | .inl small =>
    apply Sum.inl
    rw [range_succ]
    exact ((First.lower n l r).seq (First.appendTail small [n])).loosen (by omega)
  | .inr a =>
    have hg : l.length < n+1 := by
      have le := pm.length_eq
      simp only [length_append,length_cons,length_range] at le
      omega
    have pair := (Bool.and_eq_true ..).mp (cert _ hg)
    refine part pm limit a.property.1 ?_ pair.1 pair.2
    intro j hj
    rw [col_raised a.property.1 (a.property.2 j hj),insert_eq]

def finish (layers : Layers n d w u) (limit : n+1 ≤ 16)
    (ok : extensions n w (d+2) u bank) (p : Row) (pm : p.Perm (range (n+1))) :
    Script p (range (n+1)) (d+2) := by
  have m := pm.symm.subset (mem_range.mpr (Nat.lt_succ_self n))
  obtain ⟨l,r,⟨eq⟩⟩ := splitAtValue p n m
  subst p
  match layers _ (previous pm) with
  | .inl small =>
    rw [range_succ]
    exact ((First.lower n l r).seq (First.appendTail small [n])).loosen (by omega)
  | .inr a => exact useBank pm limit a.property.1 a.property.2 ok

#print axioms finish

end Pancakes.Direct.Planes
