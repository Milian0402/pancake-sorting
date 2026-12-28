import rate.Joining

/-!
Physical role inventory. Every visit opens two slots. One contact
uses the output of one visit and the input of its successor. At the
two ends of each row the remaining slots carry opposite roles.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

variable {xs ys : Word} {h i N A W : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {cols : Columns} {fired : List Nat}

def labelsOf (es : Edges) : Word := es.map (fun x => -x.1)
def faces (xs : Word) : Word := xs.flatMap (fun x => [x,-x])

theorem both_ports (es : Edges) : labelsOf (both es) = es.flatMap ports := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change labelsOf (PhaseRows.both e ++ both es) = _
    unfold labelsOf at *
    simp [ih,PhaseRows.both,bond,ports]

theorem face_count (xs : Word) : (faces xs).length = 2*xs.length := by
  simp [faces,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

private theorem chain (x : Int) (xs : Word) :
    faces (x::xs) = x :: ((directed (x::xs)).flatMap ports ++ [-(x::xs).getLastD 0]) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    change x :: -x :: faces (y::ys) = _
    rw [ih]
    rfl

theorem face_inventory (xs : Word) :
    (outside xs ++ labelsOf (bonds xs)).Perm (faces xs) := by
  have p := (bonds_both xs).map (fun e => -e.1)
  change (labelsOf _).Perm (labelsOf _) at p
  rw [both_ports] at p
  refine (p.append_left _).trans ?_
  cases xs with
  | nil => exact .nil
  | cons a xs =>
    rw [chain]
    exact List.Perm.cons _ (List.perm_append_comm (l₁ := [-(a::xs).getLastD 0]))

theorem distinct_faces (v : Valid xs) : (faces xs).Nodup := by
  have p := unique_ports v []
  have eq : residual xs [] = directed xs := by
    apply List.filter_eq_self.mpr
    simp [bonds,directed,flip]
  rw [frontier,eq] at p
  have q := (bonds_both xs).map (fun e => -e.1)
  change (labelsOf _).Perm (labelsOf _) at q
  rw [both_ports] at q
  exact p.perm ((q.symm.append_left _).trans (face_inventory xs))

theorem face_perm (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) : (faces xs).Perm (faces ys) := by
  have decomp (w z : Word) : (faces w).Perm (labelsOf (common w z) ++ frontier w z) := by
    have m := (bonds_partition w z).map (fun e => -e.1)
    rw [List.map_append] at m
    change (labelsOf _).Perm (labelsOf _ ++ labelsOf _) at m
    rw [both_ports] at m
    refine ((face_inventory w).symm.trans (m.append_left _)).trans ?_
    rw [← List.append_assoc]
    exact (List.perm_append_comm.append_right _).trans (List.Perm.of_eq (List.append_assoc ..))
  exact ((decomp xs ys).trans (((common_perm u v).map (fun e : Int × Int => -e.1)).append
    (frontier_perm v u labels))).trans (decomp ys xs).symm

def entry (out : Int → Int) (w : Word) := -out (-w.headD 0)
def exitSlot (out : Int → Int) (w : Word) := -out (w.getLastD 0)
def tips (out : Int → Int) (rs : Chain) :=
  rs.flatMap (fun w => [entry out w,exitSlot out w])

theorem row_ports (out : Int → Int) (w : Word) (ne : w ≠ []) :
    (labelsOf (openings out w)).Perm (labelsOf (internal out w) ++ [entry out w,exitSlot out w]) := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    cases w with
    | nil =>
      simp [labelsOf,openings,bond,internal,entry,exitSlot]
      exact .swap _ _ _
    | cons y ys =>
      specialize ih (by simp)
      apply List.perm_iff_count.mpr
      intro i
      have t := List.perm_iff_count.mp ih i
      have op : labelsOf (openings out (x::y::ys)) =
          [-out x,-out (-x)] ++ labelsOf (openings out (y::ys)) := by
        simp [labelsOf,openings,bond]
      have split : labelsOf (internal out (x::y::ys)) =
          [-out x,-out (-y)] ++ labelsOf (internal out (y::ys)) := by
        simp [labelsOf,internal,joins,bond]
      rw [op,split]
      simp only [entry,exitSlot,List.headD_cons,show (x::y::ys).getLastD 0 = (y::ys).getLastD 0 from rfl,
        List.count_append,List.count_cons,List.count_nil] at t ⊢
      omega

theorem row_inventory (t : Trim a) :
    (labelsOf (t.live.flatMap (openings a.out))).Perm
      (labelsOf (both t.saved) ++ tips a.out t.live) := by
  rw [Trim.saved,(made_all _ _).1]
  have ok : ∀ w ∈ t.live, w ≠ [] := fun w m => (t.short w m).1
  generalize t.live = rs at *
  induction rs with
  | nil => exact .nil
  | cons x rs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    have p := row_ports a.out x (ok x (.head _))
    specialize ih (fun _ m => ok _ (.tail _ m))
    refine ((List.Perm.of_eq (List.map_append (f := fun e : Int × Int => -e.1))).trans
      (p.append ih)).trans ?_
    apply List.perm_iff_count.mpr
    intro i
    simp only [tips,labelsOf,List.map_append,List.flatMap_cons,List.count_append]
    omega

def missing (xs : Word) (t : Trim a) (more : Edges) :=
  outside xs ++ labelsOf (both (t.separated more))

def exposedEnds (xs : Word) (t : Trim a) (more : Edges) :=
  tips a.out t.live ++ missing xs t more

theorem missing_size (ne : xs ≠ []) (t : Trim a) (more : Edges) :
    (missing xs t more).length = 2*(1+(t.separated more).length) := by
  have two : (outside xs).length = 2 := by cases xs <;> simp_all [outside]
  rw [missing,List.length_append,two,labelsOf,List.length_map,both_length,Nat.mul_add,Nat.mul_one]

theorem inventory (t : Trim a) (y : Trim b)
    (inv : (bonds xs).Perm (base ++ both F ++ both red)) :
    (faces xs).Perm
      (labelsOf base ++ labelsOf (both y.saved) ++ labelsOf (both t.saved) ++
        exposedEnds xs t y.lost) := by
  apply List.perm_iff_count.mpr
  intro i
  have src := List.perm_iff_count.mp (face_inventory xs) i
  have perm (es fs : Edges) (p : es.Perm fs) :=
    List.perm_iff_count.mp (p.map (fun x : Int × Int => -x.1)) i
  have cur := perm _ _ (y.supply inv)
  have live := perm _ _ (t.inventory y.lost)
  have edge := List.perm_iff_count.mp (row_inventory t) i
  simp only [exposedEnds,missing,labelsOf,List.map_append,List.count_append] at *
  omega

theorem common_ends (t : Trim a) (y : Trim b) (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (p : (bonds xs).Perm (base ++ both F ++ both red))
    (q : (bonds ys).Perm (base ++ both E ++ both blue))
    (len : base.length + 2*N = 2*xs.length) :
    (exposedEnds xs t y.lost).Nodup ∧
    (exposedEnds xs t y.lost).Perm (exposedEnds ys y t.lost) ∧
    (exposedEnds xs t y.lost).length = 2*(N-t.saved.length-y.saved.length) := by
  have left := inventory t y p
  have right := inventory y t q
  refine ⟨(List.nodup_append.mp ((distinct_faces v).perm left)).2.1,?_,?_⟩
  · apply List.perm_iff_count.mpr
    intro z
    have := List.perm_iff_count.mp ((left.symm.trans (face_perm v u labels)).trans right) z
    simp only [List.count_append] at this
    omega
  · have := left.length_eq
    simp only [face_count,List.length_append,labelsOf,List.length_map,both_length] at this
    omega

end BurntLimit.Rate
