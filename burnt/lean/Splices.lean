import Programs
import Blocks

/-!
Directed bond accounting after splitting lists of rows into blocks.
A seam is the bond created by the first visit after a previous row.
Both orientations enter the account, even for coincident labels.
-/
namespace BurntLimit.Splices
open Centers.Projection Batching Ledger

abbrev Chain := List Word
abbrev Group := List Chain

variable (out : Int → Int)

def seam (a b : Word) : Edges :=
  match a.getLast?, b.head? with
  | some x, some y => bond (out x) (-out (-y))
  | _, _ => []

theorem seam_le (a b : Word) : (seam out a b).length ≤ 2 := by
  unfold seam
  split <;> simp [bond]

theorem seam_size {a b : Word} (ha : a ≠ []) (hb : b ≠ []) :
    (seam out a b).length = 2 := by
  rw [seam,List.getLast?_eq_some_getLast ha,List.head?_eq_some_head hb]
  rfl

theorem join_size (x : Int) (a : Word) : (joins out x a).length = 2*a.length := by
  induction a generalizing x with
  | nil => rfl
  | cons i a ih =>
    rw [joins,List.length_append,ih]
    simp [bond]
    omega

theorem inside_size (a : Word) :
    (internal out a).length = 2*(a.length-1) := by
  cases a with
  | nil => rfl
  | cons x a => exact join_size out _ _

theorem opened_size (a : Word) : (openings out a).length = 2*a.length := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [openings,List.flatMap_cons,List.length_append]
    unfold openings at ih
    rw [ih]
    simp [bond]
    omega

theorem glue (a b : Word) : internal out (a ++ b) =
    internal out a ++ seam out a b ++ internal out b := by
  induction a with
  | nil => cases b <;> simp [internal,seam]
  | cons x a ih =>
    cases a with
    | nil =>
      cases b <;> simp [seam,internal,joins]
    | cons y a =>
      have e : seam out (x :: y :: a) b = seam out (y :: a) b := by
        simp [seam,List.getLast?_cons]
      rw [e]
      simp only [List.cons_append,internal,joins,Int.neg_neg] at ih ⊢
      rw [ih]
      simp only [List.append_assoc]

def bridges : Chain → Edges
  | [] => []
  | v::vs => seam out v vs.flatten ++ bridges vs

def wrap (c : Chain) := seam out c.flatten c.flatten

def wires (paths cycles : Group) :=
  (paths ++ cycles).flatMap (bridges out) ++ cycles.flatMap (wrap out)

def built (bs : Group) := bs.flatMap (fun b => internal out b.flatten)

def circuit (paths cycles : Group) :=
  built out (paths ++ cycles) ++ cycles.flatMap (wrap out)

theorem roll (c : Chain) : (internal out c.flatten).Perm
    (c.flatMap (internal out) ++ bridges out c) := by
  induction c with
  | nil => exact .refl _
  | cons v c ih =>
    rw [List.flatten_cons,glue,List.flatMap_cons,bridges]
    apply List.perm_iff_count.mpr
    intro x
    have e := List.perm_iff_count.mp ih x
    simp only [List.count_append] at e ⊢
    omega

theorem roll_all (bs : Group) :
    (built out bs).Perm (bs.flatten.flatMap (internal out) ++ bs.flatMap (bridges out)) := by
  induction bs with
  | nil => exact .refl _
  | cons b bs ih =>
    unfold built at ih ⊢
    rw [List.flatMap_cons,List.flatten_cons,List.flatMap_append,List.flatMap_cons]
    apply List.perm_iff_count.mpr
    intro x
    have a := List.perm_iff_count.mp (roll out b) x
    have c := List.perm_iff_count.mp ih x
    simp only [List.count_append] at a c ⊢
    omega

theorem assembled (paths cycles : Group) : (circuit out paths cycles).Perm
    ((paths ++ cycles).flatten.flatMap (internal out) ++ wires out paths cycles) := by
  rw [circuit,wires,← List.append_assoc]
  exact (roll_all out _).append_right _

theorem built_size (bs : Group) (live : ∀ b ∈ bs, b.flatten ≠ []) :
    (built out bs).length + 2*bs.length = 2*bs.flatten.flatten.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have len := List.length_pos_iff.mpr (live b (.head _))
    specialize ih (fun x m => live x (.tail _ m))
    unfold built at ih ⊢
    rw [List.flatMap_cons,List.length_append,inside_size,List.length_cons,
      List.flatten_cons,List.flatten_append,List.length_append]
    omega

theorem open_size (ps cs : Group) (live : ∀ b ∈ ps ++ cs, b.flatten ≠ []) :
    (circuit out ps cs).length + 2*ps.length = 2*(ps ++ cs).flatten.flatten.length := by
  have count (xs : Group) (h : ∀ b ∈ xs, b.flatten ≠ []) :
      (xs.flatMap (wrap out)).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      specialize ih (fun b m => h b (.tail _ m))
      have v := h x (.head _)
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,wrap,seam_size out v v]
      omega
  have sized := built_size out _ live
  rw [List.length_append] at sized
  rw [circuit,List.length_append,count cs (fun _ m => live _ (List.mem_append_right _ m))]
  omega

def Walk (src dst : Word) (v packets : Nat) (cuts made : Edges) : Prop :=
  ∃ (t : Nat) (damage extra : Edges), Path src dst (v+t) ∧ t ≤ 2*packets ∧
    damage.length ≤ 4*packets ∧
    (bonds dst ++ cuts ++ damage).Perm (bonds src ++ made ++ extra)

private theorem pieces (gs : List Group) :
    ∃ lost, (built out (gs.map List.flatten)).Perm (built out gs.flatten ++ lost) := by
  induction gs with
  | nil => exact ⟨[],.refl _⟩
  | cons g gs ih =>
    obtain ⟨l,e⟩ := ih
    refine ⟨bridges out (g.map List.flatten) ++ l,?_⟩
    have first := roll out (g.map List.flatten)
    rw [← List.flatten_flatten,List.flatMap_map] at first
    change (internal out g.flatten.flatten).Perm (built out g ++ _) at first
    unfold built at e first ⊢
    rw [List.map_cons,List.flatMap_cons,List.flatten_cons,List.flatMap_append]
    apply List.perm_iff_count.mpr
    intro x
    have a := List.perm_iff_count.mp first x
    have b := List.perm_iff_count.mp e x
    simp only [List.count_append] at a b ⊢
    omega

/-- Count actual missing directed bonds, opening cycles and dropping
blocks independently. Each cut between blocks costs at most one bond.
The exact identity also credits the original open paths. -/
theorem skipped {ps cs drop keep : Group} {gs : List Group}
    (live : ∀ b ∈ ps ++ cs, b.flatten ≠ [])
    (split : gs.map List.flatten = ps ++ cs)
    (part : (drop ++ keep).Perm gs.flatten)
    (nonempty : ∀ c ∈ keep, c.flatten ≠ []) :
    ∃ lost, (circuit out ps cs).Perm (built out keep ++ lost) ∧
      lost.length + 2*ps.length = 2*keep.length + 2*drop.flatten.flatten.length := by
  obtain ⟨l,e⟩ := pieces out gs
  rw [split] at e
  have sub : (built out gs.flatten).Perm (built out keep ++ built out drop) := by
    unfold built
    have p := (part.symm.trans List.perm_append_comm).flatMap_right
      (fun b => internal out b.flatten)
    rw [List.flatMap_append] at p
    exact p
  let lost := built out drop ++ l ++ cs.flatMap (wrap out)
  have account : (circuit out ps cs).Perm (built out keep ++ lost) := by
    simpa only [circuit,lost,List.append_assoc] using
      (e.trans (sub.append_right l)).append_right (cs.flatMap (wrap out))
  refine ⟨lost,account,?_⟩
  have a := account.length_eq
  rw [List.length_append] at a
  have b := open_size out ps cs live
  have c := built_size out keep nonempty
  have d := part.flatten.flatten.length_eq
  rw [List.flatten_append,List.flatten_append,List.length_append,
    List.flatten_flatten (L := gs),split] at d
  omega

namespace Walk
variable {src mid dst : Word} {v p w q : Nat} {cuts made cuts' made' : Edges}

theorem trans (first : Walk src mid v p cuts made) (second : Walk mid dst w q cuts' made') :
    Walk src dst (v+w) (p+q) (cuts ++ cuts') (made ++ made') := by
  obtain ⟨i,di,ei,l,c,d,a⟩ := first
  obtain ⟨j,dj,ej,r,e,f,b⟩ := second
  refine ⟨i+j,di++dj,ei++ej,?_,by omega,by rw [List.length_append]; omega,?_⟩
  · rw [show v+w+(i+j) = v+i+(w+j) by omega]
    exact l.trans r
  · apply List.perm_iff_count.mpr
    intro x
    have m := List.perm_iff_count.mp a x
    have n := List.perm_iff_count.mp b x
    simp only [List.count_append] at m n ⊢
    omega

theorem ofProgram {u : List Word} (play : Program u v p cuts made) (see : Visible u src) :
    ∃ dst, Walk src dst v p cuts made := by
  obtain ⟨dst,t,d,e,path,c,l,a⟩ := play.execute see
  exact ⟨dst,t,d,e,path,c,by omega,a⟩

theorem setup {us vs : List (List Word)} (showing : Visible us.flatten src)
    (perm : (us.map key).Perm (vs.map key)) :
    ∃ mid, Walk src mid 0 vs.length [] [] ∧ Visible vs.flatten mid := by
  obtain ⟨mid,i,path,size,see⟩ := prepare showing perm
  obtain ⟨d,e,l,c,h⟩ := bond_loss path
  exact ⟨mid,⟨i,d,e,by simpa using path,size,by omega,by simpa using h⟩,see⟩

theorem pay {wanted missed : Edges} (path : Walk src dst v p cuts made)
    (s : Supplies src cuts made wanted missed) :
    ∃ i d e, Path src dst i ∧ i ≤ v + 2*p ∧ d.length ≤ missed.length + 4*p ∧
      (bonds dst ++ d).Perm (wanted ++ e) := by
  obtain ⟨t,d,e,run,c,l,h⟩ := path
  obtain ⟨spare,s⟩ := s
  refine ⟨_,d++missed,e++spare,run,by omega,by rw [List.length_append]; omega,?_⟩
  apply List.perm_iff_count.mpr
  intro x
  have a := List.perm_iff_count.mp h x
  have b := List.perm_iff_count.mp s x
  simp only [List.count_append] at a b ⊢
  omega

end Walk

end BurntLimit.Splices
