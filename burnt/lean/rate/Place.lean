import rate.SlotMap

/-!
Pack every chain of the routed walks. A surviving edge is either
a physical base edge or one of the selected common joins. Opening
a cycle and splitting a chain only delete joins.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

variable {xs ys : Word} {h i N A W : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {cols : Columns} {fired : List Nat}

variable {t : Trim a} {ls ds : Word} {more kept : Edges}

namespace Supports
variable {bs : Group} {out : Int → Int} {x y z : Int} {c : Bool} {r : Nat}

variable {hs : History} {gs : List Group}
    {d : t.Routing (connections (label ds) hs)}

theorem opening (split : gs.map List.flatten = d.paths ++ d.cycles) :
    (allEdges a.out false gs.flatten).Perm (cuts a t) := by
  have eq (b : Chain) : edges a.out false b = b.flatMap (openings a.out) := by
    change openings a.out b.flatten = _
    induction b with
    | nil => rfl
    | cons w b ih =>
      rw [List.flatten_cons,List.flatMap_cons,openings_cat,ih]
  have same : gs.flatten.flatten.Perm t.live := by
    rw [List.flatten_flatten,split]
    exact d.rows
  unfold allEdges cuts
  rw [show edges a.out false = (fun b => b.flatMap (openings a.out)) from funext eq]
  have flat (bs : Group) : bs.flatMap (fun b => b.flatMap (openings a.out)) =
      bs.flatten.flatMap (openings a.out) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons,ih,List.flatten_cons,List.flatMap_append]
  rw [flat]
  exact same.flatMap_right _

theorem included (split : gs.map List.flatten = d.paths ++ d.cycles)
    (short : ∀ b ∈ gs.flatten, b ≠ [] ∧ b.length ≤ 2*h ∧ b.flatten.length ≤ 2*h) :
    allEdges a.out true gs.flatten ⊆ contacts a t ++ both (connections (label ds) hs) := by
  have ne (b : Chain) (mb : b ∈ gs.flatten) : b.flatten ≠ [] := by
    have rows : b ⊆ t.live := by
      intro x m
      apply d.rows.subset
      rw [← split,← List.flatten_flatten]
      exact List.mem_flatten.mpr ⟨_,mb,m⟩
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ (short b mb).1
    obtain ⟨i,u⟩ := List.exists_mem_of_ne_nil _ (t.short x (rows m)).1
    exact List.ne_nil_of_mem (List.mem_flatten.mpr ⟨_,m,u⟩)
  obtain ⟨lost,p,_⟩ := skipped a.out d.live split (drop := []) (keep := gs.flatten)
    (List.Perm.refl _) ne
  have inv := (assembled a.out d.paths d.cycles).trans
    ((d.rows.flatMap_right _).append d.paired)
  exact (List.subset_append_left _ lost).trans (p.symm.trans inv).subset

theorem packed (display : Displayed xs t more base kept)
    (split : gs.map List.flatten = d.paths ++ d.cycles)
    (short : ∀ b ∈ gs.flatten, b ≠ [] ∧ b.length ≤ 2*h ∧ b.flatten.length ≤ 2*h) :
    Pack a.out gs.flatten (boundary display.pieces) (2*h) := by
  have p := ((opening split).map (fun e : Int × Int => -e.1))
  have sub : (stock a.out gs.flatten ++ missing xs t more).Perm (boundary display.pieces) := by
    rw [contents]
    exact (p.append_right _).trans display.cut
  exact ⟨(List.nodup_append.mp (sub.symm.nodup display.distinct)).1,
    (List.subset_append_left _ _).trans sub.subset,fun b m => (short b m).2.2⟩

def positioned (ls ds : Word) (j : Nat) := Pack.number ls (label ds j)

def survives (out : Int → Int) (ds : Word) (bs : Group) (e : Nat × Nat) :=
  decide ((-label ds e.1,label ds e.2) ∈ allEdges out true bs)

theorem base_edge (p : Graph t ls ds) {u v : Int} (m : (-u,v) ∈ cuts a t ++ contacts a t) :
    vertex ls v ∈ p.frame.base (vertex ls u) ∧ vertex ls u ∈ p.frame.base (vertex ls v) := by
  have inv : cuts a t ++ contacts a t = both (openCuts a.out t.live ++ t.saved) := by
    rw [both_append,openCuts_exact,Trim.saved,(made_all _ _).1]
    rfl
  have rev : (-v,u) ∈ cuts a t ++ contacts a t := by
    rw [inv] at m ⊢
    obtain ⟨⟨a,b⟩,mem,g⟩ := List.mem_flatMap.mp m
    refine List.mem_flatMap.mpr ⟨(a,b),mem,?_⟩
    simp [PhaseRows.both,bond] at g ⊢
    grind
  have left := p.realize m
  have right := p.realize rev
  rw [Int.neg_neg] at left right
  exact ⟨left,right⟩

noncomputable def place (g : Graph t ls ds) (p : Pack a.out bs ls r)
    (bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length)
    (op : allEdges a.out false bs ⊆ cuts a t)
    (ins : allEdges a.out true bs ⊆ contacts a t ++ both (connections (label ds) hs)) :
    p.model.Placement g.frame hs where
  position := positioned ls ds
  installed := hs.filter (survives a.out ds bs)
  accepted := List.filter_sublist.subset
  actual := by
    intro e m
    obtain ⟨h,live⟩ := List.mem_filter.mp m
    have same (i) (lt : i < ds.length) : p.model.item (positioned ls ds i) = g.frame.item i := by
      change vertex ls _ = Graph.site ls ds i
      rw [Graph.site,if_pos lt]
    exact ⟨same _ (bounds e h).1,same _ (bounds e h).2,
      p.mate_spec.mpr ⟨_,_,of_decide_eq_true live,rfl,rfl⟩⟩
  covers := by
    intro c u v m
    obtain ⟨x,y,h,rfl,rfl⟩ := p.mate_spec.mp m
    cases c with
    | false => exact .inl (base_edge g (List.mem_append_left _ (op h)))
    | true =>
      rcases List.mem_append.mp (ins h) with original|join
      · exact .inl (base_edge g (List.mem_append_right _ original))
      obtain ⟨e,mem,hit⟩ := List.mem_flatMap.mp join
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mem
      refine .inr ⟨rfl,z,List.mem_filter.mpr ⟨mz,?_⟩,?_⟩
      · simp [PhaseRows.both,bond] at hit
        apply decide_eq_true
        rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact h
        · exact flip_edge h
      · simp [PhaseRows.both,bond] at hit
        rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rfl
        · exact Nat.min_comm ..

end Supports

end BurntLimit.Rate
