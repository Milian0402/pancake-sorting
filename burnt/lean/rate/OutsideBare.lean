import rate.BlockPlay

/-!
Between two openings of the current block a reference piece travels
only on the contracted pieces and the edges of earlier or later
classes. Crossing an opening of this block restarts such a path at
the other end of the same original row.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Supports

namespace Schedule
variable {xs : Word} {h : Nat} {red E base more kept : Edges}
    {a : Roster red E h} {x : Trim a} {ds : Word}
    {hs : History} {c : Int → Nat}
    {l : Displayed xs x more base kept} {g : Graph x (boundary l.pieces) ds}
    {bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length}
    {d : x.Routing (connections (label ds) hs)}

namespace Sheet.Display
variable {s : Sheet l g bounds d c} {y : Row} {i j : Int}

theorem slot_of_row (m : y ∈ s.retained) {u : Word} (mu : u ∈ y.1)
    (hit : i ∈ labelsOf (openings a.out u)) : i ∈ boundary l.pieces := by
  obtain ⟨hi,_,eq⟩ := index_of_row m
  apply supported s hi
  rw [eq]
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp hit
  apply List.mem_map_of_mem
  obtain ⟨z,mz,p⟩ := List.mem_flatMap.mp me
  exact List.mem_flatMap.mpr ⟨z,List.mem_flatten.mpr ⟨u,mu,mz⟩,p⟩

theorem bare_edge (hit : (-i,j) ∈ bare s y) :
    (-i,j) ∈ base ++ both kept ∨
    (∃ n, ∃ hn : n < s.blocks.length, s.skip n = false ∧ s.color n ≠ s.color y.2 ∧
      (-i,j) ∈ Supports.edges a.out (decide (s.color n < s.color y.2)) s.blocks[n]) ∨
    ∃ v ∈ y.1, (-i,j) ∈ openings a.out v ∧ i ∈ labelsOf (openings a.out v) ∧ j ∈ labelsOf (openings a.out v) := by
  rcases List.mem_append.mp hit with prev|opening
  · rcases List.mem_append.mp prev with early|late
    · rcases List.mem_append.mp early with old|joined
      · exact .inl old
      obtain ⟨w,mw,e⟩ := List.mem_flatMap.mp joined
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mw
      obtain ⟨use,lt⟩ := List.mem_filter.mp mz
      obtain ⟨hn,live,eq⟩ := index_of_row use
      exact .inr (.inl ⟨_,hn,live,Nat.ne_of_lt (of_decide_eq_true lt),
        by rw [eq,lt]; exact e⟩)
    obtain ⟨w,mw,e⟩ := List.mem_flatMap.mp late
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mw
    obtain ⟨use,gt⟩ := List.mem_filter.mp mz
    obtain ⟨hn,live,eq⟩ := index_of_row use
    have le := of_decide_eq_true gt
    exact .inr (.inl ⟨_,hn,live,(Nat.ne_of_lt le).symm,
      by rw [eq,decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt le))];exact e⟩)
  obtain ⟨z,mz,e⟩ := List.mem_flatMap.mp opening
  obtain ⟨v,mv,vz⟩ := List.mem_flatten.mp mz
  have cut : (-i,j) ∈ openings a.out v := List.mem_flatMap.mpr ⟨z,vz,e⟩
  have one : (-i,j) ∈ Supports.edges a.out false [v] := by
    simpa [Supports.edges] using cut
  have both := Supports.present one
  exact .inr (.inr ⟨v,mv,cut,by simpa [slotsOf] using both⟩)

theorem Reference.original {ps : Chain} (ref : Reference s y ps) : Scan.Pieces l.pieces := by
  refine ⟨?_,l.nonempty⟩
  rw [l.flatten]
  refine ⟨ref.2.1.nodup ref.1.valid.1,?_⟩
  intro hit
  obtain ⟨z,mz,e⟩ := List.mem_map.mp (ref.2.1.symm.subset (List.mem_map_of_mem hit))
  exact ref.1.valid.2 ((show z = 0 by omega) ▸ mz)

theorem separate_rows (m : y ∈ s.retained) {ps : Chain} (ref : Reference s y ps)
    (isolate : ∀ u ∈ y.1, ∀ v ∈ y.1, ∀ j ∈ labelsOf (openings a.out u),
      ∀ k ∈ labelsOf (openings a.out v),
      Outside a.out (boundary l.pieces) s.blocks s.color s.skip (s.color y.2)
        (vertex (boundary l.pieces) j) (vertex (boundary l.pieces) k) → u = v) :
    ∀ u ∈ y.1, ∀ v ∈ y.1, ∀ j ∈ labelsOf (openings a.out u),
      ∀ k ∈ labelsOf (openings a.out v), ∀ w ∈ ps,
        j.natAbs ∈ w.map Int.natAbs → k.natAbs ∈ w.map Int.natAbs → u = v := by
  obtain ⟨node,vertexAt,contract⟩ := Mounting.contracted (ref.original)
  intro u mu v mv j mj k mk w mw wj wk
  let P (i : Nat) := ∃ x ∈ labelsOf (openings a.out u),
    Outside a.out (boundary l.pieces) s.blocks s.color s.skip (s.color y.2)
      (node i) (vertex (boundary l.pieces) x)
  have step (a' b : Int) (edge : (a',b) ∈ ps.flatMap bonds) (here : P a'.natAbs) : P b.natAbs := by
    obtain ⟨e,me,bond⟩ := List.mem_flatMap.mp edge
    have back : (-b,-a') ∈ bare s y :=
      ref.2.2.subset (List.mem_flatMap.mpr ⟨_,me,Fragments.swap bond⟩)
    rcases bare_edge back with inner|⟨n,lt,alive,other,contact⟩|⟨t,mt,_,left,right⟩
    · have eq := contract _ _ (l.inner.symm.subset inner)
      simp only [Int.natAbs_neg] at eq
      unfold P
      rw [eq]
      exact here
    · obtain ⟨left,right⟩ := Supports.present contact
      obtain ⟨x,mx,path⟩ := here
      have eq := vertexAt _ (supported s lt right)
      rw [Int.natAbs_neg] at eq
      rw [eq] at path
      exact ⟨x,mx,by rw [vertexAt _ (supported s lt left)];exact .step lt alive other contact path⟩
    · obtain ⟨x,mx,path⟩ := here
      have eq := vertexAt _ (slot_of_row m mt right)
      rw [Int.natAbs_neg] at eq
      rw [eq] at path
      have same := isolate t mt u mu _ right _ mx path
      subst t
      exact ⟨_,left,by rw [vertexAt _ (slot_of_row m mt left)];exact .same _⟩
  have first : P j.natAbs := ⟨_,mj,by rw [vertexAt _ (slot_of_row m mu mj)];exact .same _⟩
  obtain ⟨i,mi,path⟩ := Mounting.spread ref.1 step mw wj wk first
  rw [vertexAt _ (slot_of_row m mv mk)] at path
  exact (isolate v mv u mu _ mk _ mi path).symm

end Sheet.Display
end Schedule
end BurntLimit.Rate
