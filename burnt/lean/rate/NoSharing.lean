import rate.Contracted
import rate.ReachClass

/-! An active row cannot meet a different retained row of its
own color on a current physical piece. -/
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

open BandCode Runs
namespace Sheet.Display
variable {s : Sheet l g bounds d c} {p : Display s}
    {fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst)}
    {rows : List Row} {done todo : List (List Row)} {q : Point} {bnd : Nat}
    (z : Checkpoint p fixed done (rows::todo) q bnd)
open Register Freezing Clocks

open Mounting
variable {r : Nat} {code : List BandEntry}

variable {y u : Row}

theorem index_of_row (m : y ∈ s.retained) :
    ∃ hi : y.2 < s.blocks.length, s.skip y.2 = false ∧ s.blocks[y.2] = y.1 := by
  obtain ⟨index,kept⟩ := List.mem_filter.mp m
  have pos := List.mem_zipIdx index
  simp only [Nat.zero_add,Nat.sub_zero] at pos
  exact ⟨pos.2.1,by simpa using kept,pos.2.2.symm⟩

include z in
theorem at_class : p.Uniform rows := by
  apply p.uniform
  rw [z.split]
  exact List.mem_append_right _ (.head _)

theorem same_block (my : y ∈ rows) (mu : u ∈ s.retained)
    (same : s.color u.2 = s.color y.2)
    {w : Word} (mw : w ∈ z.pieces)
    {j k : Int} (sj : j ∈ slotsOf a.out y.1) (sk : k ∈ slotsOf a.out u.1)
    (wj : j.natAbs ∈ w.map Int.natAbs) (wk : k.natAbs ∈ w.map Int.natAbs) : y = u := by
  have U := at_class z
  obtain ⟨hi,_,iy⟩ := index_of_row (U.used my)
  obtain ⟨hj,live,iu⟩ := index_of_row mu
  have old : Scan.Pieces l.pieces := by
    refine ⟨?_,l.nonempty⟩
    rw [l.flatten,← s.layout.source]
    exact fixed.start.valid
  obtain ⟨node,vertexAt,contract⟩ := Mounting.contracted old
  let P (k : Nat) := ∃ x ∈ slotsOf a.out s.blocks[y.2],
    Outside a.out (boundary l.pieces) s.blocks s.color s.skip (s.color y.2)
      (node k) (vertex (boundary l.pieces) x)
  have step (a' b : Int) (edge : (a',b) ∈ z.pieces.flatMap bonds) (here : P a'.natAbs) : P b.natAbs := by
    obtain ⟨v,mv,bond⟩ := List.mem_flatMap.mp edge
    by_cases inner : (-b,-a') ∈ base ++ both kept
    · have eq := contract _ _ (l.inner.symm.subset inner)
      simp only [Int.natAbs_neg] at eq
      unfold P
      rw [eq]
      exact here
    obtain ⟨i,lt,alive,left,right,whereAt⟩ := edge_class z my
      (List.mem_flatMap.mpr ⟨_,mv,Fragments.swap bond⟩) inner
    obtain ⟨x,mx,path⟩ := here
    have eq := vertexAt _ (supported s lt right)
    rw [Int.natAbs_neg] at eq
    rw [eq] at path
    unfold P
    rw [vertexAt _ (supported s lt left)]
    by_cases same : s.color i = s.color y.2
    · have hit := s.apart lt hi same alive right mx (by rw [same];exact path)
      subst i
      exact ⟨_,left,.same _⟩
    exact ⟨_,mx,.step lt alive same (whereAt.resolve_left same) path⟩
  have left : j ∈ slotsOf a.out s.blocks[y.2] := iy.symm ▸ sj
  have right : k ∈ slotsOf a.out s.blocks[u.2] := iu.symm ▸ sk
  have atLeft : P j.natAbs := ⟨_,left,by rw [vertexAt _ (supported s hi left)];exact .same _⟩
  obtain ⟨v,mv,path⟩ := spread z.real step mw wj wk atLeft
  rw [vertexAt _ (supported s hj right)] at path
  have hit := s.apart hj hi same live right mv (by rw [same];exact path)
  exact Prod.ext (by grind) hit.symm

theorem no_sharing (my : y ∈ rows) (mu : u ∈ rows)
    {w : Word} (mw : w ∈ z.pieces)
    {j k : Int} (sj : j ∈ slotsOf a.out y.1) (sk : k ∈ slotsOf a.out u.1)
    (wj : j.natAbs ∈ w.map Int.natAbs) (wk : k.natAbs ∈ w.map Int.natAbs) : y = u := by
  have U := at_class z
  exact same_block z my (U.used mu) (congrArg BandType.cls (U.same _ mu _ my)) mw sj sk wj wk

end Sheet.Display
end Schedule
end BurntLimit.Rate
