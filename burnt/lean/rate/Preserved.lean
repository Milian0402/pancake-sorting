import rate.Carriers
import rate.Identifiers

/-!
While other rows in a subround are being processed, a pending row
retains each of its original whole pieces, up to orientation. This
uses the actual cuts, the contact ledger and the disjoint pieces at
the start. It does not require checking every intermediate order.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Runs Boxes
namespace Register
variable {ids done : List Nat} {ps qs : Chain} {fixed : Edges}
    {out : Int → Int} {row : Nat → Word} {words : Nat → Chain} {i j : Nat}
    {u w : Word} {r : Nat} {data : Tiles.Data}

private theorem separate {α β : Type} {l : List α} {f : α → List β}
    (nd : (l.flatMap f).Nodup) {x y : α} (mx : x ∈ l) (my : y ∈ l)
    {z : β} (zx : z ∈ f x) (zy : z ∈ f y) : x = y := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp mx with rfl|u <;> rcases List.mem_cons.mp my with rfl|v
    · rfl
    · exact (nd.2.2 z zx z (List.mem_flatMap.mpr ⟨_,v,zy⟩) rfl).elim
    · exact (nd.2.2 z zy z (List.mem_flatMap.mpr ⟨_,u,zx⟩) rfl).elim
    exact ih nd.2.1 u v

private theorem flipKey (same : blockKey u = blockKey w) :
    (bonds u).Perm (bonds w) := by
  rcases blockKey_eq.mp same with rfl|rfl
  · exact .refl _
  · simp only [bonds,flip_flip];exact List.perm_append_comm

def remainingIds (ids done : List Nat) := ids.filter (fun i => decide (i ∉ done))

structure Players (ps : Chain) (fixed : Edges) (ids : List Nat)
    (out : Int → Int) (row : Nat → Word) (words : Nat → Chain) : Prop where
  start : Scan.Pieces ps
  stock : (ps.flatMap bonds).Perm (fixed ++ (ids.map row).flatMap (openings out))
  rows : ∀ i ∈ ids, row i ≠ []
  separate : ((ids.flatMap words).map blockKey).Nodup
  whole : (ids.flatMap words).map blockKey ⊆ ps.map blockKey
  covers : ∀ i ∈ ids, openings out (row i) ⊆ (words i).flatMap bonds

namespace Players
variable (p : Players ps fixed ids out row words)
include p

theorem protected_cut (m : i ∈ ids) (key : blockKey w ∈ (words i).map blockKey)
    (old : w ∈ ps) {e : Int × Int} (hit : e ∈ bonds w)
    (n : j ∈ ids) (cut : e ∈ openings out (row j)) : i = j := by
  obtain ⟨v,mv,bond⟩ := List.mem_flatMap.mp (p.covers j n cut)
  have glob : blockKey v ∈ (ids.flatMap words).map blockKey :=
    List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_,n,mv⟩)
  obtain ⟨z,mz,eq⟩ := List.mem_map.mp (p.whole glob)
  have nd := (List.nodup_append.mp ((boundary_perm ps).nodup (distinct_faces p.start.valid))).1
  have clean : (ps.flatMap bonds).Nodup := nd.of_map _ (fun a b ne eq => ne (by rw [eq]))
  have same := Register.separate clean old mz hit ((flipKey eq).symm.subset bond)
  subst z
  have d := p.separate
  rw [List.map_flatMap] at d
  exact Register.separate d m n key (List.mem_map.mpr ⟨_,mv,eq.symm⟩)

theorem survives (sub : done.Sublist ids) (final : Scan.Pieces qs)
    (names : (qs.flatten.map Int.natAbs).Perm (ps.flatten.map Int.natAbs))
    (end' : (qs.flatMap bonds).Perm (fixed ++ (done.map row).flatMap (internal out) ++
      ((remainingIds ids done).map row).flatMap (openings out))) :
    ((remainingIds ids done).flatMap words).map blockKey ⊆ qs.map blockKey := by
  have within : remainingIds ids done ⊆ ids := List.filter_sublist.subset
  have old {j} (m : j ∈ ids) {e} (me : e ∈ openings out (row j)) : e ∈ ps.flatMap bonds :=
    p.stock.symm.subset (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem m,me⟩))
  have sublabels : labelsOf (qs.flatMap bonds) ⊆ labelsOf (ps.flatMap bonds) := by
    intro x h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    rcases List.mem_append.mp (end'.subset he) with first|last
    · rcases List.mem_append.mp first with f|created
      · exact List.mem_map_of_mem (p.stock.symm.subset (List.mem_append_left _ f))
      obtain ⟨w,mw,m⟩ := List.mem_flatMap.mp created
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mw
      have slot := (row_ports out _ (p.rows j (sub.subset mj))).symm.subset
        (List.mem_append_left _ (List.mem_map_of_mem m))
      obtain ⟨z,mz,eq⟩ := List.mem_map.mp slot
      exact List.mem_map.mpr ⟨_,old (sub.subset mj) mz,eq⟩
    obtain ⟨w,mw,m⟩ := List.mem_flatMap.mp last
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mw
    exact List.mem_map_of_mem (old (within mj) m)
  intro x mx
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mx
  obtain ⟨i,mi,v⟩ := List.mem_flatMap.mp mw
  have found := p.whole (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_,within mi,v⟩))
  obtain ⟨z,mz,eq⟩ := List.mem_map.mp found
  rw [← eq]
  apply intact p.start final names.symm sublabels mz
  intro e me
  apply end'.symm.subset
  rcases List.mem_append.mp (p.stock.subset (List.mem_flatMap.mpr ⟨_,mz,me⟩)) with m|m
  · exact List.mem_append_left _ (List.mem_append_left _ m)
  obtain ⟨u,mu,h⟩ := List.mem_flatMap.mp m
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mu
  obtain rfl := p.protected_cut (within mi) (List.mem_map.mpr ⟨_,v,eq.symm⟩) mz me mj h
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem mi,h⟩)

end Players

end Register
end BurntLimit.Rate
