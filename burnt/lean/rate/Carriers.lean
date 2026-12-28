import rate.Settlement
import rate.BandGroups

/-!
Derive the slots and the shared action of a subround from its physical
bands. Slots are indices in the canonical list of unoriented pieces.
The slot records use increasing column order, opposite to the display
order of each row.
-/
namespace BurntLimit.Rate.Register
open Centers.Projection Batching Tally Ledger Incidences Splices Payment Runs Runs.Receipt Boxes

variable {B : Book} {k j m n r : Nat} {H d : List Nat}

/-- Conditions on one feasible subset, independent of signed order. -/
structure Carriers (B : Book) (d : List Nat) : Prop where
  work : ∀ i ∈ B.pending d,
    BandCode.Working B.out (B.row i) (Tiles.order (B.data d) i B.arity)
  same : ∀ i ∈ B.pending d, ∀ j ∈ B.pending d,
    BandCode.pack (B.row i) (Tiles.order (B.data d) i B.arity) =
      BandCode.pack (B.row j) (Tiles.order (B.data d) j B.arity)
  disjoint : ((B.bands d (B.pending d)).map blockKey).Nodup
  whole : (B.bands d (B.pending d)).map blockKey ⊆ (B.pieces d).map blockKey

namespace Carriers

noncomputable def slot (B : Book) (d : List Nat) (i : Nat) : Tuple :=
  fun y => ((B.pieces d).map blockKey).idxOf (blockKey (B.data d i y).word)

private theorem lookup {w : Word} {ws : Chain} (m : w ∈ ws) : ws[ws.idxOf w]? = some w := by
  induction ws with
  | nil => contradiction
  | cons b ws ih =>
    by_cases h : b = w
    · simp [h]
    · simp [List.idxOf_cons,show (b == w) = false by simpa using h,
        ih ((List.mem_cons.mp m).resolve_left (Ne.symm h))]

theorem located (c : Carriers B d) (i : Nat) (mi : i ∈ B.pending d) (y : Nat) (hy : y < B.arity) :
    ∃ w, (B.pieces d)[slot B d i y]? = some w ∧ blockKey w = blockKey (B.data d i y).word := by
  have inside : (B.data d i y).word ∈ B.bands d (B.pending d) :=
    List.mem_flatMap.mpr ⟨i,mi,List.mem_map.mpr
      ⟨y,List.mem_reverse.mpr (List.mem_range.mpr hy),rfl⟩⟩
  have hit := lookup (c.whole (List.mem_map_of_mem inside))
  rw [List.getElem?_map] at hit
  exact Option.map_eq_some_iff.mp hit

private theorem indices (B : Book) (d xs : List Nat) :
    (((B.bands d xs).map blockKey).map ((B.pieces d).map blockKey).idxOf).Perm
      (ranks B.arity (slot B d) xs) := by
  induction xs with
  | nil => exact .nil
  | cons i xs ih =>
    simp only [Book.bands,bandWords,List.flatMap_cons,List.map_append,ranks] at ih ⊢
    apply List.Perm.append _ ih
    rw [List.map_map,List.map_map]
    exact (List.reverse_perm (List.range B.arity)).map (slot B d i)

theorem distinct (c : Carriers B d) :
    (ranks B.arity (slot B d) (B.pending d)).Nodup := by
  apply (indices B d (B.pending d)).nodup_iff.mp
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ c.disjoint
  intro u v mu mv ne eq
  have x := lookup (c.whole mu)
  have y := lookup (c.whole mv)
  rw [eq] at x
  exact ne (Option.some.inj (x.symm.trans y))

theorem common (c : Carriers B d) : ∃ action : Word, ∀ i ∈ B.pending d,
    ∃ q, Run B.out (B.row i) (display (Tiles.order (B.data d) i B.arity)) q ∧
      gaps q = action := by
  by_cases empty : B.pending d = []
  · exact ⟨[],fun _ mi => False.elim (by rw [empty] at mi; contradiction)⟩
  obtain ⟨_,_,a,ok⟩ := BandCode.Working.common
    (bands := fun i => Tiles.order (B.data d) i B.arity) empty c.work c.same
  exact ⟨a,fun i mi => (ok i mi).2⟩

def Names (B : Book) := ∀ i ∈ B.ids, (B.row i).length = B.width ∧
    ∃ h t, B.row i = h::t ∧ B.owner h = i

def Cuts (B : Book) := ∀ x ∈ B.ids, ∀ i ∈ B.row x, B.cutID (-B.out i) = i

theorem exhibit (ids : B.ids.Sublist (List.range k)) (named : Names B) (cut : Cuts B)
    (hosts : ∀ d, d.Sublist B.ids → B.Feasible j m d → Carriers B d) :
    Nonempty (B.Exhibit k j m) := by
  classical
  let act (d : List Nat) := if p : Carriers B d then p.common.choose else []
  refine ⟨⟨ids,slot B,act,named,cut,?_,fun d sub ok => (hosts d sub ok).located,
    fun d sub ok => (hosts d sub ok).distinct⟩⟩
  intro d sub ok i mi
  have c := hosts d sub ok
  simp only [act,dif_pos c]
  exact c.common.choose_spec i mi

/-- It suffices to check a single list of bands at each feasible processed
subset. The action, slots and all transitions are derived. -/
theorem presented (live : 0 < B.ids.length) (arity : B.arity = r)
    (order : Carry.Scheduled H B k) (bound : B.origin.length + B.ids.length ≤ n)
    (first : B.Fits [] B.origin) (named : Names B) (cut : Cuts B)
    (hosts : ∀ c ≤ B.ids.length, ∀ d, d.Sublist B.ids →
      B.Feasible (B.origin.length+c) (B.ids.length-c) d → Carriers B d) :
    Presented n k r H B := by
  refine ⟨live,arity,order,bound,first,?_⟩
  intro c hc
  exact exhibit ((List.sublist_append_right H B.ids).trans order) named cut (hosts c hc)

end Carriers
end BurntLimit.Rate.Register
