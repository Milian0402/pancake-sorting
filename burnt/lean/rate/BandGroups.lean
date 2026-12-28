import rate.BandAction

/-!
Derive distinct unsigned visit names, lengths and type bounds on
the retained physical blocks. The geometric witness per block only
supplies a marked, flanked and playable list of bands.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Supports
namespace Schedule
variable {xs ys : Word} {h i j N : Nat} {red blue E F base more kept : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {x : Trim a} {y : Trim b} {ds la lb : Word}
    {hs : History} {c : Int → Nat} {gs : List Group}
    {l : Displayed xs x more base kept} {g : Graph x (boundary l.pieces) ds}
    {bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length}
    {d : x.Routing (connections (label ds) hs)}

open BandCode
namespace Sheet
variable (s : Sheet l g bounds d c)

abbrev Row := Chain × Nat

def visit (z : Row) := z.1.flatten

private theorem fresh {out : Int → Int} {row : Word}
    (nd : (labelsOf (openings out row)).Nodup) : (row.map Int.natAbs).Nodup := by
  induction row with
  | nil => exact .nil
  | cons x xs ih =>
    rw [openings,List.flatMap_cons,labelsOf,List.map_append] at nd
    obtain ⟨_,tail,apart⟩ := List.nodup_append.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail⟩
    intro m
    obtain ⟨y,mem,eq⟩ := List.mem_map.mp m
    have old : (out y,-out (-y)) ∈ openings out xs :=
      List.mem_flatMap.mpr ⟨y,mem,.head _⟩
    have other : -out y ∈ labelsOf (openings out xs) := List.mem_map.mpr ⟨_,old,rfl⟩
    apply apart (-out y) _ _ other rfl
    rcases Int.natAbs_eq_natAbs_iff.mp eq with rfl|rfl <;> simp [bond]

theorem data {z : Row} (m : z ∈ s.retained) :
    (visit z).length ≤ 2*h ∧ visit z ≠ [] ∧ ((visit z).map Int.natAbs).Nodup ∧
    s.color z.2 < refinedClasses h := by
  obtain ⟨b,i⟩ := z
  have mi := List.mem_zipIdx (List.mem_filter.mp m).1
  simp only [Nat.zero_add,Nat.sub_zero] at mi
  have mb : b ∈ s.groups.flatten := mi.2.2.symm ▸ List.getElem_mem mi.2.1
  obtain ⟨live,_,len⟩ := s.short _ mb
  have clean := (List.pairwise_flatMap.mp (packed l s.split s.short).clean).1 b mb
  refine ⟨len,?_,fresh clean,s.cap i mi.2.1⟩
  obtain ⟨w,mw⟩ := List.exists_mem_of_ne_nil _ live
  have member : w ∈ (d.paths ++ d.cycles).flatten := by
    rw [← s.split,← List.flatten_flatten]
    exact List.mem_flatten.mpr ⟨_,mb,mw⟩
  obtain ⟨u,mu⟩ := List.exists_mem_of_ne_nil _ (x.short w (d.rows.subset member)).1
  exact List.ne_nil_of_mem (List.mem_flatten.mpr ⟨w,mw,mu⟩ : u ∈ b.flatten)

structure Display (s : Sheet l g bounds d c) where
  bands : Row → List Band
  active : ∀ z ∈ s.retained, marked (bands z)
  safe : ∀ z ∈ s.retained, Flanked a.out (display (bands z))
  ready : ∀ z ∈ s.retained, Plays (visit z) (marks (display (bands z)))

namespace Display
variable {s : Sheet l g bounds d c} (p : Display s)

def tag (z : Row) : BandType := ⟨s.color z.2,pack (visit z) (p.bands z)⟩

theorem work (z : Row) (m : z ∈ s.retained) : Working a.out (visit z) (p.bands z) :=
  ⟨(s.data m).2.1,(s.data m).2.2.1,p.active z m,p.safe z m,p.ready z m⟩

theorem typed (z : Row) (m : z ∈ s.retained) :
    ValidType h (p.tag z) ∧ (p.tag z).cls = s.color z.2 ∧
      (p.tag z).entries.length = z.1.flatten.length :=
  ⟨(p.work z m).valid (s.data m).2.2.2 (s.data m).1,rfl,(p.work z m).size⟩

def groups := byType p.tag s.retained

structure Uniform (p : Display s) (rows : List Row) : Prop where
  live : rows ≠ []
  used : rows ⊆ s.retained
  same : ∀ i ∈ rows, ∀ j ∈ rows, p.tag i = p.tag j

theorem uniform {rows : List Row} (m : rows ∈ p.groups) : p.Uniform rows := by
  obtain ⟨t,mt,eq⟩ := List.mem_map.mp m
  subst rows
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp (groupTypes_mem.mp mt)
  exact ⟨List.ne_nil_of_mem (List.mem_filter.mpr ⟨mz,by simp⟩),List.filter_sublist.subset,
    fun _ mi _ mj => (beq_iff_eq.mp (List.mem_filter.mp mi).2).trans
      (beq_iff_eq.mp (List.mem_filter.mp mj).2).symm⟩

theorem shared {rows : List Row} (m : rows ∈ p.groups) :
    ∃ r : Nat, 0 < r ∧ r ≤ 2*h ∧ ∃ action : Word, ∀ z ∈ rows,
      (p.bands z).length = r ∧ ∃ q, Run a.out (visit z) (display (p.bands z)) q ∧
        gaps q = action := by
  have U := p.uniform m
  obtain ⟨r,hp,action,t⟩ := Working.common U.live
    (fun z mz => p.work z (U.used mz))
    (fun i mi j mj => congrArg BandType.entries (U.same _ mi _ mj))
  obtain ⟨z,mz⟩ := List.exists_mem_of_ne_nil _ U.live
  have le := (p.work z (U.used mz)).bands.2
  rw [(t _ mz).1] at le
  exact ⟨r,hp,Nat.le_trans le (s.data (U.used mz)).1,action,t⟩

theorem sizes (hh : 4 ≤ h) :
    p.groups.length ≤ groupLimit h ∧ p.groups.flatten.Perm s.retained ∧
    p.groups.map List.length = groupCounts (s.retained.map p.tag) := by
  have bounded : ∀ t ∈ s.retained.map p.tag, ValidType h t := by
    intro t mt
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp mt
    exact (p.typed z m).1
  have eq := byType_counts p.tag s.retained
  have cap := (groupCounts_size hh bounded).1
  rw [← eq,List.length_map] at cap
  exact ⟨cap,byType_perm _ _,eq⟩

end Display

end Sheet
end Schedule
end BurntLimit.Rate
