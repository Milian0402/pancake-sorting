import rate.Unjoined
import rate.MiddlePath
import rate.Components
import rate.RefineTime

/-! Reduce all link tests to the original timed rosters, without the common joins. -/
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

variable {y : Row} {u : Word} {τ : Word → Nat}
    (times : ∀ i, ∀ hi : i < s.blocks.length, ∀ w ∈ s.blocks[i], τ w = s.color i)

include times in
theorem project_plain (old : Scan.Pieces l.pieces) {t m n : Nat} (path : Plain s t m n)
    (P : Nat → Prop)
    (step : ∀ i j, EdgeAt (base ++ both kept) a.out x.live τ t (i,j) → (P i.natAbs ↔ P j.natAbs)) :
    ∀ i ∈ boundary l.pieces, vertex (boundary l.pieces) i = m →
      ∀ j ∈ boundary l.pieces, vertex (boundary l.pieces) j = n → P i.natAbs → P j.natAbs := by
  have within : ∀ i j, (i,j) ∈ l.pieces.flatMap bonds → P i.natAbs → P j.natAbs :=
    fun i j e => (step i j (.inl (l.inner.subset e))).mp
  have all : s.blocks.flatten.Perm x.live := by
    rw [Sheet.blocks,List.flatten_flatten,s.split]
    exact d.rows
  induction path with
  | same =>
    intro i mi hi j mj hj
    exact descend old P within mi mj (hi.trans hj.symm)
  | @step r z w k hr _ other edge oldEdge _ ih =>
    intro i mi hi j mj hj start
    obtain ⟨left,right⟩ := present edge
    have e : EdgeAt (base ++ both kept) a.out x.live τ t (-z,w) := by
      right
      by_cases lt : s.color r < t
      · obtain ⟨v,mv,made⟩ := oldEdge lt
        exact ⟨v,all.subset (List.mem_flatten.mpr ⟨_,List.getElem_mem hr,mv⟩),
          .inl ⟨by rw [times _ hr _ mv];exact lt,made⟩⟩
      rw [decide_eq_false lt] at edge
      change (-z,w) ∈ openings a.out s.blocks[r].flatten at edge
      obtain ⟨a,ma,made⟩ := List.mem_flatMap.mp edge
      obtain ⟨v,mv,va⟩ := List.mem_flatten.mp ma
      exact ⟨v,all.subset (List.mem_flatten.mpr ⟨_,List.getElem_mem hr,mv⟩),
        .inr ⟨by rw [times _ hr _ mv];omega,List.mem_flatMap.mpr ⟨_,va,made⟩⟩⟩
    apply ih w (supported s hr right) rfl j mj hj
    apply (step _ _ e).mp
    rw [Int.natAbs_neg]
    exact descend old P within mi (supported s hr left) hi start

private theorem slot_signed {j k : Int} (m : k ∈ u) (eq : j.natAbs = k.natAbs) :
    -a.out j ∈ labelsOf (openings a.out u) := by
  have sub : bond (a.out k) (-a.out (-k)) ⊆ openings a.out u :=
    fun _ e => List.mem_flatMap.mpr ⟨_,m,e⟩
  apply List.map_subset _ sub
  rcases Int.natAbs_eq_natAbs_iff.mp eq with rfl|rfl <;> simp [bond]

include times in
theorem recognized (m : y ∈ s.retained) (mu : u ∈ y.1) {ps : Chain} (ref : Reference s y ps)
    (nd : (labelsOf (openings a.out u)).Nodup) :
    Recognizes a.out u ps (LinkedAt (base ++ both kept) a.out x.live τ (τ u)) := by
  obtain ⟨hi,_,eq⟩ := index_of_row m
  rw [times _ hi _ (eq.symm ▸ mu)]
  intro i mi j mj diff w mw ci cj
  have valid : Valid w :=
    ⟨((List.sublist_flatten_of_mem mw).map Int.natAbs).nodup ref.1.valid.1,
      fun h => ref.1.valid.2 (List.mem_flatten.mpr ⟨_,mw,h⟩)⟩
  obtain ⟨z,mz,ne,p,q,hp,hq,lft,mid,rgt,dir,left,start,last,right,clear⟩ :=
    next_cut valid mi mj diff nd ci cj
  have j1 := slot_signed (a := a) (j := -p) mi (by simpa using hp)
  have k1 := slot_signed (a := a) mz hq
  have path := middle_path m mu ref j1 k1 mw dir start last clear
  have quiet := project_outside m mu j1 k1 path
  refine ⟨p,q,hp,hq.symm ▸ List.mem_map_of_mem mz,by omega,?_,?_⟩
  · intro P step seed
    have same := project_plain times ref.original quiet P step _
      (slot_of_row m mu j1) rfl _ (slot_of_row m mu k1) rfl
    simp only [Int.natAbs_neg] at same
    exact same seed
  rcases dir with e|e
  · exact .inl ⟨_,_,_,e,left,start,last,right⟩
  · exact .inr ⟨_,_,_,e,left,start,last,right⟩

private theorem slot_sublist (mu : u ∈ y.1) :
    (labelsOf (openings a.out u)).Sublist (slotsOf a.out y.1) := by
  obtain ⟨b,t,eq⟩ := List.append_of_mem mu
  rw [slotsOf,eq,List.flatten_append,List.flatten_cons,openings_cat,openings_cat]
  exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).map _

theorem unjoined_rows (test : RosterTest (base ++ both kept) a.out x.live c) :
    RowPlay s := by
  obtain ⟨τ,times,refined⟩ := refine_time s
  intro y m ps ref u mu
  obtain ⟨hi,_,eq⟩ := index_of_row m
  have mb : y.1 ∈ s.blocks := eq ▸ List.getElem_mem hi
  have clean : (slotsOf a.out y.1).Nodup :=
    (List.pairwise_flatMap.mp (packed l s.split s.short).clean).1 _ mb
  have read := recognized times m mu ref ((slot_sublist mu).nodup clean)
  have nd := ((List.sublist_flatten_of_mem mu).map Int.natAbs).nodup (s.data m).2.2.1
  have live := block_live m mu
  refine (test τ refined _ live).shows ref.1 (x.short _ live).1 nd ?_ read
  intro e me
  apply ref.2.2.symm.subset
  apply List.mem_append_right
  obtain ⟨i,mi,t⟩ := List.mem_flatMap.mp me
  exact List.mem_flatMap.mpr ⟨_,List.mem_flatten.mpr ⟨_,mu,mi⟩,t⟩

end Sheet.Display
end Schedule
end BurntLimit.Rate
