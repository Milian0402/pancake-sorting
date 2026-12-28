import rate.Linked
import rate.Interval

/-!
Each band is anchored at a marked item. Its surviving bonds force
an interval within a piece. If two such intervals occupied the same
piece their anchors would be connected, contradicting isolation.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Batching Ledger Splices Clocks Schedule.Sheet
open Freezing (decode)

variable {n h k r L t : Nat} {D : Freezing.Data h L k r} {v : Clocks.State}
    {S : Freezing.Signals} {seed : Scan.Links} {ps : Chain}
    {bands : Row → List Batching.Band} {rows : List Row}

def Marks (bands : Row → List Batching.Band) (rows : List Row)
    (D : Freezing.Data h L k r) (v : Clocks.State) (t : Nat) : Prop :=
  ∃ tag : Row → Batching.Band → Freezing.Band,
    (rows.flatMap (fun y => (bands y).map (tag y))).Nodup ∧
    ∀ y ∈ rows, ∀ b ∈ bands y, tag y b ∈ D.bands ∧ v (tag y b).row = t ∧
      (tag y b).item ∈ b.word.map Int.natAbs

theorem isolated {P : ∀ t, Freezing.Sheet n D S v t} (clear : Freezing.Clear P seed)
    (time : t < rounds h)
    (edges : ∀ a b, (a,b) ∈ ps.flatMap bonds → (P t).Joined seed (decode (-a)) (decode b))
    (marks : Marks bands rows D v t) (real : Scan.Pieces ps)
    (old : ∀ y ∈ rows, ∀ b ∈ bands y,
      2 ≤ b.word.length ∧ bonds b.word ⊆ ps.flatMap bonds) :
    Located bands ps rows := by
  obtain ⟨tag,nd,ok⟩ := marks
  let full (_ : Row) (b : Batching.Band) := Classical.epsilon (fun w : Word =>
    blockKey w ∈ ps.map blockKey ∧ ∃ l r, w = l ++ b.word ++ r)
  have covers (y : Row) (my : y ∈ rows) (b : Batching.Band) (mb : b ∈ bands y) :
      blockKey (full y b) ∈ ps.map blockKey ∧ ∃ l r, full y b = l ++ b.word ++ r := by
    obtain ⟨len,sub⟩ := old y my b mb
    exact Classical.epsilon_spec (interval real len sub)
  let all := rows.flatMap (fun y => (bands y).map (Prod.mk y))
  let label := fun a : Row × Batching.Band => tag a.1 a.2
  let key := fun a : Row × Batching.Band => blockKey (full a.1 a.2)
  have known (a : Row × Batching.Band) (ma : a ∈ all) :
      key a ∈ ps.map blockKey ∧ label a ∈ D.bands ∧ v (label a).row = t ∧
        (label a).item ∈ (full a.1 a.2).map Int.natAbs := by
    obtain ⟨y,my,hit⟩ := List.mem_flatMap.mp ma
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp hit
    obtain ⟨km,l,r,eq⟩ := covers y my b mb
    obtain ⟨used,atTime,inside⟩ := ok y my b mb
    refine ⟨km,used,atTime,?_⟩
    change (tag y b).item ∈ (full y b).map Int.natAbs
    rw [eq,List.map_append,List.map_append]
    exact List.mem_append_left _ (List.mem_append_right _ inside)
  have tags : (all.map label).Nodup := by
    simpa only [all,label,List.map_flatMap,List.map_map,Function.comp_def] using nd
  have unique : (all.map key).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp tags)
    intro a b ma mb ne eq
    obtain ⟨ka,ua,ta,ia⟩ := known a ma
    obtain ⟨_,ub,tb,ib⟩ := known b mb
    exact ne (clear.isolated t time _ ua _ ub ta tb
      (Freezing.Sheet.together edges ka eq ia ib))
  have sub : all.map key ⊆ ps.map blockKey := by
    intro w mw
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mw
    exact (known a ma).1
  refine ⟨full,fun y my b mb => (covers y my b mb).2,?_⟩
  simpa only [all,key,List.map_flatMap,List.map_map,Function.comp_def] using And.intro unique sub

end BurntLimit.Rate.Mounting
