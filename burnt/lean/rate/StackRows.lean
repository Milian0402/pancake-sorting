import rate.BlockPlay

/-!
Concatenate independently playable rows on disjoint physical pieces.
Pad to whole pieces first. A shared whole piece would carry an opening
slot from each of two different rows.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open BandCode

namespace Mounting
variable {ps ws : Chain} {out : Int → Int}

private theorem marks_cat (bs cs : List Band) :
    marks (display (bs ++ cs)) = marks (display bs) ++ marks (display cs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change marks (b.tokens ++ display (bs ++ cs)) =
      marks (b.tokens ++ display bs) ++ marks (display cs)
    rw [marks_append,marks_append,ih,List.append_assoc]

private theorem play_cat {w u s z : Word} (first : Plays w s) (last : Plays u z) :
    Plays (w ++ u) (s ++ z) := by
  induction first with
  | done => exact last
  | next a b _ ih =>
    rw [List.cons_append,List.append_assoc,List.cons_append]
    exact .next a (b ++ z) (by rwa [← List.append_assoc])

private theorem stack_play (bs : Word → List Band)
    (work : ∀ w ∈ ws, Working out w (bs w)) :
    Plays ws.flatten (marks (display (ws.flatMap bs))) := by
  induction ws with
  | nil => exact .done
  | cons w ws ih =>
    rw [List.flatten_cons,List.flatMap_cons,marks_cat]
    exact play_cat (work _ (.head _)).play (ih (fun u m => work u (.tail _ m)))

/-- In a valid stack a piece is determined by any one of its items. -/
theorem shared_iff (real : Scan.Pieces ps) {u v : Word} {i j : Nat}
    (ku : blockKey u ∈ ps.map blockKey) (kv : blockKey v ∈ ps.map blockKey)
    (mu : i ∈ u.map Int.natAbs) (mv : j ∈ v.map Int.natAbs) :
    blockKey u = blockKey v ↔ ∃ p ∈ ps, i ∈ p.map Int.natAbs ∧ j ∈ p.map Int.natAbs := by
  constructor
  · intro same
    obtain ⟨p,mp,key⟩ := List.mem_map.mp ku
    exact ⟨p,mp,(same_key key).1.symm.subset mu,(same_key (key.trans same)).1.symm.subset mv⟩
  rintro ⟨p,mp,mi,mj⟩
  have kp := List.mem_map_of_mem (f := blockKey) mp
  exact (key_of_item real ku kp mu mi).trans (key_of_item real kp kv mj mv)

theorem stack_rows {ps ws : Chain} {out : Int → Int} (real : Scan.Pieces ps)
    (ne : ws.flatten ≠ []) (clean : (ws.flatten.map Int.natAbs).Nodup)
    (play : ∀ w ∈ ws, ∃ bs, Shows out w ps bs)
    (apart : ∀ u ∈ ws, ∀ v ∈ ws, ∀ i ∈ labelsOf (openings out u),
      ∀ j ∈ labelsOf (openings out v), ∀ p ∈ ps,
      i.natAbs ∈ p.map Int.natAbs → j.natAbs ∈ p.map Int.natAbs → u = v) :
    ∃ bs, Shows out ws.flatten ps bs := by
  have choose : ∀ w, ∃ bs : List Band, w ∈ ws → Working out w bs ∧
      ((bs.map Band.word).map blockKey).Nodup ∧ (bs.map Band.word).map blockKey ⊆ ps.map blockKey := by
    intro w
    by_cases m : w ∈ ws
    · obtain ⟨cs,ok,f,span,d,sub⟩ := play w m
      obtain ⟨bs,e,eq⟩ := Extension.locate span
      exact ⟨bs,fun _ => ⟨(ok.extend e).1,by rw [eq];exact d,by rw [eq];exact sub⟩⟩
    · exact ⟨[],fun mw => (m mw).elim⟩
  obtain ⟨bs,all⟩ := Classical.axiomOfChoice choose
  have work := fun w m => (all w m).1
  have names : ws.Nodup := by
    have d : ws.flatten.Nodup := clean.of_map _ (fun _ _ diff eq => diff (by rw [eq]))
    apply (List.pairwise_flatten.mp d).2.imp_of_mem
    intro u v mu _ dis eq
    subst v
    obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil _ (work u mu).live
    exact dis x mx x mx rfl
  have contact {u k : Word} (mu : u ∈ ws) (hit : k ∈ ((bs u).map Band.word).map blockKey) :
      ∃ w, blockKey w = k ∧ blockKey w ∈ ps.map blockKey ∧
        ∃ i ∈ labelsOf (openings out u), i.natAbs ∈ w.map Int.natAbs := by
    have whole := (all u mu).2.2 hit
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp hit
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mw
    obtain ⟨⟨x,y⟩,cut,bond⟩ := (work u mu).touched b mb
    exact ⟨_,rfl,whole,-x,List.mem_map_of_mem cut,by simpa using (Holders.ends bond).1⟩
  refine ⟨ws.flatMap bs,⟨ne,clean,?_,flanked_display.mpr ?_,stack_play bs work⟩,
    Band.word,fun b _ => ⟨[],[],by simp⟩,?_,?_⟩
  · intro b m
    obtain ⟨u,mu,mb⟩ := List.mem_flatMap.mp m
    exact (work u mu).used _ mb
  · intro b m
    obtain ⟨u,mu,mb⟩ := List.mem_flatMap.mp m
    exact flanked_display.mp (work u mu).safe _ mb
  · rw [List.map_flatMap,List.map_flatMap]
    apply List.pairwise_flatMap.mpr
    refine ⟨fun u mu => (all u mu).2.1,names.imp_of_mem ?_⟩
    intro u v mu mv diff k mk k' mk' eq
    obtain ⟨w,kw,pw,i,mi,wi⟩ := contact mu mk
    obtain ⟨z,kz,pz,j,mj,zj⟩ := contact mv mk'
    obtain ⟨p,mp,pi,pj⟩ := (shared_iff real pw pz wi zj).mp (kw.trans (eq.trans kz.symm))
    exact diff (apart _ mu _ mv _ mi _ mj p mp pi pj)
  · rw [List.map_flatMap,List.map_flatMap]
    intro k mk
    obtain ⟨u,mu,m⟩ := List.mem_flatMap.mp mk
    exact (all u mu).2.2 m

end Mounting
end BurntLimit.Rate
