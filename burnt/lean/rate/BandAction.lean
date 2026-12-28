import rate.BandShapes

/-!
Every working band presentation yields a type within the palette.
A whole group of equal types has a single common signed gap action.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

namespace BandCode
open Batching.Token

variable {xs ys row : Word} {bs cs : List Band} {h i j : Nat} {t u : Tape} {out : Int → Int}

structure Working (out : Int → Int) (row : Word) (bs : List Band) : Prop where
  live : row ≠ []
  clean : (row.map Int.natAbs).Nodup
  used : marked bs
  safe : Flanked out (display bs)
  play : Plays row (marks (display bs))

namespace Working

theorem numbered (w : Working out row bs) :
    ((pack row bs).map BandEntry.visit).Perm (List.range row.length) := by
  rw [digits,← indices w.clean]
  simpa only [List.map_map,index,Function.comp_def] using
    (w.play.marks.map (row.map Int.natAbs).idxOf)

theorem size (w : Working out row bs) : (pack row bs).length = row.length := by
  simpa using w.numbered.length_eq

theorem bands (w : Working out row bs) : 0 < bs.length ∧ bs.length ≤ row.length := by
  have eq := w.size
  have bound : bs.length ≤ (pack row bs).length := by
    have used := w.used
    clear w eq
    induction bs with
    | nil => exact Nat.le_refl _
    | cons b bs ih =>
      have t := ih (fun _ m => used _ (.tail _ m))
      obtain ⟨x,xs,m⟩ := List.exists_cons_of_ne_nil (used b (.head _))
      rw [List.length_cons,pack,List.flatMap_cons,List.length_append,m,entries,List.length_cons]
      unfold pack at t
      omega
  cases bs with
  | nil => exact (w.live (List.length_eq_zero_iff.mp eq.symm)).elim
  | cons => exact ⟨Nat.succ_pos _,eq ▸ bound⟩

theorem valid (w : Working out row bs) (cap : i < refinedClasses h)
    (len : row.length ≤ 2*h) : ValidType h ⟨i,pack row bs⟩ := by
  refine ⟨cap,?_,?_,?_⟩
  · exact Nat.le_trans (Nat.le_of_eq w.size) len
  · dsimp only; rw [w.size]; exact w.numbered
  obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp w.bands.1)
  obtain ⟨x,xs,m⟩ := List.exists_cons_of_ne_nil (w.used b (.head _))
  dsimp only
  rw [pack,List.flatMap_cons,m,entries,List.cons_append]
  exact ⟨_,_,rfl,rfl⟩

theorem action (a : Working out xs bs) (b : Working out ys cs)
    (uRun : Run out xs (display bs) t) (vRun : Run out ys (display cs) u)
    (same : pack xs bs = pack ys cs) : bs.length = cs.length ∧ gaps t = gaps u := by
  have len := a.size.symm.trans ((congrArg List.length same).trans b.size)
  have e := congrArg decode same
  rw [unpack a.used,unpack b.used] at e
  have shape_eq := (List.cons.inj e).2
  have left := erase (xs.map Int.natAbs).idxOf uRun
  have right := erase (ys.map Int.natAbs).idxOf vRun
  rw [indices a.clean,projection,len,shape_eq] at left
  rw [indices b.clean,projection] at right
  have eq := congrArg free (left.unique right List.nodup_range)
  rw [strip_free,strip_free] at eq
  exact ⟨by simpa [shape] using congrArg List.length shape_eq,eq⟩

theorem common {α : Type} {rows : List α} {visit : α → Word} {bands : α → List Band}
    (ne : rows ≠ []) (work : ∀ i ∈ rows, Working out (visit i) (bands i))
    (same : ∀ i ∈ rows, ∀ j ∈ rows, pack (visit i) (bands i) = pack (visit j) (bands j)) :
    ∃ r : Nat, 0 < r ∧ ∃ action : Word, ∀ i ∈ rows,
      (bands i).length = r ∧ ∃ q, Run out (visit i) (display (bands i)) q ∧ gaps q = action := by
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ ne
  have a := work x m
  obtain ⟨t,tRun⟩ := run a.safe a.play
  refine ⟨_,a.bands.1,gaps t,?_⟩
  intro i mi
  have b := work i mi
  obtain ⟨u,uRun⟩ := run b.safe b.play
  have z := b.action a uRun tRun (same i mi x m)
  exact ⟨z.1,u,uRun,z.2⟩

end Working

end BandCode
end BurntLimit.Rate
