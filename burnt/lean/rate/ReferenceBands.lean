import rate.RowByRow

/-!
A display on a reference stack transfers whenever all the pieces touched
by its opening slots are preserved. Independently, every nonempty clean
visit row has a playable formal display with one band per cut.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Batching.Token Ledger Splices Tally Blocks Pairing Payment Incidences
open BandCode

namespace Mounting

def Shows (out : Int → Int) (row : Word) (ps : Chain) (bs : List Batching.Band) : Prop :=
  BandCode.Working out row bs ∧ ∃ f : Batching.Band → Word,
    (∀ b ∈ bs, ∃ l r, f b = l ++ b.word ++ r) ∧ ((bs.map f).map blockKey).Nodup ∧
    (bs.map f).map blockKey ⊆ ps.map blockKey

theorem transfer {ps qs : Chain} {bs : List Batching.Band} {row : Word} {out : Int → Int}
    (shown : Shows out row ps bs) (source : Scan.Pieces ps) (_target : Scan.Pieces qs)
    (includeCuts : openings out row ⊆ qs.flatMap bonds)
    (preserve : ∀ w ∈ qs, ∀ j ∈ labelsOf (openings out row),
      j.natAbs ∈ w.map Int.natAbs → blockKey w ∈ ps.map blockKey) :
    Shows out row qs bs := by
  -- Uniqueness is needed only in the reference stack.
  obtain ⟨work,f,span,clean,whole⟩ := shown
  refine ⟨work,f,span,clean,?_⟩
  intro key m
  have old := whole m
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mu
  obtain ⟨⟨x,y⟩,cut,hit⟩ := work.touched b mb
  obtain ⟨w,mw,bond⟩ := List.mem_flatMap.mp (includeCuts cut)
  have atPiece := (Holders.ends bond).1
  have oldKey := preserve w mw (-x) (List.mem_map_of_mem cut) (by simpa using atPiece)
  have atBand : x.natAbs ∈ (f b).map Int.natAbs := by
    obtain ⟨l,r,eq⟩ := span _ mb
    rw [eq,List.map_append,List.map_append]
    exact List.mem_append_left _ (List.mem_append_right _ (Holders.ends hit).1)
  exact List.mem_map.mpr ⟨_,mw,key_of_item source oldKey old atPiece atBand⟩

def single (out : Int → Int) (x : Int) : Band :=
  ⟨[item (out x),mark x,item (-out (-x))],rfl⟩

private theorem single_safe (out : Int → Int) (x : Int) : Safe out (single out x).tokens := by
  intro p i s eq
  cases p with
  | nil => simp [single] at eq
  | cons a p =>
    cases p with
    | nil =>
      simp [single] at eq
      obtain ⟨_,rfl,rfl⟩ := eq
      rfl
    | cons b p =>
      cases p <;> simp [single] at eq

theorem single_working (out : Int → Int) (row : Word) (ne : row ≠ [])
    (clean : (row.map Int.natAbs).Nodup) : Working out row (row.map (single out)) := by
  refine ⟨ne,clean,?_,flanked_display.mpr ?_,?_⟩
  · intro b m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact List.cons_ne_nil x []
  · intro b m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    refine ⟨single_safe out x,?_⟩
    simpa [single,over,invert] using single_safe out (-x)
  have projection : marks (display (row.map (single out))) = row := by
    clear clean ne
    induction row with
    | nil => rfl
    | cons i row ih => exact congrArg (List.cons i) ih
  rw [projection]
  exact ready row

theorem default_working (out : Int → Int) (row : Word) (ne : row ≠ [])
    (clean : (row.map Int.natAbs).Nodup) : ∃ bs, Working out row bs :=
  ⟨_,single_working out row ne clean⟩

end Mounting
end BurntLimit.Rate
