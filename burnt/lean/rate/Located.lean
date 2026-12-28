import rate.Extension
import rate.PhysicalSeries

/-!
Enlarge local marked bands to the signed whole pieces containing them.
No new marks or additional choices of the signed action are needed.
-/
namespace BurntLimit.Rate.BandCode
open Centers.Projection Batching

theorem Extension.locate {bs : List Band} {full : Band → Word}
    (loc : ∀ b ∈ bs, ∃ l r, full b = l ++ b.word ++ r) :
    ∃ cs : List Band, Extension bs cs ∧ cs.map Band.word = bs.map full := by
  induction bs with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons b bs ih =>
    obtain ⟨l,r,eq⟩ := loc b (.head _)
    obtain ⟨cs,e,rest⟩ := ih (fun c m => loc c (.tail _ m))
    exact ⟨_,.cons l r e,by rw [List.map_cons,List.map_cons,pad_word,eq,rest]⟩

theorem located {ids : List Nat} {out : Int → Int} {row : Nat → Word}
    {bs : Nat → List Band} {full : Nat → Band → Word}
    (work : ∀ i ∈ ids, Working out (row i) (bs i))
    (loc : ∀ i ∈ ids, ∀ b ∈ bs i, ∃ l r, full i b = l ++ b.word ++ r) :
    ∃ bands : Nat → List Band, ∀ i ∈ ids, Working out (row i) (bands i) ∧
      (bands i).length = (bs i).length ∧ pack (row i) (bands i) = pack (row i) (bs i) ∧
      (bands i).map Band.word = (bs i).map (full i) := by
  have pick : ∀ i, ∃ cs : List Band, i ∈ ids →
      Extension (bs i) cs ∧ cs.map Band.word = (bs i).map (full i) := by
    intro i
    by_cases m : i ∈ ids
    · obtain ⟨cs,e⟩ := Extension.locate (loc i m)
      exact ⟨cs,fun _ => e⟩
    · exact ⟨[],fun mi => (m mi).elim⟩
  obtain ⟨bands,all⟩ := Classical.axiomOfChoice pick
  refine ⟨bands,fun i m => ?_⟩
  obtain ⟨e,words⟩ := all i m
  obtain ⟨active,same⟩ := (work i m).extend e
  exact ⟨active,by simpa using congrArg List.length words,same.symm,words⟩

end BurntLimit.Rate.BandCode
