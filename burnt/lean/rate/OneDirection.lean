import rate.Unjoined

/-!
Choose one traversal before any of the projected links are observed.
The same choice works on every subrelation, with inclusion checked only
on pairs of distinct unsigned visit names in the row.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection

variable {u : Word} {R S : Int → Int → Prop}

def SingleLink (u : Word) (R : Int → Int → Prop) : Prop :=
  (∀ p q, ¬ R p q) ∨ ∃ a b c : Word, ∃ x y p q : Int,
    u = row a x b y c ∧ p.natAbs = x.natAbs ∧ q.natAbs = y.natAbs ∧
    (b = [] → p = -x → q = y) ∧
    ∀ i j, R i j → (i = p ∧ j = q) ∨ (i = -q ∧ j = -p)

private theorem test_of_pair {p q : Int}
    (play : Fits u [p,q])
    (only : ∀ i j, R i j → (i = p ∧ j = q) ∨ (i = -q ∧ j = -p)) : LinkTest u R := by
  refine ⟨p.natAbs,q.natAbs,?_⟩
  intro i j _ _ _ hit
  rcases only i j hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨.inl rfl,.inr rfl,play⟩
  · exact ⟨.inr (Int.natAbs_neg _),.inl (Int.natAbs_neg _),by simpa using play.turnPiece⟩

theorem direction (h : SingleLink u R) :
    ∃ sign : Bool, LinkTest (if sign then turn u else u) R := by
  rcases h with none | ⟨a,b,c,x,y,p,q,rfl,hp,hq,allowed,only⟩
  · exact ⟨false,0,0,fun i j _ _ _ hit => (none i j hit).elim⟩
  rcases link_either a b c x y p q hp hq allowed with forward|backward
  · exact ⟨false,test_of_pair forward only⟩
  · exact ⟨true,test_of_pair backward only⟩

theorem LinkTest.weaken (test : LinkTest u R)
    (sub : ∀ i j : Int, i.natAbs ∈ u.map Int.natAbs → j.natAbs ∈ u.map Int.natAbs →
      i.natAbs ≠ j.natAbs → S i j → R i j) : LinkTest u S := by
  obtain ⟨x,y,ok⟩ := test
  exact ⟨x,y,fun i j mi mj ne e => ok i j mi mj ne (sub i j mi mj ne e)⟩

theorem direction_for (h : SingleLink u R) :
    ∃ sign : Bool, ∀ S : Int → Int → Prop,
      (∀ i j : Int, i.natAbs ∈ u.map Int.natAbs → j.natAbs ∈ u.map Int.natAbs →
        i.natAbs ≠ j.natAbs → S i j → R i j) →
      LinkTest (if sign then turn u else u) S := by
  obtain ⟨sign,ok⟩ := direction h
  have original (i : Nat) (m : i ∈ (if sign then turn u else u).map Int.natAbs) :
      i ∈ u.map Int.natAbs := by
    cases sign <;> simpa [turn,List.map_reverse,Function.comp_def] using m
  exact ⟨sign,fun _ sub => ok.weaken
    (fun i j mi mj => sub i j (original _ mi) (original _ mj))⟩

end BurntLimit.Rate.Mounting
