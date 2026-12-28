import mean.MeanTrail

/-!
# Including the setup cut in a trial

A proper setup removes one cut and creates another at the same
boundary. If the productive chain never uses that replacement,
pull its marked cuts back to the original stack. On the resulting
list, including the setup cut, at most one vector of orientations
works for a given sequence of ranks.
-/

namespace BurntMean.Coins

open BurntLimit

variable {j k n : Nat} {ms ns : List Mark} {p s w : List Int} {m : Mark}

private def setupRank (j i : Nat) := if i < j then j-i else i

private theorem rank_eq (j : Nat) (m : Mark) : (setupMark j m).1 = setupRank j m.1 := by
  unfold setupMark setupRank
  split <;> rfl

private theorem mapped_rank (j : Nat) (ms : List Mark) :
    (ms.map (setupMark j)).map Prod.fst = (ms.map Prod.fst).map (setupRank j) := by
  rw [List.map_map,List.map_map]
  exact List.map_congr_left (fun m _ => rank_eq j m)

theorem setup_twice (j : Nat) (hm : 1 ≤ m.1) : setupMark j (setupMark j m) = m := by
  unfold setupMark
  by_cases h : m.1 < j
  · simp only [if_pos h, if_pos (show j - m.1 < j by omega),Bool.not_not,
      show j - (j - m.1) = m.1 by omega]
  · simp [h]

private theorem twice (j : Nat) (lo : ∀ m ∈ ms, 1 ≤ m.1) :
    (ms.map (setupMark j)).map (setupMark j) = ms := by
  rw [List.map_map]
  suffices h : ms.map (setupMark j ∘ setupMark j) = ms.map id by simpa using h
  exact List.map_congr_left (fun _ hm => setup_twice j (lo _ hm))

/-- The setup itself must be ready, as must the other visits on the
stack obtained by doing that setup. -/
def Test : List Mark → Prop
  | [] => False
  | m :: ms => m.2 = true ∧ Ready (ms.map (setupMark m.1))

theorem Test.unique (left : Test ms) (right : Test ns)
    (pos : ∀ m ∈ ms, 1 ≤ m.1) (eq : ms.map Prod.fst = ns.map Prod.fst) : ms = ns := by
  cases ms with
  | nil => contradiction
  | cons a ms =>
    cases ns with
    | nil => contradiction
    | cons b ns =>
      rw [Test] at left right
      rw [List.map_cons,List.map_cons,List.cons.injEq] at eq
      have same : a = b := Prod.ext eq.1 (left.1.trans right.1.symm)
      subst b
      have h := left.2.unique right.2 (by rw [mapped_rank,mapped_rank,eq.2])
      have lo : ∀ m ∈ ms, 1 ≤ m.1 := fun _ hm => pos _ (.tail _ hm)
      have lo' : ∀ m ∈ ns, 1 ≤ m.1 := by
        intro m hm
        have mem := List.mem_map_of_mem (f := Prod.fst) hm
        rw [← eq.2] at mem
        obtain ⟨z,hz,e⟩ := List.mem_map.mp mem
        exact e ▸ lo _ hz
      have both := congrArg (List.map (setupMark a.1)) h
      rw [twice _ lo,twice _ lo'] at both
      rw [both]

private theorem setup_head (h : p ≠ []) (s : List Int) :
    (display (p ++ s) (p.length,true)).1 = (BurntLimit.flip p ++ s).headD 0 := by
  change -((p ++ s)[p.length-1]?).getD 0 = _
  generalize eq : p.getLast h = a
  have f : p = p.dropLast ++ [a] := by rw [← eq, List.dropLast_concat_getLast h]
  conv =>
    lhs
    rw [f,List.length_append,List.length_singleton,Nat.add_sub_cancel,
      List.append_assoc,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  conv => rhs; rw [f,flip_append]
  rfl

private theorem pullback (lo : 1 ≤ m.1) (ne : m.1 ≠ p.length) (s : List Int) :
    display (p ++ s) (setupMark p.length m) = display (BurntLimit.flip p ++ s) m := by
  have sm : 1 ≤ (setupMark p.length m).1 ∧ (setupMark p.length m).1 ≠ p.length := by
    rw [rank_eq]
    unfold setupRank
    split <;> omega
  have eq := physical_setup (p := p) (s := s) sm.1 sm.2 (setupMark p.length m).2
  change display _ (setupMark p.length (setupMark p.length m)) = _ at eq
  rw [setup_twice _ lo] at eq
  exact eq.symm

private theorem pull_links {x : Int} (lo : ∀ m ∈ ms, 1 ≤ m.1)
    (ne : p.length ∉ ms.map Prod.fst)
    (linked : Linked (BurntLimit.flip p ++ s) x ms) :
    Linked (p ++ s) x (ms.map (setupMark p.length)) := by
  induction ms generalizing x with
  | nil => exact True.intro
  | cons a ms ih =>
    rw [List.map_cons,List.mem_cons,not_or] at ne
    rw [Linked] at linked
    rw [List.map_cons,Linked,pullback (lo _ (.head _)) (Ne.symm ne.1) s]
    exact ⟨linked.1,ih (fun _ hm => lo _ (.tail _ hm)) ne.2 linked.2⟩

private theorem pull_fresh (lo : ∀ m ∈ ms, 1 ≤ m.1)
    (ne : j ∉ ms.map Prod.fst) (nd : (ms.map Prod.fst).Nodup) :
    (((j,true) :: ms.map (setupMark j)).map Prod.fst).Nodup := by
  rw [List.map_cons,List.nodup_cons,mapped_rank]
  have positive : ∀ i ∈ ms.map Prod.fst, 1 ≤ i := List.forall_mem_map.mpr lo
  constructor
  · intro h
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
    have := positive _ hi
    have diff : i ≠ j := fun same => ne (same ▸ hi)
    dsimp only [setupRank] at eq
    split at eq <;> omega
  · rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ nd
    intro a b ha hb ne' eq
    have pa := positive _ ha
    have pb := positive _ hb
    unfold setupRank at eq
    split at eq <;> split at eq <;> omega

/-- A regular trial consists of the initial setup rank and k linked
productive ranks in the original stack. -/
structure Trial (w : List Int) (k j : Nat) (ms : List Mark) : Prop where
  length : ms.length = k
  bounds : ∀ m ∈ (j,true) :: ms, 1 ≤ m.1 ∧ m.1 < w.length
  fresh : (((j,true) :: ms).map Prod.fst).Nodup
  linked : Linked w (display w (j,true)).1 ms
  test : Test ((j,true) :: ms)

theorem pull_trial (hp : p ≠ []) (hs : s ≠ [])
    (old : Trail (BurntLimit.flip p ++ s) k ms) (ne : p.length ∉ ms.map Prod.fst) :
    Trial (p ++ s) k p.length (ms.map (setupMark p.length)) := by
  have lo : ∀ m ∈ ms, 1 ≤ m.1 := fun _ h => (old.bounds _ h).1
  refine ⟨by rw [List.length_map,old.length],?_,pull_fresh lo ne old.fresh,?_,?_⟩
  · intro m hm
    have ppos : 0 < p.length := List.length_pos_iff.mpr hp
    have spos : 0 < s.length := List.length_pos_iff.mpr hs
    rw [List.length_append]
    rcases List.mem_cons.mp hm with rfl|hm
    · dsimp; omega
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    have hb := old.bounds x hx
    simp only [List.length_append,BurntLimit.flip,List.length_map,List.length_reverse] at hb
    rw [rank_eq]
    unfold setupRank
    split <;> omega
  · rw [setup_head hp]
    exact pull_links lo ne old.linked
  · rw [Test]
    exact ⟨rfl,by rw [twice _ lo]; exact old.ready⟩

/-- Separate the two exceptional situations. A whole-stack setup has
no ordinary cut. A repeated rank uses the replacement cut of the setup. -/
theorem successful_setup (hp : p ≠ []) (s : List Int)
    (ok : BurntLimit.flip p ++ s ∈ productive n k) :
    s = [] ∨ (∃ ms, Trail (BurntLimit.flip p ++ s) k ms ∧ p.length ∈ ms.map Prod.fst) ∨
      ∃ ms, Trial (p ++ s) k p.length ms := by
  by_cases hs : s = []
  · exact .inl hs
  obtain ⟨ms,old⟩ := productive_trail ok
  by_cases repeatCut : p.length ∈ ms.map Prod.fst
  · exact .inr (.inl ⟨ms,old,repeatCut⟩)
  exact .inr (.inr ⟨_,pull_trial hp hs old repeatCut⟩)

end BurntMean.Coins
