import mean.MeanWindows

/-!
# Windows under backward generation

Marks away from the changed rank pull back through the move. Their
slots are either unchanged (setup) or embedded in the larger target
(splitting). The blue links therefore pull back as well. The top of a
stack is the initial exposed slot for a rooted window.
-/

namespace BurntMean.Coins

open BurntLimit Split

variable {x w : List Int} {k j n : Nat} {ms ns : List Mark} {m : Mark}

structure Rooted (w : List Int) (k : Nat) (ms : List Mark) : Prop extends Window w k ms where
  top : Linked w (w.headD 0) ms

theorem Trail.rooted (tr : Trail w k ms) : Rooted w k ms :=
  ⟨⟨tr.length,tr.bounds,tr.fresh,by
    rintro a ns rfl
    exact (show (w.headD 0 + (display w a).2 = 1) ∧ _ from tr.linked).2⟩,tr.linked⟩

def unstep (j : Nat) (m : Mark) : Mark :=
  if m.1 < j then (j-m.1,!m.2) else (m.1-1,m.2)

structure Pull (x w : List Int) (j : Nat) (back : Mark → Mark) (f : Int → Int) : Prop where
  bounds : ∀ m : Mark, 1 ≤ m.1 → m.1 < w.length → m.1 ≠ j →
    1 ≤ (back m).1 ∧ (back m).1 < x.length
  ranks : ∀ a b : Mark, 1 ≤ a.1 → 1 ≤ b.1 → a.1 ≠ j → b.1 ≠ j →
    (back a).1 = (back b).1 → a.1 = b.1
  slots : ∀ m : Mark, 1 ≤ m.1 → m.1 < w.length → m.1 ≠ j →
    display w m = Prod.map f f (display x (back m))
  blue : ∀ a b, f a + f b = 1 → a + b = 1

variable {back : Mark → Mark} {f : Int → Int}

/-- The underlying chain of contacts is preserved outside the changed cut. -/
theorem Pull.link (p : Pull x w j back f)
    (bounds : ∀ m ∈ ms, 1 ≤ m.1 ∧ m.1 < w.length)
    (avoid : j ∉ ms.map Prod.fst)
    {a : Int} (h : Linked w (f a) ms) : Linked x a (ms.map back) := by
  induction ms generalizing a with
  | nil => exact True.intro
  | cons m ms ih =>
    rw [List.map_cons,List.mem_cons,not_or] at avoid
    have hm := bounds _ (.head _)
    rw [Linked,p.slots _ hm.1 hm.2 (Ne.symm avoid.1)] at h
    rw [List.map_cons,Linked]
    exact ⟨p.blue _ _ h.1, ih (fun _ h => bounds _ (.tail _ h)) avoid.2 h.2⟩

theorem Pull.window (p : Pull x w j back f)
    (h : Window w k ms) (avoid : j ∉ ms.map Prod.fst) : Window x k (ms.map back) := by
  have ne (a : Mark) (ha : a ∈ ms) : a.1 ≠ j := fun eq =>
    avoid (List.mem_map.mpr ⟨a,ha,eq⟩)
  refine ⟨by rw [List.length_map,h.length],?_,?_,?_⟩
  · exact List.forall_mem_map.mpr (fun m hm =>
      p.bounds _ (h.bounds _ hm).1 (h.bounds _ hm).2 (ne _ hm))
  · have nd := h.fresh
    rw [List.map_map]
    rw [List.Nodup,List.pairwise_map] at nd ⊢
    refine List.Pairwise.imp_of_mem ?_ nd
    intro a b ha hb diff eq
    exact diff (p.ranks a b (h.bounds _ ha).1 (h.bounds _ hb).1 (ne _ ha) (ne _ hb) eq)
  · cases ms with
    | nil => simp
    | cons a ms =>
      intro b ns eq
      rw [List.map_cons,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have chain := h.chain _ _ rfl
      have ha := h.bounds _ (.head _)
      rw [p.slots a ha.1 ha.2 (ne _ (.head _))] at chain
      rw [List.map_cons,List.mem_cons,not_or] at avoid
      exact p.link (fun _ h' => h.bounds _ (.tail _ h')) avoid.2 chain

theorem pull_setup (p s : List Int) :
    Pull (p ++ s) (BurntLimit.flip p ++ s) p.length (setupMark p.length) id := by
  constructor
  · intro m lo hi _
    simp [BurntLimit.flip] at hi
    simp only [List.length_append,setupMark]
    split <;> (try dsimp) <;> omega
  · intro a b ha hb na nb eq
    unfold setupMark at eq
    split at eq <;> split at eq <;> (try dsimp at eq) <;> omega
  · intro m lo _ ne
    have old : 1 ≤ (setupMark p.length m).1 ∧ (setupMark p.length m).1 ≠ p.length := by
      unfold setupMark
      split <;> (try dsimp) <;> omega
    have h := physical_setup (p := p) (s := s) old.1 old.2 (setupMark p.length m).2
    change display _ (setupMark p.length (setupMark p.length m)) = _ at h
    rw [setup_twice _ lo] at h
    exact h
  · exact fun _ _ h => h

private theorem undo_bounds (hjpos : 0 < j) (lo : 1 ≤ m.1) (hi : m.1 < n+1)
    (ne : m.1 ≠ j) (hj : j ≤ n) :
    1 ≤ (unstep j m).1 ∧ (unstep j m).1 < n := by
  unfold unstep
  split <;> dsimp <;> omega

theorem step_unstep (lo : 1 ≤ m.1) (ne : m.1 ≠ j) :
    step j (unstep j m) = m := by
  unfold unstep
  split
  · simp only [step,if_pos (show j-m.1 < j by omega),
       show j-(j-m.1) = m.1 by omega,Bool.not_not]
  · simp only [step,if_neg (show ¬ m.1-1 < j by omega),show m.1-1+1 = m.1 by omega]

variable {l r : List Int} {a : Int}

theorem pull_step (h : l ++ a :: r ∈ sample n) :
    Pull (l ++ a :: r) (splitStep l a r) (l.length+1) (unstep (l.length+1))
      (relabel a.natAbs) := by
  have len : (l ++ a :: r).length = n := by simpa using (mem_sample.mp h).length_eq
  have after : (splitStep l a r).length = n+1 := by
    simpa using (mem_sample.mp (split_sample h)).length_eq
  have pos : 0 < a.natAbs := by
    have hx : a.natAbs ∈ (l ++ a :: r).map Int.natAbs := by simp
    obtain ⟨i,hi,e⟩ := List.mem_range'.mp ((mem_sample.mp h).subset hx)
    omega
  have hj : l.length+1 ≤ n := by simp at len; omega
  constructor
  · intro m lo hi ne
    rw [after] at hi
    rw [len]
    exact undo_bounds (Nat.succ_pos _) lo hi ne hj
  · intro u v hu hv nu nv eq
    unfold unstep at eq
    split at eq <;> split at eq <;> dsimp at eq <;> omega
  · intro m lo hi ne
    rw [after] at hi
    obtain ⟨b,c⟩ := undo_bounds (Nat.succ_pos _) lo hi ne hj
    have old := physical_step h b c (unstep (l.length+1) m).2
    change display _ (step (l.length+1) (unstep (l.length+1) m)) = _ at old
    rw [step_unstep lo ne] at old
    exact old
  · intro u v blue
    unfold relabel first bump at blue
    repeat' first | omega | split at blue

theorem Window.before_step (h : l ++ a :: r ∈ sample n)
    (old : Window (splitStep l a r) k ms)
    (away : l.length+1 ∉ ms.map Prod.fst) :
    Window (l ++ a :: r) k (ms.map (unstep (l.length+1))) :=
  (pull_step h).window old away

theorem Window.before_setup {p s : List Int}
    (old : Window (BurntLimit.flip p ++ s) k ms)
    (away : p.length ∉ ms.map Prod.fst) :
    Window (p ++ s) k (ms.map (setupMark p.length)) :=
  (pull_setup p s).window old away

end BurntMean.Coins
