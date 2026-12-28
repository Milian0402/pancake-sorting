import rate.Provisional

/-!
The common set of surviving boundaries produces genuine open components.
In particular it separates any two active marks, even when they were
not consecutive or belonged to a provisional cyclic component.
-/
namespace BurntLimit.Rate.Freezing
open Clocks Scan

variable {n h k r L t : Nat} {D : Data h L k r} {v : State} {S : Signals}
    {x y z : Nat} {xs : List Nat} {stop : Nat → Prop} {A : Track}
    {M : Roads n D S v} {G : Diagram n (D.instrument S) v}

namespace Track

abbrev Path (A : Track) := A.Walk (fun _ => False)

theorem Walk.path (p : A.Walk stop x xs y) : A.Path x xs y := by
  induction p with
  | halt => exact .halt _
  | next e _ _ ih => exact .next e ih (by simp)

theorem Path.splitAt (p : A.Path x xs y) (m : z ∈ xs) :
    ∃ l r, xs = l ++ z :: r ∧ A.Path x l z := by
  induction p with
  | halt => contradiction
  | next e _ _ ih =>
    rcases List.mem_cons.mp m with rfl|u
    · exact ⟨[],_,rfl,.halt _⟩
    obtain ⟨l,r,eq,w⟩ := ih u
    exact ⟨_::l,r,by rw [eq];rfl,.next e w (by simp)⟩

def Acyclic (A : Track) :=
  ∀ {i as}, A.Path i as i → as.Nodup → as ≠ [] → False

theorem Acyclic.simple (free : A.Acyclic) (p : A.Path x xs y) : xs.Nodup := by
  induction p with
  | halt => exact .nil
  | @next a b c l e rest _ ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro m
    obtain ⟨u,w,eq,path⟩ := Path.splitAt rest m
    rw [eq,List.nodup_append] at ih
    have d : (a::u).Nodup := List.nodup_cons.mpr ⟨fun hit => ih.2.2 _ hit _ (.head _) rfl,ih.1⟩
    exact free (.next e path (by simp)) d (by simp)

theorem Acyclic.open_path (free : A.Acyclic) (p : A.Path x xs x) : xs = [] :=
  Classical.byContradiction (free p (free.simple p))

theorem Path.first_stop (p : A.Path x xs y) (finish : stop y) (ne : xs ≠ []) :
    ∃ z ys, A.Walk stop x ys z ∧ stop z ∧ ys ≠ [] := by
  induction p with
  | halt => contradiction
  | @next a b c l e rest _ ih =>
    by_cases hit : stop b
    · exact ⟨b,[a],.next e (.halt _) (by simp),hit,by simp⟩
    have tail : l ≠ [] := by
      intro eq
      subst l
      cases rest
      contradiction
    obtain ⟨z,ys,q,m,_⟩ := ih finish tail
    exact ⟨z,a::ys,.next e q (fun _ => hit),m,by simp⟩

end Track

namespace Road
variable (R : Road n D S v t) (frozen : Links)

def retain : Track where
  step i j := R.graph.step i j ∧ R.labels i ⊆ frozen
  forward a b := R.graph.forward a.1 b.1
  backward a b := R.graph.backward a.1 b.1

theorem stays (p : (R.retain frozen).Walk stop x xs y) :
    R.graph.Walk stop x xs y ∧ xs.flatMap R.labels ⊆ frozen := by
  induction p with
  | halt => exact ⟨.halt _,by simp⟩
  | next e _ ne ih =>
    exact ⟨.next e.1 ih.1 ne,List.append_subset.mpr ⟨e.2,ih.2⟩⟩

end Road

namespace Roads
open Track

theorem Covers.opened (all : Covers M G) (time : t ≤ rounds h) :
    ((M t).retain G.frozen).Acyclic := by
  intro i as path simple ne
  obtain ⟨steps,sub⟩ := (M t).stays _ path
  let c : Ring := ⟨⟨t,as,as.flatMap (M t).labels⟩,i⟩
  have circ : Circuit M c := ⟨time,⟨steps,ne,.inl rfl⟩,simple,rfl⟩
  obtain ⟨d,m,touched⟩ := all.1 _ circ
  exact G.breaks_cycle d m (touched.trans sub)

def DistinctMarks (A : Track) (D : Data h L k r) (v : State) (t : Nat) :=
  ∀ a ∈ D.bands, ∀ b ∈ D.bands, v a.row = t → v b.row = t →
    ∀ xs, A.Path a.item xs b.item → a = b

theorem Covers.separated (all : Covers M G) (time : t < rounds h) :
    DistinctMarks ((M t).retain G.frozen) D v t := by
  intro a ma b mb ta tb items path
  have acyc : ((M t).retain G.frozen).Acyclic := all.opened (Nat.le_of_lt time)
  by_cases nil : items = []
  · subst items
    have same : a.item = b.item := by
      generalize h : b.item = k at path ⊢
      cases path
      rfl
    exact (M t).apart a ma b mb ta tb (congrArg _ same)
  have last : activeMark D v t b.item := ⟨b,mb,tb,rfl⟩
  obtain ⟨z,ys,w,⟨d,md,td,rfl⟩,ne⟩ := Path.first_stop path last nil
  have diff : a ≠ d := by
    rintro rfl
    exact ne (acyc.open_path w.path)
  obtain ⟨steps,links⟩ := (M t).stays _ w
  let gap : Gap := ⟨⟨t,ys,ys.flatMap (M t).labels⟩,(a,(M t).side a.item),d⟩
  have first : activeMark D v t a.item := ⟨_,ma,ta,rfl⟩
  have endAt : activeMark D v t d.item := ⟨_,md,td,rfl⟩
  have joined : Between M gap := ⟨time,⟨steps,ne,.inr ⟨first,endAt⟩⟩,
    acyc.simple w.path,rfl,ma,md,diff,ta,td,rfl⟩
  obtain ⟨g,m,sub⟩ := all.2 gap joined
  exact False.elim (G.separates _ m (sub.trans links))

end Roads
end BurntLimit.Rate.Freezing
