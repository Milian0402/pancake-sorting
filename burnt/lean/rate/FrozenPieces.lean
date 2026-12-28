import rate.Freezing

/-!
Glue the current real pieces along exactly the retained good seams.
The construction preserves the physical stack. The only seams left
for the restart are the exceptional seams and the opened good ones.
-/
namespace BurntLimit.Rate.Freezing
open Clocks Scan Centers.Projection Runs

variable {n h k r L b : Nat} {D : Data h L k r} {v : State}
    {xs : List Word} {x y : Word} {p : Point}

private theorem first (x : Word) (ne : y ≠ []) : (y ++ x).headD 0 = y.headD 0 := by
  cases y with
  | nil => contradiction
  | cons => rfl

private theorem last (y : Word) (ne : x ≠ []) : (y ++ x).getLastD 0 = x.getLastD 0 := by
  have eq (z : Word) : z.getLastD 0 = z.getLast?.getD 0 := by
    cases z with
    | nil => rfl
    | cons a z => rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a z)];rfl
  rw [eq,eq,List.getLast?_append,List.getLast?_eq_some_getLast ne]
  rfl

/-- Process the lower piece first, gluing upward at a frozen seam. -/
def joinUp (f : Links) : Word → List Word → List Word
  | w, [] => [w]
  | w, u::us =>
    if (w.headD 0,-u.getLastD 0) ∈ f then joinUp f (u ++ w) us
    else w::joinUp f u us

private theorem joinUp_spec (f : Links) (ne : x ≠ [])
    (real : ∀ w ∈ xs, w ≠ []) :
    let block := joinUp f x xs
    block.reverse.flatten = (x::xs).reverse.flatten ∧
    (∀ w ∈ block, w ≠ []) ∧
    seams block = (seams (x::xs)).filter (fun e => !decide (e ∈ f)) ∧
    ∃ a as, block = a::as ∧ a.getLastD 0 = x.getLastD 0 := by
  induction xs generalizing x with
  | nil =>
    exact ⟨rfl,fun _ m => (List.mem_singleton.mp m).symm ▸ ne,rfl,x,[],rfl,rfl⟩
  | cons u us ih =>
    have up := real u (.head _)
    have tail : ∀ w ∈ us, w ≠ [] := fun _ m => real _ (.tail _ m)
    by_cases keep : (x.headD 0,-u.getLastD 0) ∈ f
    · obtain ⟨eq,live,left,a,as,glued,endA⟩ := ih
        (x := u ++ x) (by simp [ne]) tail
      have same : seams ((u ++ x)::us) = seams (u::us) := by
        cases us with
        | nil => rfl
        | cons z zs => rw [seams.eq_3,seams.eq_3 u z zs,first x up]
      simp only [joinUp,if_pos keep]
      refine ⟨?_,live,?_,a,as,glued,endA.trans (last u ne)⟩
      · rw [eq]
        simp [List.reverse_cons,List.flatten_append]
      · rw [left,same,seams.eq_3 x u us]
        simp [List.filter_cons]
        simpa using keep
    · obtain ⟨eq,live,left,a,as,glued,endA⟩ := ih up tail
      simp only [joinUp,if_neg keep]
      refine ⟨?_,?_,?_,x,_,rfl,rfl⟩
      · rw [List.reverse_cons,List.reverse_cons (a := x) (as := u::us),List.flatten_append,List.flatten_append,eq]
      · intro w m
        rcases List.mem_cons.mp m with rfl|m
        · exact ne
        · exact live _ m
      · rw [glued] at left ⊢
        rw [seams.eq_3 x a as,seams.eq_3 x u us,endA,left]
        simp [List.filter_cons]
        simpa using keep

def fuse (f : Links) (before : List Word) : List Word :=
  match before.reverse with
  | [] => []
  | x :: xs => (joinUp f x xs).reverse

theorem fuse_spec (f : Links) (real : Pieces xs) :
    (fuse f xs).flatten = xs.flatten ∧ Pieces (fuse f xs) ∧
      seams (fuse f xs).reverse = (seams xs.reverse).filter (fun e => !decide (e ∈ f)) := by
  unfold fuse
  cases eq : xs.reverse with
  | nil =>
    have empty : xs = [] := by simpa using congrArg List.reverse eq
    subst xs
    exact ⟨rfl,real,rfl⟩
  | cons x ys =>
    have live : ∀ w ∈ x::ys, w ≠ [] :=
      fun w m => real.nonempty w (List.mem_reverse.mp (by rw [eq]; exact m))
    obtain ⟨flat,l,left,_⟩ := joinUp_spec f (live x (.head _)) (fun w m => live w (.tail _ m))
    rw [← eq,List.reverse_reverse] at flat
    exact ⟨flat,⟨by rw [flat]; exact real.valid,fun _ m => l _ (List.mem_reverse.mp m)⟩,
      by rw [List.reverse_reverse];exact left⟩

theorem seams_size (xs : List Word) : (seams xs).length = xs.length-1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [seams,List.length_cons,ih]
      simp

/-- The scan that preceded the restart may have refused up to b seams.
The frozen pieces are computed by gluing all the other uncut seams. -/
theorem Diagram.fused (G : Diagram n D v) (real : Pieces xs)
    (good : D.good.Sublist (seams xs.reverse))
    (loss : (seams xs.reverse).length ≤ D.good.length+b) :
    let pieces := fuse G.frozen xs
    pieces.flatten = xs.flatten ∧ Pieces pieces ∧ pieces.length ≤ 1+b+G.removed.length := by
  obtain ⟨eq,ok,left⟩ := fuse_spec G.frozen real
  have sub : G.frozen.Sublist (seams xs.reverse) := List.filter_sublist.trans good
  let keep := fun e => decide (e ∈ G.frozen)
  have old := (sub.filter keep).length_le
  have all : G.frozen.filter keep = G.frozen :=
    List.filter_eq_self.mpr fun _ e => decide_eq_true e
  rw [all] at old
  have cut := (List.filter_append_perm keep (seams xs.reverse)).length_eq
  rw [List.length_append,← left,seams_size,List.length_reverse] at cut
  have pieces := G.partition.length_eq
  rw [List.length_append] at pieces
  exact ⟨eq,ok,by omega⟩

theorem frozen_start (P : Study n D) (hh : 4 ≤ h) (rh : r ≤ 2*h)
    (hl : 1 ≤ L) (big : n ≤ k*h^2*L) (real : Pieces xs)
    (good : D.good.Sublist (seams xs.reverse))
    (loss : (seams xs.reverse).length ≤ D.good.length+b) :
    ∃ v, ∃ mem : v ∈ draw D.ws,
      let G := P v mem
      let pieces := fuse G.frozen xs
      pieces.flatten = xs.flatten ∧ Pieces pieces ∧ pieces.length ≤ 1+b+10*k ∧
      (∀ c ∈ G.rings, ¬ c.links ⊆ G.frozen) ∧ (∀ a ∈ G.gaps, ¬ a.links ⊆ G.frozen) ∧
      D.ground.Safe (girth h L) G.frozen := by
  obtain ⟨v,m,small⟩ := choose P hh rh hl big
  obtain ⟨fit,real,cap⟩ := (P v m).fused real good loss
  exact ⟨v,m,fit,real,by omega,(P v m).breaks_cycle,(P v m).separates,(P v m).safe⟩

/-- Use the very same row subrounds that determined the provisional
diagrams. A row is in exactly one subround, including at the extremes. -/
def assigned (k : Nat) (v : State) (j : Nat) :=
  (List.range k).filter (fun i => v i == j)

private theorem next_suffix (v : State) (j : Nat) (rows : List Nat) :
    (rows.filter (fun i => decide (j ≤ v i))).length =
    (rows.filter (fun i => v i == j)).length +
    (rows.filter (fun i => decide (j+1 ≤ v i))).length := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    split <;> split <;> split <;> simp_all <;> omega

private theorem terminal {m : Nat} {U Q : Layer}
    (play : Round n k h r (rack r) m U Q) : Q.size ≤ n := by
  induction play with
  | tail _ sweep => exact sweep.size.2
  | batch _ _ _ _ ih => exact ih

theorem session (D : Data h L k r) (hp : 0 < h) (m : v ∈ draw D.ws)
    (layers : Nat → Layer)
    (play : ∀ j < rounds h, Round n k h r (rack r) (assigned k v j).length
      (layers j) (layers (j+1))) :
    Session n k h r (rack r) (rounds h) k (layers 0) (layers (rounds h)) ∧
      (layers (rounds h)).size ≤ n := by
  have step (t j : Nat) (time : j+t = rounds h) :
      Session n k h r (rack r) t
        ((List.range k).filter (fun i => decide (j ≤ v i))).length
        (layers j) (layers (rounds h)) := by
    induction t generalizing j with
    | zero =>
      have eq : j = rounds h := by omega
      subst j
      have empty : ((List.range k).filter (fun i => decide (rounds h ≤ v i))) = [] := by
        apply List.eq_nil_of_subset_nil
        intro i mi
        obtain ⟨hit,le⟩ := List.mem_filter.mp mi
        exact False.elim (Nat.not_lt_of_le (of_decide_eq_true le)
          (below m (number (List.mem_range.mp hit))))
      rw [empty,List.length_nil]
      exact .nil
    | succ t ih =>
      rw [next_suffix]
      exact .cons (play j (by omega)) (ih (j+1) (by omega))
  have done := step (rounds h) 0 (Nat.zero_add _)
  have last : 0 < rounds h := Nat.mul_pos hp hp
  have fit := terminal (play (rounds h-1) (by omega))
  rw [Nat.sub_add_cancel last] at fit
  rw [List.filter_eq_self.mpr (by simp),List.length_range] at done
  exact ⟨done,fit⟩

/-- Supply the large-group clause of the signed-order protocol from
the provisional diagrams. The remaining construction works directly
on the glued pieces and the terminal scan retains the frozen links. -/
theorem restart (P : Study n D) (hp : 0 < h)
    (real : Pieces xs) (stack : xs.flatten = p.stack)
    (good : D.good.Sublist (seams xs.reverse))
    (loss : (seams xs.reverse).length ≤ D.good.length+b)
    (accept : Point → Prop)
    (build : ∀ v, ∀ m : v ∈ draw D.ws,
      let G := P v m
      let pieces := fuse G.frozen xs
      Pieces pieces →
      (∀ c ∈ G.rings, ¬ c.links ⊆ G.frozen) → (∀ a ∈ G.gaps, ¬ a.links ⊆ G.frozen) →
      ∃ (layers : Nat → Layer) (after : List Word) (done : List Nat),
        let Q := layers (rounds h)
        layers 0 = resetLayer p pieces ∧
        (∀ j < rounds h, Round n k h r (rack r) (assigned k v j).length
          (layers j) (layers (j+1))) ∧
        Pieces after ∧ Registered Q after done ∧
        (after.flatMap exposed ++ ports G.frozen).Nodup ∧
        ∀ x ∈ Q.states, ∀ extra : Links,
          let joins := seams (arrange after x).reverse
          extra.Sublist joins → joins.length < extra.length+k →
          (ports (extra ++ G.frozen)).Nodup →
          D.ground.Safe (girth h L) (extra ++ G.frozen) → accept (Q.atState x)) :
    ∃ S : Survey n h L k r, ∀ v ∈ draw S.wheels,
      ∃ (pieces : List Word) (t : Nat) (Q : Layer),
      pieces.flatten = p.stack ∧ pieces.length ≤ 1+b+S.opened v ∧ t ≤ rounds h ∧ Q.size ≤ n ∧
      Session n k h r (rack r) t k (resetLayer p pieces) Q ∧ Exposes h L k Q accept := by
  refine ⟨survey hp P,?_⟩
  intro v m
  change v ∈ draw D.ws at m
  let G := P v m
  obtain ⟨eq,ok,cap⟩ := G.fused real good loss
  obtain ⟨layers,after,done,start,play,pieces,reg,slots,next⟩ :=
    build v m ok G.breaks_cycle G.separates
  obtain ⟨run,small⟩ := session D hp m layers play
  rw [start] at run
  refine ⟨_,_,_,eq.trans stack,?_,Nat.le_refl _,small,run,D.ground,G.frozen,after,done,pieces,
    reg,slots,G.safe,next⟩
  change _ ≤ 1+b+charge P v
  rw [charge,dif_pos m]
  exact cap

end BurntLimit.Rate.Freezing
