import Selection
import Seams

/-!
Arbitrary signed gap orders. The induction parameter is the remaining
number of boundary colors that could possibly be added. In particular
the cost per batch does not depend on the number of copies.
-/
namespace BurntLimit.Tiles
open Centers.Projection Batching Orbit

variable {k : Nat} {π : Word}

private theorem advance {g : Board} {σ : Nat → Nat} {m : Nat → Bool}
    (h : Good g k) (s : layout g π = (join g k).map (paint σ))
    (marks : Marks g k (orbit (ends (join g k)) σ) σ m) :
    Stable (grow g m) k π (next (orbit (ends (join g k)) σ)) := by
  unfold Stable
  rw [layout_grow,s,join_grow,growth_relabel _ m (orbit_fixed _ σ)]
  exact (cancel h _ m (m ∘ σ) marks.diff).symm

private theorem search (v : (π.map Int.natAbs).Perm (labels k))
    (fuel : Nat) {g : Board} {o : Nat → Nat} {xs : List Port}
    (good : Good g k) (fixed : Stable g k π o) (seen : Seen g k o xs)
    (room : 2*k ≤ xs.length + fuel) :
    ∃ p : Pattern k π, (join p.slots k).length ≤ 2*((join g k).length * 3^fuel) := by
  induction fuel using Nat.strongRecOn generalizing g o xs with
  | ind fuel ih =>
    obtain ⟨σ,step,perm⟩ := motion good v
    let u := orbit (ends (join g k)) σ
    have same : ConstantOn (ends (join g k)) σ u := orbit_fixed _ _
    rcases Branches.assign (u ∘ tip g) (List.range k) with ⟨f,serves⟩|⟨ys,cycle⟩
    · obtain ⟨p,hp⟩ := finish good v (fixed_stable step same) serves
      have pos : 0 < 3^fuel := Nat.pow_pos (by decide)
      exact ⟨p, Nat.le_trans (Nat.le_of_eq hp) (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ pos))⟩
    · obtain ⟨m,marks⟩ := mark_cycle good perm cycle
      obtain ⟨zs,larger,size⟩ := (seen.refine (fixed.fixed step)).more good marks
      have bound := larger.bound
      obtain _|n := fuel
      · omega
      obtain ⟨p,hp⟩ := ih n (by omega) (grow_good good m) (advance good step marks) larger (by omega)
      refine ⟨p,Nat.le_trans hp (Nat.mul_le_mul_left _ ?_)⟩
      calc
        _ ≤ 3*(join g k).length * 3^n := Nat.mul_le_mul_right _ (grow_length g k m)
        _ = _ := by rw [Nat.pow_succ,Nat.mul_comm 3,Nat.mul_assoc,Nat.mul_comm 3]

/-- Qin, Sun and Wang's tile bound, expressed as a budget of two slots
per tile. The bottom gap need not be fixed. -/
theorem general_pattern (v : (π.map Int.natAbs).Perm (labels k)) :
    ∃ p : Pattern k π, (join p.slots k).length ≤ 2*((k+1)*3^(2*k)) := by
  obtain ⟨σ,step,_⟩ := motion (seed_good k) v
  have fixed := fixed_stable step (orbit_fixed _ σ)
  have seen : Seen seed k (orbit (ends (join seed k)) σ) [] :=
    ⟨List.nil_subset _,by simp⟩
  have result := search v (2*k) (seed_good k) fixed seen (by simp)
  rw [seed_length] at result
  exact result

theorem display_names (bs : List Band) :
    (gaps (display bs)).map Int.natAbs = labels bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (bs.length + 2) :: (gaps (b.tokens ++ display bs)).map Int.natAbs = _
    rw [gaps_append,b.closed,List.nil_append,ih,List.length_cons,labels_succ]

/-- Every realization, regardless of arity, has a fixed preparation
budget for arbitrarily many compatible copies in the prescribed columns. -/
theorem any_batch {out : Int → Int} {w : Word} {bs : List Band} {q : Tape}
    (run : Run out w (display bs) q) (ids : List Nat) :
    let N := (bs.length+1)*3^(2*bs.length)
    ∃ r : Rack, r.length ≤ 2*N ∧ r.Pairwise (fun a b => a.1.1 ≤ b.1.1) ∧
      (loads r).Perm (ids.flatMap (fun i => demands i bs.length)) ∧
      ∀ d o visits, Compatible bs.length (gaps q) ids d o visits →
      ∀ us : List (List Word), (us.map key).Perm ((contents d r).map key) →
      ∀ xs, Visible us.flatten xs →
      ∃ (dst : Word) (t : Nat) (damage extra : Ledger.Edges),
        Path xs dst ((ids.map visits).flatten.length + t) ∧ t ≤ 4*N ∧ damage.length ≤ 8*N ∧
        (bonds dst ++ (ids.map visits).flatMap (openings o) ++ damage).Perm
          (bonds xs ++ (ids.map visits).flatMap (internal o) ++ extra) := by
  have valid := run.perm.symm
  rw [display_names] at valid
  obtain ⟨p,h⟩ := general_pattern valid
  obtain ⟨r,len,grouped,inv,ready⟩ := p.columns_plan ids
  dsimp only
  refine ⟨r,by omega,grouped,inv,?_⟩
  intro d o visits same us perm xs vis
  obtain ⟨dst,t,damage,extra,path,cost,lost,balance⟩ :=
    (ready d o visits same us perm).execute vis
  exact ⟨dst,t,damage,extra,path,by omega,by omega,balance⟩

end BurntLimit.Tiles
