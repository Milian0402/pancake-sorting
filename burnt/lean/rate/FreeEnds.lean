import rate.LocalInput

/-!
A link within a free row can meet only its terminal and one neighboring
sender. The mountain condition rules out competing links on opposite
sides. The signs of the sender visits exclude a prescribed contact.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Payment Wiring Timing Dependencies

variable {u : Word} {dir : Nat → Bool} {z : Nat} {i j p q : Int}

def Direct (u : Word) (dir : Nat → Bool) (z : Nat) (i j : Int) : Prop :=
  0 < i ∧ i < j ∧ i.natAbs ∈ u.map Int.natAbs ∧ j.natAbs ∈ u.map Int.natAbs ∧
  (∀ k ∈ u.map visitIndex, visitIndex i < k → k < visitIndex j → False) ∧
  (visitIndex i ≠ z → dir (visitIndex i) = false) ∧
  (visitIndex j ≠ z → dir (visitIndex j) = true)

theorem Direct.indices (h : Direct u dir z i j) :
    visitIndex i ∈ u.map visitIndex ∧ visitIndex j ∈ u.map visitIndex ∧
    visitIndex i < visitIndex j := by
  obtain ⟨pos,lt,l,r,_⟩ := h
  have lift (x : Int) (m : x.natAbs ∈ u.map Int.natAbs) : visitIndex x ∈ u.map visitIndex := by
    obtain ⟨a,m,eq⟩ := List.mem_map.mp m
    exact List.mem_map.mpr ⟨a,m,by simp [visitIndex,eq]⟩
  exact ⟨lift _ l,lift _ r,by unfold visitIndex; omega⟩

theorem Direct.pinned (h : Direct u dir z i j)
    (mountain : ∀ x ∈ u.map visitIndex, ∀ y ∈ u.map visitIndex,
      visitIndex i ≤ x → x < y → y ≤ visitIndex j →
      x ≠ z → y ≠ z → dir x = false → dir y = true → False) :
    visitIndex i = z ∨ visitIndex j = z := by
  obtain ⟨l,r,lt⟩ := h.indices
  obtain ⟨_,_,_,_,_,left,right⟩ := h
  by_cases a : visitIndex i = z
  · exact .inl a
  exact .inr (Classical.byContradiction (fun b =>
    mountain _ l _ r (Nat.le_refl _) lt (Nat.le_refl _) a b (left a) (right b)))

theorem Direct.unique (_now : z ∈ u.map visitIndex)
    (h1 : Direct u dir z i j) (h2 : Direct u dir z p q)
    (mountain : ∀ x ∈ u.map visitIndex, ∀ y ∈ u.map visitIndex,
      min (visitIndex i) (visitIndex p) ≤ x → x < y →
      y ≤ max (visitIndex j) (visitIndex q) →
      x ≠ z → y ≠ z → dir x = false → dir y = true → False) :
    i = p ∧ j = q := by
  have first := h1.pinned (fun x mx y my l m r =>
    mountain x mx y my (by omega) m (by omega))
  have second := h2.pinned (fun x mx y my l m r =>
    mountain x mx y my (by omega) m (by omega))
  obtain ⟨mi,mj,ij⟩ := h1.indices
  obtain ⟨mp,mq,pq⟩ := h2.indices
  obtain ⟨pi,_,_,_,gap1,li,rj⟩ := h1
  obtain ⟨pp,_,_,_,gap2,lp,rq⟩ := h2
  have eq : visitIndex i = visitIndex p ∧ visitIndex j = visitIndex q := by
    rcases first with a|a <;> rcases second with b|b
    · have h : ¬ visitIndex q < visitIndex j := gap1 _ mq (by omega)
      have g : ¬ visitIndex j < visitIndex q := gap2 _ mj (by omega)
      omega
    · exact (mountain _ mp _ mj (by omega) (by omega) (by omega)
        (by omega) (by omega) (lp (by omega)) (rj (by omega))).elim
    · exact (mountain _ mi _ mq (by omega) (by omega) (by omega)
        (by omega) (by omega) (li (by omega)) (rq (by omega))).elim
    · have h : ¬ visitIndex i < visitIndex p := fun l => gap1 _ mp l (by omega)
      have g : ¬ visitIndex p < visitIndex i := fun l => gap2 _ mi l (by omega)
      omega
  unfold visitIndex at eq ij pq
  omega

variable {qs : List Link}

private theorem first_source {m n : Int} {ls : List Nat}
    (edge : (m,n) ∈ directed ((ls ++ [z]).map (senderName dir))) :
    visitIndex m ∈ ls ∧ senderName dir (visitIndex m) = m := by
  induction ls with
  | nil => contradiction
  | cons x ls ih =>
    cases ls with
    | nil =>
      obtain ⟨eq,_⟩ := Prod.mk.inj (List.mem_singleton.mp edge)
      simp [eq]
    | cons y ls =>
      rcases List.mem_cons.mp edge with h|m
      · obtain ⟨eq,_⟩ := Prod.mk.inj h
        simp [eq]
      obtain ⟨mem,eq⟩ := ih m
      exact ⟨.tail _ mem,eq⟩

theorem Direct.safe (h : Direct ((Wiring.red qs z).map (senderName dir)) dir z i j)
    (off : z ∉ qs.map Link.src) :
    (-i,-j) ∉ directed ((Wiring.red qs z).map (senderName dir)) ∧
    (j,i) ∉ directed ((Wiring.red qs z).map (senderName dir)) := by
  obtain ⟨pos,lt,_,_,_,left,right⟩ := h
  constructor
  · intro edge
    obtain ⟨m,eq⟩ := first_source edge
    rw [show visitIndex (-i) = visitIndex i by simp [visitIndex]] at m eq
    have facing := left (fun e => off (e ▸ m))
    simp [senderName,PhaseRows.name,facing] at eq
    omega
  · intro edge
    obtain ⟨m,eq⟩ := first_source edge
    have facing := right (fun e => off (e ▸ m))
    simp [senderName,PhaseRows.name,facing] at eq
    omega

theorem Direct.safe_nodup (h : Direct ((Wiring.red qs z).map (senderName dir)) dir z i j)
    (nd : (((Wiring.red qs z).map (senderName dir)).map visitIndex).Nodup) :
    (-i,-j) ∉ directed ((Wiring.red qs z).map (senderName dir)) ∧
    (j,i) ∉ directed ((Wiring.red qs z).map (senderName dir)) := by
  have eq : ((Wiring.red qs z).map (senderName dir)).map visitIndex = Wiring.red qs z := by
    simp [List.map_map,Function.comp_def]
  rw [eq,Wiring.red] at nd
  exact h.safe (fun m => (List.nodup_append.mp nd).2.2 z m z (.head _) rfl)

theorem Direct.safe_whole {b : Board} {keep : List Nat} {x : Nat}
    (h : Direct ((Wiring.red qs z).map (senderName dir)) dir z i j)
    (whole : Whole b keep ⟨x,z,qs⟩) :
    (-i,-j) ∉ directed ((Wiring.red qs z).map (senderName dir)) ∧
    (j,i) ∉ directed ((Wiring.red qs z).map (senderName dir)) := by
  have off {x z : Nat} {qs : List Link} (path : StringOf b keep x z qs)
      (sink : Terminal b keep z) : z ∉ qs.map Link.src := by
    induction path with
    | point => simp
    | next edge _ ih =>
      intro m
      rcases List.mem_cons.mp m with eq|hit
      · dsimp only at eq
        exact sink ⟨_,_,eq.symm ▸ edge⟩
      exact ih sink hit
  exact h.safe (off whole.walk whole.sink)

end BurntLimit.Rate.Input
