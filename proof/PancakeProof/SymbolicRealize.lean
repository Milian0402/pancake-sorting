import PancakeProof.SymbolicCore

/-!
Concrete realization semantics `Realizes n pi st` connecting symbolic states `SymState`
to concrete permutations `pi`, together with soundness proofs for:
- `wellFormed` reflection lemmas (`memNat`, `hasEdge`, `listNodupNat`, `edgeDeg`, `initCap`)
- `env_inj`: distinct tracked endpoint IDs map to distinct concrete values `< n`
- `impossibleAdjacent_sound`: adjacent declared edge contradicts `NoAdjBoundary`
- `closedComp_covers_all`: any saturated closed component covers all of `{0..n-1}`
- `impossibleCycle_sound`: proper subcycles and adjacent spanning cycles are impossible
- `terminal3Run_sound`: the unique 3-run Case-3 empty-Y spanning cycle sorts in ≤ 7 flips
-/

namespace Pancake.Proof

open Pancake.Standalone13_8

/-! ### Episode outcome target predicates -/

/-- Direct finish bound: `pi` sorts directly to `List.range n` with `8 * flips.length ≤ Phi + 9`. -/
def FinishBound (n : Nat) (pi : List Nat) : Prop :=
  ∃ flips : List Nat,
    applyFlips flips pi = List.range n ∧
    8 * flips.length ≤ phiPerm n pi + 9

/-- A paying concrete episode strictly reduces the maximal-run count and satisfies
    the exact `(13, 17, 8)` potential inequality `8 * flips.length + Phi' ≤ Phi`. -/
def PayingStep (n : Nat) (pi : List Nat) : Prop :=
  ∃ flips : List Nat,
    let pi' := applyFlips flips pi
    (maximalRuns n pi').length < (maximalRuns n pi).length ∧
    C * flips.length + phiPerm n pi' ≤ phiPerm n pi

/-- A tight paying episode additionally guarantees `FinishBound n pi` whenever it lands
    on a single maximal cyclic run (`m' = 1`). -/
def TightPayingStep (n : Nat) (pi : List Nat) : Prop :=
  ∃ flips : List Nat,
    let pi' := applyFlips flips pi
    (maximalRuns n pi').length < (maximalRuns n pi).length ∧
    C * flips.length + phiPerm n pi' ≤ phiPerm n pi ∧
    ((maximalRuns n pi').length = 1 → FinishBound n pi)

/-- An episode either makes a paying step or directly terminates a 3-run Case-3
    empty-Y stack (`Phi = A + 2*B = 47`) in ≤ 7 flips. -/
def EpisodeOutcome (n : Nat) (pi : List Nat) : Prop :=
  PayingStep n pi ∨
  (∃ flips : List Nat, flips.length ≤ 7 ∧ applyFlips flips pi = List.range n ∧
    phiPerm n pi = A + 2 * B)

/-- Tight episode outcome: either a `TightPayingStep` or a direct `FinishBound`. -/
def TightEpisodeOutcome (n : Nat) (pi : List Nat) : Prop :=
  TightPayingStep n pi ∨ FinishBound n pi

/-! ### Boolean-to-Prop reflection lemmas for `SymbolicCore` -/

theorem natBeq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  Iff.of_eq Nat.beq_eq

theorem getLast_append_singleton (xs : List α) (y : α) :
    (xs ++ [y]).getLast (by simp) = y := by
  simp

theorem getLast_cons_append_singleton (x y : α) (mid : List α) :
    (x :: mid ++ [y]).getLast (List.cons_ne_nil _ _) = y :=
  getLast_append_singleton (x :: mid) y

theorem natBeq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h heq; subst heq; simp at h
  · intro hne
    cases hb : Nat.beq a b
    · rfl
    · exact False.elim (hne (Nat.beq_eq.mp hb))

theorem memNat_eq_true_iff (xs : List Nat) (x : Nat) :
    memNat xs x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memNat]
  | cons a rest ih =>
    simp only [memNat]
    by_cases h : a = x
    · subst h; simp
    · have hb : Nat.beq a x = false := (natBeq_false_iff a x).mpr h
      simp [hb, ih, Ne.symm h]

theorem listNodupNat_eq_true_iff (xs : List Nat) :
    listNodupNat xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [listNodupNat]
  | cons a rest ih =>
    simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hmem => ?_, ih.mp h2⟩
      have := (memNat_eq_true_iff rest a).mpr hmem
      rw [h1] at this; cases this
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ih.mpr h2⟩
      cases hm : memNat rest a
      · rfl
      · exact False.elim (h1 ((memNat_eq_true_iff rest a).mp hm))

theorem hasEdgePair_eq_true_iff (edges : List (Nat × Nat)) (u v : Nat) :
    hasEdgePair edges u v = true ↔ (u, v) ∈ edges := by
  induction edges with
  | nil => simp [hasEdgePair]
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    simp only [hasEdgePair]
    by_cases h : a = u ∧ b = v
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hb : (Nat.beq a u && Nat.beq b v) = false := by
        cases h1 : Nat.beq a u <;> cases h2 : Nat.beq b v
        · rfl
        · rfl
        · rfl
        · exfalso; exact h ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩
      simp only [hb, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, Prod.mk.injEq]
      constructor
      · exact Or.inr
      · rintro (heq | hm)
        · exact False.elim (h ⟨heq.1.symm, heq.2.symm⟩)
        · exact hm

theorem normEdge_eq (u v : Nat) :
    normEdge u v = if u < v then (u, v) else (v, u) := by
  unfold normEdge
  by_cases h : u < v
  · have hb : Nat.blt u v = true := Nat.blt_eq.mpr h
    simp [hb, h]
  · have hb : Nat.blt u v = false := by
      cases h' : Nat.blt u v
      · rfl
      · exact False.elim (h (Nat.blt_eq.mp h'))
    simp [hb, h]

theorem hasEdge_eq_true_iff (edges : List (Nat × Nat)) (u v : Nat) :
    hasEdge edges u v = true ↔ normEdge u v ∈ edges := by
  unfold hasEdge
  rw [normEdge_eq]
  by_cases h : u < v
  · have hb : Nat.blt u v = true := Nat.blt_eq.mpr h
    simp [hb, h, hasEdgePair_eq_true_iff]
  · have hb : Nat.blt u v = false := by
      cases h' : Nat.blt u v
      · rfl
      · exact False.elim (h (Nat.blt_eq.mp h'))
    simp [hb, h, hasEdgePair_eq_true_iff]

theorem hasEdge_symm (edges : List (Nat × Nat)) (u v : Nat) :
    hasEdge edges u v = hasEdge edges v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · cases h : hasEdge edges u v <;> cases h2 : hasEdge edges v u
    · rfl
    · exfalso
      have hm := (hasEdge_eq_true_iff edges v u).mp h2
      have hne : normEdge v u = normEdge u v := by
        rw [normEdge_eq, normEdge_eq]
        split <;> split <;> first | rfl | omega
      rw [hne] at hm
      have ht := (hasEdge_eq_true_iff edges u v).mpr hm
      rw [h] at ht; cases ht
    · exfalso
      have hm := (hasEdge_eq_true_iff edges u v).mp h
      have hne : normEdge u v = normEdge v u := by
        rw [normEdge_eq, normEdge_eq]
        split <;> split <;> first | rfl | omega
      rw [hne] at hm
      have ht := (hasEdge_eq_true_iff edges v u).mpr hm
      rw [h2] at ht; cases ht
    · rfl

theorem listNodupEdge_eq_true_iff (edges : List (Nat × Nat)) :
    listNodupEdge edges = true ↔ edges.Nodup := by
  induction edges with
  | nil => simp [listNodupEdge]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [listNodupEdge, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hmem => ?_, ih.mp h2⟩
      have := (hasEdgePair_eq_true_iff rest u v).mpr hmem
      rw [h1] at this; cases this
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ih.mpr h2⟩
      cases hm : hasEdgePair rest u v
      · rfl
      · exact False.elim (h1 ((hasEdgePair_eq_true_iff rest u v).mp hm))

theorem tokContains_eq_true_iff (t : SymTok) (ep : Nat) :
    tokContains t ep = true ↔
      (∃ a, t = .sing a ∧ a = ep) ∨ (∃ l r, t = .blk l r ∧ (l = ep ∨ r = ep)) := by
  cases t with
  | gap => simp [tokContains]
  | sing a =>
    simp only [tokContains, natBeq_true_iff]
    constructor
    · intro h; exact Or.inl ⟨a, rfl, h⟩
    · rintro (⟨_, h1, h2⟩ | ⟨_, _, h1, _⟩)
      · cases h1; exact h2
      · cases h1
  | blk l r =>
    simp only [tokContains, Bool.or_eq_true, natBeq_true_iff]
    constructor
    · intro h; exact Or.inr ⟨l, r, rfl, h⟩
    · rintro (⟨_, h1, _⟩ | ⟨_, _, h1, h2⟩)
      · cases h1
      · cases h1; exact h2

theorem sameToken_eq_true_iff (tokens : List SymTok) (u v : Nat) :
    sameToken tokens u v = true ↔
      ∃ t ∈ tokens, tokContains t u = true ∧ tokContains t v = true := by
  induction tokens with
  | nil => simp [sameToken]
  | cons t rest ih =>
    simp only [sameToken]
    by_cases h : tokContains t u = true ∧ tokContains t v = true
    · simp only [h.1, h.2, Bool.and_self, ↓reduceIte, true_iff]
      exact ⟨t, List.mem_cons_self .., h.1, h.2⟩
    · have hb : (tokContains t u && tokContains t v) = false := by
        cases h1 : tokContains t u <;> cases h2 : tokContains t v
        · rfl
        · rfl
        · rfl
        · exact False.elim (h ⟨h1, h2⟩)
      simp only [hb, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨t', ht', hu, hv⟩; exact ⟨t', List.mem_cons_of_mem _ ht', hu, hv⟩
      · rintro ⟨t', ht', hu, hv⟩
        cases ht' with
        | head => exact False.elim (h ⟨hu, hv⟩)
        | tail _ hm => exact ⟨t', hm, hu, hv⟩

theorem mem_tokenIds_iff (tokens : List SymTok) (ep : Nat) :
    ep ∈ tokenIds tokens ↔ ∃ t ∈ tokens, tokContains t ep = true := by
  induction tokens with
  | nil => simp [tokenIds]
  | cons t rest ih =>
    cases t with
    | gap =>
      simp only [tokenIds, ih, List.mem_cons]
      constructor
      · rintro ⟨t', ht', hc⟩; exact ⟨t', Or.inr ht', hc⟩
      · rintro ⟨t', rfl | ht', hc⟩
        · simp [tokContains] at hc
        · exact ⟨t', ht', hc⟩
    | sing a =>
      simp only [tokenIds, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨t', ht', hc⟩)
        · exact ⟨.sing ep, Or.inl rfl, by simp [tokContains]⟩
        · exact ⟨t', Or.inr ht', hc⟩
      · rintro ⟨t', rfl | ht', hc⟩
        · simp only [tokContains, natBeq_true_iff] at hc; exact Or.inl hc.symm
        · exact Or.inr ⟨t', ht', hc⟩
    | blk l r =>
      simp only [tokenIds, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | ⟨t', ht', hc⟩)
        · exact ⟨.blk ep r, Or.inl rfl, by simp [tokContains]⟩
        · exact ⟨.blk l ep, Or.inl rfl, by simp [tokContains]⟩
        · exact ⟨t', Or.inr ht', hc⟩
      · rintro ⟨t', rfl | ht', hc⟩
        · simp only [tokContains, Bool.or_eq_true, natBeq_true_iff] at hc
          rcases hc with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨t', ht', hc⟩)

theorem tokenIds_stripGaps (tokens : List SymTok) :
    tokenIds (stripGaps tokens) = tokenIds tokens := by
  induction tokens with
  | nil => rfl
  | cons t rest ih =>
    cases t <;> simp [stripGaps, tokenIds, ih]

theorem numTracked_stripGaps (tokens : List SymTok) :
    numTracked (stripGaps tokens) = numTracked tokens := by
  induction tokens with
  | nil => rfl
  | cons t rest ih =>
    cases t <;> simp [stripGaps, numTracked, ih]

theorem initCap_stripGaps (tokens : List SymTok) (ep : Nat) :
    initCap (stripGaps tokens) ep = initCap tokens ep := by
  induction tokens with
  | nil => rfl
  | cons t rest ih =>
    cases t <;> simp [stripGaps, initCap, ih]

theorem sameToken_stripGaps (tokens : List SymTok) (u v : Nat) :
    sameToken (stripGaps tokens) u v = sameToken tokens u v := by
  induction tokens with
  | nil => rfl
  | cons t rest ih =>
    cases t <;> simp [stripGaps, sameToken, tokContains, ih]

theorem initCap_of_sing {tokens : List SymTok} {a : Nat}
    (hnd : (tokenIds tokens).Nodup) (hmem : .sing a ∈ tokens) :
    initCap tokens a = 2 := by
  induction tokens with
  | nil => cases hmem
  | cons t rest ih =>
    cases t with
    | gap =>
      cases hmem with
      | tail _ hm => exact ih hnd hm
    | sing b =>
      simp only [tokenIds, List.nodup_cons] at hnd
      cases hmem with
      | head => simp [initCap]
      | tail _ hm =>
        have ha_in : a ∈ tokenIds rest := (mem_tokenIds_iff rest a).mpr ⟨.sing a, hm, by simp [tokContains]⟩
        have hne : b ≠ a := fun heq => hnd.1 (heq ▸ ha_in)
        have hbf : Nat.beq b a = false := (natBeq_false_iff b a).mpr hne
        simp [initCap, hbf, ih hnd.2 hm]
    | blk l r =>
      simp only [tokenIds, List.nodup_cons] at hnd
      cases hmem with
      | tail _ hm =>
        have ha_in : a ∈ tokenIds rest := (mem_tokenIds_iff rest a).mpr ⟨.sing a, hm, by simp [tokContains]⟩
        have hnel : l ≠ a := fun heq => hnd.1 (List.mem_cons_of_mem r (heq ▸ ha_in))
        have hner : r ≠ a := fun heq => hnd.2.1 (heq ▸ ha_in)
        have hfl : Nat.beq l a = false := (natBeq_false_iff l a).mpr hnel
        have hfr : Nat.beq r a = false := (natBeq_false_iff r a).mpr hner
        simp [initCap, hfl, hfr, ih hnd.2.2 hm]

theorem initCap_of_blk {tokens : List SymTok} {l r ep : Nat}
    (hnd : (tokenIds tokens).Nodup) (hmem : .blk l r ∈ tokens) (hep : ep = l ∨ ep = r) :
    initCap tokens ep = 1 := by
  induction tokens with
  | nil => cases hmem
  | cons t rest ih =>
    cases t with
    | gap =>
      cases hmem with
      | tail _ hm => exact ih hnd hm
    | sing b =>
      simp only [tokenIds, List.nodup_cons] at hnd
      cases hmem with
      | tail _ hm =>
        have hep_in : ep ∈ tokenIds rest :=
          (mem_tokenIds_iff rest ep).mpr ⟨.blk l r, hm, by rcases hep with rfl | rfl <;> simp [tokContains]⟩
        have hne : b ≠ ep := fun heq => hnd.1 (heq ▸ hep_in)
        have hbf : Nat.beq b ep = false := (natBeq_false_iff b ep).mpr hne
        simp [initCap, hbf, ih hnd.2 hm]
    | blk l' r' =>
      simp only [tokenIds, List.nodup_cons] at hnd
      cases hmem with
      | head =>
        rcases hep with rfl | rfl <;> simp [initCap]
      | tail _ hm =>
        have hep_in : ep ∈ tokenIds rest :=
          (mem_tokenIds_iff rest ep).mpr ⟨.blk l r, hm, by rcases hep with rfl | rfl <;> simp [tokContains]⟩
        have hnel : l' ≠ ep := fun heq => hnd.1 (List.mem_cons_of_mem r' (heq ▸ hep_in))
        have hner : r' ≠ ep := fun heq => hnd.2.1 (heq ▸ hep_in)
        have hfl : Nat.beq l' ep = false := (natBeq_false_iff l' ep).mpr hnel
        have hfr : Nat.beq r' ep = false := (natBeq_false_iff r' ep).mpr hner
        simp [initCap, hfl, hfr, ih hnd.2.2 hm]

/-! ### Unpacking `wellFormed st = true` -/

structure WFState (st : SymState) : Prop where
  ntracked : 2 ≤ numTracked st.tokens
  ids_lt   : ∀ id ∈ tokenIds st.tokens, id < st.nextId
  ids_nd   : (tokenIds st.tokens).Nodup
  edges_nd : st.edges.Nodup
  edges_ok : ∀ e ∈ st.edges, e.1 < e.2 ∧ e.1 ∈ tokenIds st.tokens ∧
               e.2 ∈ tokenIds st.tokens ∧ sameToken st.tokens e.1 e.2 = false
  deg_le   : ∀ id ∈ tokenIds st.tokens, edgeDeg st.edges id ≤ initCap st.tokens id

theorem wellFormed_iff (st : SymState) :
    wellFormed st = true ↔ WFState st := by
  unfold wellFormed
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Nat.blt_eq,
             listNodupNat_eq_true_iff, listNodupEdge_eq_true_iff,
             memNat_eq_true_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨h1, h2, h3, h4, ?_, h6⟩
    intro e he
    have := h5 e he
    rcases e with ⟨u, v⟩
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · intro h
    refine ⟨⟨⟨⟨⟨h.ntracked, h.ids_lt⟩, h.ids_nd⟩, h.edges_nd⟩, ?_⟩, h.deg_le⟩
    intro e he
    rcases e with ⟨u, v⟩
    have := h.edges_ok (u, v) he
    exact ⟨⟨⟨this.1, this.2.1⟩, this.2.2.1⟩, this.2.2.2⟩

/-! ### Edge-degree witness extraction lemmas -/

/-- If `edgeDeg edges ep ≥ 1` and every edge `(u, v)` has `u < v`, then there exists
    an edge `(u, v) ∈ edges` incident to `ep` with other endpoint `v ≠ ep`. -/
theorem exists_neighbor_of_edgeDeg_pos {edges : List (Nat × Nat)} {ep : Nat}
    (hlt : ∀ e ∈ edges, e.1 < e.2) (hpos : 1 ≤ edgeDeg edges ep) :
    ∃ other, other ≠ ep ∧ normEdge ep other ∈ edges := by
  induction edges with
  | nil => simp [edgeDeg] at hpos
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    have huv : u < v := hlt (u, v) (List.mem_cons_self ..)
    by_cases hu : u = ep
    · subst hu
      refine ⟨v, by omega, ?_⟩
      rw [normEdge_eq]
      simp [huv]
    · by_cases hv : v = ep
      · subst hv
        refine ⟨u, by omega, ?_⟩
        rw [normEdge_eq]
        have hnot : ¬ v < u := by omega
        simp [hnot]
      · have hfu : Nat.beq u ep = false := (natBeq_false_iff u ep).mpr hu
        have hfv : Nat.beq v ep = false := (natBeq_false_iff v ep).mpr hv
        simp only [edgeDeg, hfu, hfv, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
        rcases ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hpos with ⟨w, hne, hm⟩
        exact ⟨w, hne, List.mem_cons_of_mem _ hm⟩

/-- If `edgeDeg edges ep ≥ 2` and `edges.Nodup` with `u < v` for all `(u, v) ∈ edges`,
    then there exist TWO DISTINCT neighbors `w1 ≠ w2` of `ep` in `edges`. -/
theorem exists_two_neighbors_of_edgeDeg_ge_two {edges : List (Nat × Nat)} {ep : Nat}
    (hnd : edges.Nodup) (hlt : ∀ e ∈ edges, e.1 < e.2) (hge : 2 ≤ edgeDeg edges ep) :
    ∃ w1 w2, w1 ≠ w2 ∧ w1 ≠ ep ∧ w2 ≠ ep ∧ normEdge ep w1 ∈ edges ∧ normEdge ep w2 ∈ edges := by
  induction edges with
  | nil => simp [edgeDeg] at hge
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    have huv : u < v := hlt (u, v) (List.mem_cons_self ..)
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hnot_in : (u, v) ∉ rest := (List.nodup_cons.mp hnd).1
    have hlt_r : ∀ x ∈ rest, x.1 < x.2 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    by_cases hu : u = ep
    · subst hu
      have hne_vu : Nat.beq v u = false := (natBeq_false_iff v u).mpr (by omega)
      have hself : Nat.beq u u = true := (natBeq_true_iff u u).mpr rfl
      simp only [edgeDeg, hself, ↓reduceIte, hne_vu, Bool.false_eq_true, Nat.add_zero] at hge
      have hpos : 1 ≤ edgeDeg rest u := by omega
      rcases exists_neighbor_of_edgeDeg_pos hlt_r hpos with ⟨w2, hw2_ne, hw2_mem⟩
      have hne12 : v ≠ w2 := by
        intro heq; subst heq
        rw [normEdge_eq] at hw2_mem
        simp only [huv, ↓reduceIte] at hw2_mem
        exact hnot_in hw2_mem
      refine ⟨v, w2, hne12, by omega, hw2_ne, ?_, List.mem_cons_of_mem _ hw2_mem⟩
      rw [normEdge_eq]; simp [huv]
    · by_cases hv : v = ep
      · subst hv
        have hne_uv : Nat.beq u v = false := (natBeq_false_iff u v).mpr (by omega)
        have hself : Nat.beq v v = true := (natBeq_true_iff v v).mpr rfl
        simp only [edgeDeg, hne_uv, Bool.false_eq_true, ↓reduceIte, hself, Nat.zero_add] at hge
        have hpos : 1 ≤ edgeDeg rest v := by omega
        rcases exists_neighbor_of_edgeDeg_pos hlt_r hpos with ⟨w2, hw2_ne, hw2_mem⟩
        have hne12 : u ≠ w2 := by
          intro heq; subst heq
          rw [normEdge_eq] at hw2_mem
          have hnot : ¬ v < u := by omega
          simp only [hnot, ↓reduceIte] at hw2_mem
          exact hnot_in hw2_mem
        refine ⟨u, w2, hne12, by omega, hw2_ne, ?_, List.mem_cons_of_mem _ hw2_mem⟩
        rw [normEdge_eq]
        have hnot : ¬ v < u := by omega
        simp [hnot]
      · have hfu : Nat.beq u ep = false := (natBeq_false_iff u ep).mpr hu
        have hfv : Nat.beq v ep = false := (natBeq_false_iff v ep).mpr hv
        simp only [edgeDeg, hfu, hfv, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hge
        rcases ih hnd_r hlt_r hge with ⟨w1, w2, h12, h1e, h2e, hm1, hm2⟩
        exact ⟨w1, w2, h12, h1e, h2e, List.mem_cons_of_mem _ hm1, List.mem_cons_of_mem _ hm2⟩

/-! ### Concrete realization semantics `Realization` / `Realizes` -/

/-- A single symbolic token `tok` matches a concrete list of maximal runs `seg`
    under endpoint valuation `env`. -/
def TokMatches (env : Nat → Nat) : SymTok → List (List Nat) → Prop
  | .gap, _ => True
  | .sing a, seg => seg = [[env a]]
  | .blk l r, seg => ∃ mid : List Nat, seg = [env l :: mid ++ [env r]]

/-- Pointwise alignment between symbolic tokens and concrete run-list segments. -/
def SegsMatch (env : Nat → Nat) : List SymTok → List (List (List Nat)) → Prop
  | [], [] => True
  | t :: ts, s :: ss => TokMatches env t s ∧ SegsMatch env ts ss
  | _, _ => False

/-- A concrete realization of symbolic state `st` on permutation `pi`. -/
structure Realization (n : Nat) (pi : List Nat) (st : SymState) where
  env    : Nat → Nat
  segs   : List (List (List Nat))
  hmatch : SegsMatch env st.tokens segs
  hruns  : segs.flatten = maximalRuns n pi
  hedges : ∀ e ∈ st.edges, cycAdj n (env e.1) (env e.2)

def Realizes (n : Nat) (pi : List Nat) (st : SymState) : Prop :=
  Nonempty (Realization n pi st)

theorem segsMatch_append {env : Nat → Nat} {ts1 ts2 : List SymTok} {ss1 ss2 : List (List (List Nat))}
    (h1 : SegsMatch env ts1 ss1) (h2 : SegsMatch env ts2 ss2) :
    SegsMatch env (ts1 ++ ts2) (ss1 ++ ss2) := by
  induction ts1 generalizing ss1 with
  | nil =>
    cases ss1 with
    | nil => exact h2
    | cons _ _ => exact False.elim h1
  | cons t ts ih =>
    cases ss1 with
    | nil => exact False.elim h1
    | cons s ss => exact ⟨h1.1, ih h1.2⟩

theorem segsMatch_env_agree {env1 env2 : Nat → Nat} {ts : List SymTok} {ss : List (List (List Nat))}
    (h : SegsMatch env1 ts ss) (hagree : ∀ id ∈ tokenIds ts, env1 id = env2 id) :
    SegsMatch env2 ts ss := by
  induction ts generalizing ss with
  | nil =>
    cases ss with
    | nil => trivial
    | cons _ _ => exact False.elim h
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim h
    | cons s srest =>
      rcases h with ⟨ht, hr⟩
      constructor
      · cases t with
        | gap => trivial
        | sing a =>
          have ha : env1 a = env2 a := hagree a (by simp [tokenIds])
          simpa [TokMatches, ha] using ht
        | blk l r =>
          have hl : env1 l = env2 l := hagree l (by simp [tokenIds])
          have hr' : env1 r = env2 r := hagree r (by simp [tokenIds])
          simpa [TokMatches, hl, hr'] using ht
      · apply ih hr
        intro id hid
        apply hagree id
        cases t <;> simp [tokenIds, hid]

/-- Every endpoint ID in `tokenIds ts` maps to an element of `ss.flatten.flatten`. -/
theorem segsMatch_mem_flatten {env : Nat → Nat} {ts : List SymTok} {ss : List (List (List Nat))}
    (h : SegsMatch env ts ss) {id : Nat} (hid : id ∈ tokenIds ts) :
    env id ∈ ss.flatten.flatten := by
  induction ts generalizing ss with
  | nil => cases hid
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim h
    | cons s srest =>
      rcases h with ⟨ht, hrest⟩
      cases t with
      | gap =>
        simp only [tokenIds] at hid
        simp only [List.flatten_cons, List.flatten_append]
        exact List.mem_append_right _ (ih hrest hid)
      | sing a =>
        simp only [TokMatches] at ht
        subst ht
        simp only [tokenIds, List.mem_cons] at hid
        rcases hid with rfl | hmem
        · simp
        · simp only [List.flatten_cons, List.flatten_append]
          exact List.mem_append_right _ (ih hrest hmem)
      | blk l r =>
        rcases ht with ⟨mid, rfl⟩
        simp only [tokenIds, List.mem_cons] at hid
        rcases hid with rfl | rfl | hmem
        · simp
        · simp
        · simp only [List.flatten_cons, List.flatten_append]
          exact List.mem_append_right _ (ih hrest hmem)

theorem realization_env_mem {n : Nat} {pi : List Nat} {st : SymState}
    (r : Realization n pi st) {id : Nat} (hid : id ∈ tokenIds st.tokens) :
    r.env id ∈ pi := by
  have hm := segsMatch_mem_flatten r.hmatch hid
  rwa [r.hruns, maximalRuns_flatten] at hm

theorem realization_env_lt {n : Nat} {pi : List Nat} {st : SymState}
    (hperm : IsPerm n pi) (r : Realization n pi st) {id : Nat} (hid : id ∈ tokenIds st.tokens) :
    r.env id < n :=
  (isPerm_mem_iff hperm _).mp (realization_env_mem r hid)

/-- **Injectivity of `env` on `tokenIds`**: follows automatically from `pi.Nodup`! -/
theorem segsMatch_env_inj {env : Nat → Nat} {ts : List SymTok} {ss : List (List (List Nat))}
    (h : SegsMatch env ts ss) (hnd : ss.flatten.flatten.Nodup)
    {u v : Nat} (hu : u ∈ tokenIds ts) (hv : v ∈ tokenIds ts) (hne : u ≠ v) :
    env u ≠ env v := by
  induction ts generalizing ss with
  | nil => cases hu
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim h
    | cons s srest =>
      rcases h with ⟨ht, hrest⟩
      have hnd_app : (s.flatten ++ srest.flatten.flatten).Nodup := by
        simpa [List.flatten_cons, List.flatten_append] using hnd
      have hnd_s : s.flatten.Nodup := (List.nodup_append.mp hnd_app).1
      have hnd_rest : srest.flatten.flatten.Nodup := (List.nodup_append.mp hnd_app).2.1
      have hdisj := (List.nodup_append.mp hnd_app).2.2
      cases t with
      | gap =>
        simp only [tokenIds] at hu hv
        exact ih hrest hnd_rest hu hv
      | sing a =>
        simp only [TokMatches] at ht
        subst ht
        simp only [tokenIds, List.mem_cons] at hu hv
        rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
        · exact False.elim (hne rfl)
        · exact hdisj (env u) (by simp) (env v) (segsMatch_mem_flatten hrest hv')
        · exact fun heq => hdisj (env v) (by simp) (env u) (segsMatch_mem_flatten hrest hu') heq.symm
        · exact ih hrest hnd_rest hu' hv'
      | blk l r =>
        rcases ht with ⟨mid, rfl⟩
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hnd_s
        have hlr_ne : env l ≠ env r := by
          have h1 := (List.nodup_cons.mp hnd_s).1
          intro heq; exact h1 (by simp [heq])
        simp only [tokenIds, List.mem_cons] at hu hv
        rcases hu with rfl | rfl | hu' <;> rcases hv with rfl | rfl | hv'
        · exact False.elim (hne rfl)
        · exact hlr_ne
        · exact hdisj (env u) (by simp) (env v) (segsMatch_mem_flatten hrest hv')
        · exact hlr_ne.symm
        · exact False.elim (hne rfl)
        · exact hdisj (env u) (by simp) (env v) (segsMatch_mem_flatten hrest hv')
        · exact fun heq => hdisj (env v) (by simp) (env u) (segsMatch_mem_flatten hrest hu') heq.symm
        · exact fun heq => hdisj (env v) (by simp) (env u) (segsMatch_mem_flatten hrest hu') heq.symm
        · exact ih hrest hnd_rest hu' hv'

theorem realization_env_inj {n : Nat} {pi : List Nat} {st : SymState}
    (hperm : IsPerm n pi) (r : Realization n pi st)
    {u v : Nat} (hu : u ∈ tokenIds st.tokens) (hv : v ∈ tokenIds st.tokens) (hne : u ≠ v) :
    r.env u ≠ r.env v := by
  have hnd : r.segs.flatten.flatten.Nodup := by
    rw [r.hruns, maximalRuns_flatten]
    exact isPerm_nodup hperm
  exact segsMatch_env_inj r.hmatch hnd hu hv hne

/-! ### Soundness of `impossibleAdjacent` -/

theorem noAdjBoundary_suffix {n : Nat} {a b : List (List Nat)}
    (h : NoAdjBoundary n (a ++ b)) : NoAdjBoundary n b := by
  induction a with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    cases xs with
    | nil =>
      cases b with
      | nil => trivial
      | cons _ _ => exact h.2
    | cons _ _ => exact h.2

theorem hasAdjacentEdgeAux_impossible {n : Nat} {env : Nat → Nat}
    {edges : List (Nat × Nat)} {ts : List SymTok} {ss : List (List (List Nat))}
    (hmatch : SegsMatch env ts ss)
    (hedges : ∀ e ∈ edges, cycAdj n (env e.1) (env e.2))
    (hna : NoAdjBoundary n ss.flatten)
    (hadj : hasAdjacentEdgeAux edges ts = true) :
    False := by
  have hedge_adj : ∀ u v, hasEdge edges u v = true → cycAdj n (env u) (env v) := by
    intro u v he
    have hm := (hasEdge_eq_true_iff edges u v).mp he
    have hc := hedges _ hm
    rw [normEdge_eq] at hc
    split at hc
    · exact hc
    · exact cycAdj_symm hc
  induction ts generalizing ss with
  | nil => simp [hasAdjacentEdgeAux] at hadj
  | cons t1 rest ih =>
    cases rest with
    | nil => simp [hasAdjacentEdgeAux] at hadj
    | cons t2 tl =>
      cases ss with
      | nil => exact False.elim hmatch
      | cons s1 srest =>
        cases srest with
        | nil => exact False.elim hmatch.2
        | cons s2 stl =>
          simp only [hasAdjacentEdgeAux, Bool.or_eq_true] at hadj
          rcases hadj with hcur | hnext
          · cases t1 with
            | gap => simp at hcur
            | sing a =>
              simp only [SegsMatch, TokMatches] at hmatch
              rcases hmatch with ⟨rfl, ht2, _⟩
              cases t2 with
              | gap => simp at hcur
              | sing b =>
                subst ht2
                have hcy := hedge_adj a b hcur
                simp only [List.flatten_cons, List.singleton_append] at hna
                exact hna.1 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hcy
              | blk l r =>
                rcases ht2 with ⟨mid, rfl⟩
                have hcy := hedge_adj a l hcur
                simp only [List.flatten_cons, List.singleton_append] at hna
                exact hna.1 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hcy
            | blk l1 r1 =>
              rcases hmatch with ⟨⟨mid1, rfl⟩, ht2, _⟩
              cases t2 with
              | gap => simp at hcur
              | sing b =>
                subst ht2
                have hcy := hedge_adj r1 b hcur
                simp only [List.flatten_cons, List.singleton_append] at hna
                have hne1 : env l1 :: mid1 ++ [env r1] ≠ [] := List.cons_ne_nil _ _
                have hlast : (env l1 :: mid1 ++ [env r1]).getLast hne1 = env r1 :=
                  getLast_cons_append_singleton ..
                have hbad := hna.1 hne1 (List.cons_ne_nil _ _)
                rw [hlast] at hbad
                exact hbad hcy
              | blk l2 r2 =>
                rcases ht2 with ⟨mid2, rfl⟩
                have hcy := hedge_adj r1 l2 hcur
                simp only [List.flatten_cons, List.singleton_append] at hna
                have hne1 : env l1 :: mid1 ++ [env r1] ≠ [] := List.cons_ne_nil _ _
                have hne2 : env l2 :: mid2 ++ [env r2] ≠ [] := List.cons_ne_nil _ _
                have hlast : (env l1 :: mid1 ++ [env r1]).getLast hne1 = env r1 :=
                  getLast_cons_append_singleton ..
                have hhead : (env l2 :: mid2 ++ [env r2]).head hne2 = env l2 := rfl
                have hbad := hna.1 hne1 hne2
                rw [hlast, hhead] at hbad
                exact hbad hcy
          · have hna_tail : NoAdjBoundary n (s2 :: stl).flatten := by
              simp only [List.flatten_cons] at hna
              exact noAdjBoundary_suffix hna
            exact ih hmatch.2 hna_tail hnext

theorem impossibleAdjacent_sound {n : Nat} {pi : List Nat} {st : SymState}
    (hreal : Realizes n pi st) (hadj : hasAdjacentEdge st = true) :
    False := by
  rcases hreal with ⟨r⟩
  have hna : NoAdjBoundary n r.segs.flatten := r.hruns ▸ maximalRuns_noAdj n pi
  exact hasAdjacentEdgeAux_impossible r.hmatch r.hedges hna hadj

/-! ### Soundness of `terminal3Run` -/

theorem terminal3Run_sound {n : Nat} {pi : List Nat} {st : SymState}
    (hn : 4 ≤ n) (hperm : IsPerm n pi)
    (hreal : Realizes n pi st) (hterm : isTerminal3Run st = true) :
    EpisodeOutcome n pi := by
  rcases hreal with ⟨r⟩
  unfold isTerminal3Run at hterm
  simp only [Bool.and_eq_true] at hterm
  rcases hterm with ⟨_, hmatch_toks⟩
  cases htoks : st.tokens with
  | nil => rw [htoks] at hmatch_toks; simp at hmatch_toks
  | cons t0 rest0 =>
    cases t0 with
    | gap => rw [htoks] at hmatch_toks; simp at hmatch_toks
    | blk _ _ => rw [htoks] at hmatch_toks; simp at hmatch_toks
    | sing b =>
      cases rest0 with
      | nil => rw [htoks] at hmatch_toks; simp at hmatch_toks
      | cons t1 rest1 =>
        cases t1 with
        | gap => rw [htoks] at hmatch_toks; simp at hmatch_toks
        | sing _ => rw [htoks] at hmatch_toks; simp at hmatch_toks
        | blk uL uR =>
          cases rest1 with
          | nil => rw [htoks] at hmatch_toks; simp at hmatch_toks
          | cons t2 rest2 =>
            cases t2 with
            | gap => rw [htoks] at hmatch_toks; simp at hmatch_toks
            | sing _ => rw [htoks] at hmatch_toks; simp at hmatch_toks
            | blk vL vR =>
              cases rest2 with
              | cons _ _ => rw [htoks] at hmatch_toks; simp at hmatch_toks
              | nil =>
                rw [htoks] at hmatch_toks
                simp only [Bool.and_eq_true] at hmatch_toks
                rcases hmatch_toks with ⟨⟨hbu, hbv⟩, huv⟩
                rcases r with ⟨env, segs, hm, hruns, hedges⟩
                rw [htoks] at hm
                cases segs with
                | nil => exact False.elim hm
                | cons s0 s12 =>
                  cases s12 with
                  | nil => exact False.elim hm.2
                  | cons s1 s23 =>
                    cases s23 with
                    | nil => exact False.elim hm.2.2
                    | cons s2 s3 =>
                      cases s3 with
                      | cons _ _ => exact False.elim hm.2.2.2
                      | nil =>
                        rcases hm with ⟨hs0, ⟨midU, hs1⟩, ⟨midV, hs2⟩, _⟩
                        simp only [TokMatches] at hs0
                        subst hs0; subst hs1; subst hs2
                        have hmr : maximalRuns n pi =
                            [[env b], env uL :: midU ++ [env uR], env vL :: midV ++ [env vR]] := by
                          simpa using hruns.symm
                        have hedge_adj : ∀ x y, hasEdge st.edges x y = true → cycAdj n (env x) (env y) := by
                          intro x y he
                          have hm' := (hasEdge_eq_true_iff st.edges x y).mp he
                          have hc := hedges _ hm'
                          rw [normEdge_eq] at hc
                          split at hc
                          · exact hc
                          · exact cycAdj_symm hc
                        have hbu_adj : cycAdj n (env b) ((env uL :: midU ++ [env uR]).getLast (List.cons_ne_nil _ _)) := by
                          rw [getLast_cons_append_singleton]; exact hedge_adj b uR hbu
                        have hbv_adj : cycAdj n (env b) ((env vL :: midV ++ [env vR]).getLast (List.cons_ne_nil _ _)) := by
                          rw [getLast_cons_append_singleton]; exact hedge_adj b vR hbv
                        have huv_adj : cycAdj n ((env uL :: midU ++ [env uR]).head (List.cons_ne_nil _ _))
                            ((env vL :: midV ++ [env vR]).head (List.cons_ne_nil _ _)) := by
                          simpa using hedge_adj uL vL huv
                        have hu_len : 2 ≤ (env uL :: midU ++ [env uR]).length := by simp
                        have hv_len : 2 ≤ (env vL :: midV ++ [env vR]).length := by simp
                        rcases terminal_3run_case3_sort hn hperm hmr hu_len hv_len hbu_adj hbv_adj huv_adj with
                          ⟨flips, hflen, hsort⟩
                        right
                        refine ⟨flips, hflen, hsort, ?_⟩
                        unfold phiPerm phiRuns
                        rw [hmr]
                        have hu_ne1 : (env uL :: midU ++ [env uR]).length ≠ 1 := by omega
                        have hv_ne1 : (env vL :: midV ++ [env vR]).length ≠ 1 := by omega
                        simp [countS, countB, potential, A, B]

/-! ### Cycle closure lemma (`reachComp`, `closedComp_covers_all`, `impossibleCycle_sound`) -/

theorem mem_addIfNewNat (acc : List Nat) (x y : Nat) :
    y ∈ addIfNewNat acc x ↔ y = x ∨ y ∈ acc := by
  unfold addIfNewNat
  cases hm : memNat acc x
  · simp [List.mem_cons]
  · have hx : x ∈ acc := (memNat_eq_true_iff acc x).mp hm
    constructor
    · exact Or.inr
    · rintro (rfl | hy)
      · exact hx
      · exact hy

theorem addIfNewNat_length_ge (acc : List Nat) (x : Nat) :
    acc.length ≤ (addIfNewNat acc x).length := by
  unfold addIfNewNat
  split <;> simp

theorem addIfNewNat_subset (acc : List Nat) (x : Nat) :
    ∀ y ∈ acc, y ∈ addIfNewNat acc x := by
  intro y hy
  exact (mem_addIfNewNat acc x y).mpr (Or.inr hy)

theorem addIfNewNat_nodup {acc : List Nat} (hnd : acc.Nodup) (x : Nat) :
    (addIfNewNat acc x).Nodup := by
  unfold addIfNewNat
  cases hm : memNat acc x
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
    refine ⟨fun hx => ?_, hnd⟩
    have := (memNat_eq_true_iff acc x).mpr hx
    rw [hm] at this; cases this
  · simp [hnd]

theorem stepPair_subset (vis : List Nat) (a b : Nat) :
    ∀ y ∈ vis, y ∈ (let vis1 := if memNat vis a then addIfNewNat vis b else vis
                    if memNat vis1 b then addIfNewNat vis1 a else vis1) := by
  intro y hy
  have h1 : y ∈ (if memNat vis a then addIfNewNat vis b else vis) := by
    cases memNat vis a <;> simp [hy, addIfNewNat_subset]
  generalize (if memNat vis a then addIfNewNat vis b else vis) = vis1 at h1 ⊢
  dsimp only
  cases memNat vis1 b <;> simp [h1, addIfNewNat_subset]

theorem stepPair_in_ids (vis ids : List Nat) (a b : Nat)
    (ha : a ∈ ids) (hb : b ∈ ids) (hv : ∀ y ∈ vis, y ∈ ids) :
    ∀ y ∈ (let vis1 := if memNat vis a then addIfNewNat vis b else vis
           if memNat vis1 b then addIfNewNat vis1 a else vis1), y ∈ ids := by
  intro y hy
  have h1 : ∀ z ∈ (if memNat vis a then addIfNewNat vis b else vis), z ∈ ids := by
    intro z hz
    cases hma : memNat vis a
    · rw [hma] at hz; simp at hz; exact hv z hz
    · rw [hma] at hz; simp only [↓reduceIte] at hz
      rcases (mem_addIfNewNat vis b z).mp hz with rfl | hz'
      · exact hb
      · exact hv z hz'
  generalize (if memNat vis a then addIfNewNat vis b else vis) = vis1 at h1 hy
  dsimp only at hy
  cases hmb : memNat vis1 b
  · rw [hmb] at hy; simp at hy; exact h1 y hy
  · rw [hmb] at hy; simp only [↓reduceIte] at hy
    rcases (mem_addIfNewNat vis1 a y).mp hy with rfl | hy'
    · exact ha
    · exact h1 y hy'

theorem stepPair_nodup {vis : List Nat} (hnd : vis.Nodup) (a b : Nat) :
    (let vis1 := if memNat vis a then addIfNewNat vis b else vis
     if memNat vis1 b then addIfNewNat vis1 a else vis1).Nodup := by
  have h1 : (if memNat vis a then addIfNewNat vis b else vis).Nodup := by
    cases memNat vis a <;> simp [hnd, addIfNewNat_nodup]
  generalize (if memNat vis a then addIfNewNat vis b else vis) = vis1 at h1 ⊢
  dsimp only
  cases memNat vis1 b <;> simp [h1, addIfNewNat_nodup]

theorem stepPair_adds (vis : List Nat) (a b : Nat) :
    (a ∈ vis → b ∈ (let vis1 := if memNat vis a then addIfNewNat vis b else vis
                    if memNat vis1 b then addIfNewNat vis1 a else vis1)) ∧
    (b ∈ vis → a ∈ (let vis1 := if memNat vis a then addIfNewNat vis b else vis
                    if memNat vis1 b then addIfNewNat vis1 a else vis1)) := by
  constructor
  · intro ha
    have hma : memNat vis a = true := (memNat_eq_true_iff vis a).mpr ha
    have hb1 : b ∈ (if memNat vis a then addIfNewNat vis b else vis) := by
      simp only [hma, ↓reduceIte]
      exact (mem_addIfNewNat vis b b).mpr (Or.inl rfl)
    generalize (if memNat vis a then addIfNewNat vis b else vis) = vis1 at hb1 ⊢
    dsimp only
    cases memNat vis1 b <;> simp [hb1, addIfNewNat_subset]
  · intro hb
    have hb1 : b ∈ (if memNat vis a then addIfNewNat vis b else vis) := by
      cases memNat vis a <;> simp [hb, addIfNewNat_subset]
    generalize (if memNat vis a then addIfNewNat vis b else vis) = vis1 at hb1 ⊢
    dsimp only
    have hmb : memNat vis1 b = true := (memNat_eq_true_iff vis1 b).mpr hb1
    simp only [hmb, ↓reduceIte]
    exact (mem_addIfNewNat vis1 a a).mpr (Or.inl rfl)

theorem stepReachToks_subset (ts : List SymTok) (vis : List Nat) :
    ∀ y ∈ vis, y ∈ stepReachToks ts vis := by
  induction ts generalizing vis with
  | nil => intro y hy; exact hy
  | cons t rest ih =>
    cases t with
    | gap => exact ih vis
    | sing _ => exact ih vis
    | blk l r =>
      intro y hy
      exact ih _ y (stepPair_subset vis l r y hy)

theorem stepReachEdges_subset (es : List (Nat × Nat)) (vis : List Nat) :
    ∀ y ∈ vis, y ∈ stepReachEdges es vis := by
  induction es generalizing vis with
  | nil => intro y hy; exact hy
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    intro y hy
    exact ih _ y (stepPair_subset vis u v y hy)

theorem stepReachToks_in_ids (ts allTs : List SymTok) (vis : List Nat)
    (htsub : ∀ t ∈ ts, t ∈ allTs)
    (hvsub : ∀ y ∈ vis, y ∈ tokenIds allTs) :
    ∀ y ∈ stepReachToks ts vis, y ∈ tokenIds allTs := by
  induction ts generalizing vis with
  | nil => exact hvsub
  | cons t rest ih =>
    have ht : t ∈ allTs := htsub t (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x ∈ allTs := fun x hx => htsub x (List.mem_cons_of_mem _ hx)
    cases t with
    | gap => exact ih vis hrest hvsub
    | sing _ => exact ih vis hrest hvsub
    | blk l r =>
      have hl : l ∈ tokenIds allTs := (mem_tokenIds_iff allTs l).mpr ⟨.blk l r, ht, by simp [tokContains]⟩
      have hr : r ∈ tokenIds allTs := (mem_tokenIds_iff allTs r).mpr ⟨.blk l r, ht, by simp [tokContains]⟩
      exact ih _ hrest (stepPair_in_ids vis (tokenIds allTs) l r hl hr hvsub)

theorem stepReachEdges_in_ids (es : List (Nat × Nat)) (allTs : List SymTok) (vis : List Nat)
    (hesub : ∀ e ∈ es, e.1 ∈ tokenIds allTs ∧ e.2 ∈ tokenIds allTs)
    (hvsub : ∀ y ∈ vis, y ∈ tokenIds allTs) :
    ∀ y ∈ stepReachEdges es vis, y ∈ tokenIds allTs := by
  induction es generalizing vis with
  | nil => exact hvsub
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    have huv := hesub (u, v) (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1 ∈ tokenIds allTs ∧ x.2 ∈ tokenIds allTs :=
      fun x hx => hesub x (List.mem_cons_of_mem _ hx)
    exact ih _ hrest (stepPair_in_ids vis (tokenIds allTs) u v huv.1 huv.2 hvsub)

theorem stepReachToks_nodup (ts : List SymTok) (vis : List Nat) (hnd : vis.Nodup) :
    (stepReachToks ts vis).Nodup := by
  induction ts generalizing vis with
  | nil => exact hnd
  | cons t rest ih =>
    cases t with
    | gap => exact ih vis hnd
    | sing _ => exact ih vis hnd
    | blk l r => exact ih _ (stepPair_nodup hnd l r)

theorem stepReachEdges_nodup (es : List (Nat × Nat)) (vis : List Nat) (hnd : vis.Nodup) :
    (stepReachEdges es vis).Nodup := by
  induction es generalizing vis with
  | nil => exact hnd
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    exact ih _ (stepPair_nodup hnd u v)

theorem stepReachToks_adds_blk (ts : List SymTok) (vis : List Nat) {l r : Nat}
    (hmem : .blk l r ∈ ts) :
    (l ∈ vis → r ∈ stepReachToks ts vis) ∧ (r ∈ vis → l ∈ stepReachToks ts vis) := by
  induction ts generalizing vis with
  | nil => cases hmem
  | cons t rest ih =>
    cases hmem with
    | head =>
      have hp := stepPair_adds vis l r
      exact ⟨fun hl => stepReachToks_subset rest _ r (hp.1 hl),
             fun hr => stepReachToks_subset rest _ l (hp.2 hr)⟩
    | tail _ hm =>
      cases t with
      | gap => exact ih vis hm
      | sing _ => exact ih vis hm
      | blk l' r' =>
        let vis1 := if memNat vis l' then addIfNewNat vis r' else vis
        let vis2 := if memNat vis1 r' then addIfNewNat vis1 l' else vis1
        have hrec := ih vis2 hm
        exact ⟨fun hl => hrec.1 (stepPair_subset vis l' r' l hl),
               fun hr => hrec.2 (stepPair_subset vis l' r' r hr)⟩

theorem stepReachEdges_adds_edge (es : List (Nat × Nat)) (vis : List Nat) {u v : Nat}
    (hmem : (u, v) ∈ es) :
    (u ∈ vis → v ∈ stepReachEdges es vis) ∧ (v ∈ vis → u ∈ stepReachEdges es vis) := by
  induction es generalizing vis with
  | nil => cases hmem
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    cases hmem with
    | head =>
      have hp := stepPair_adds vis u v
      exact ⟨fun hu => stepReachEdges_subset rest _ v (hp.1 hu),
             fun hv => stepReachEdges_subset rest _ u (hp.2 hv)⟩
    | tail _ hm =>
      let vis1 := if memNat vis a then addIfNewNat vis b else vis
      let vis2 := if memNat vis1 b then addIfNewNat vis1 a else vis1
      have hrec := ih vis2 hm
      exact ⟨fun hu => hrec.1 (stepPair_subset vis a b u hu),
             fun hv => hrec.2 (stepPair_subset vis a b v hv)⟩

/-- If `vis ⊆ vis'` with both `Nodup` and `vis'.length = vis.length`, then `∀ x ∈ vis', x ∈ vis`! -/
theorem nodup_subset_eq_mem {l1 l2 : List Nat}
    (hnd1 : l1.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2) (hlen : l2.length = l1.length) :
    ∀ x ∈ l2, x ∈ l1 := by
  intro x hx2
  by_cases hx1 : x ∈ l1
  · exact hx1
  · exfalso
    have hnd_cons : (x :: l1).Nodup := List.nodup_cons.mpr ⟨hx1, hnd1⟩
    have hsub_cons : ∀ y ∈ x :: l1, y ∈ l2 := by
      intro y hy
      cases hy with
      | head => exact hx2
      | tail _ hm => exact hsub y hm
    have hle := nodup_subset_length_le hnd_cons hsub_cons
    simp only [List.length_cons] at hle
    omega

/-- `iterReach` reaches a fixpoint closed under all block edges and all declared edges
    whenever `fuel + vis.length ≥ (tokenIds tokens).length + 1` (in particular, for `reachComp`!). -/
theorem iterReach_spec (tokens : List SymTok) (edges : List (Nat × Nat))
    (hedges_in : ∀ e ∈ edges, e.1 ∈ tokenIds tokens ∧ e.2 ∈ tokenIds tokens)
    (fuel : Nat) (vis : List Nat)
    (hnd : vis.Nodup)
    (hsub : ∀ x ∈ vis, x ∈ tokenIds tokens)
    (hfuel : (tokenIds tokens).length < fuel + vis.length) :
    let comp := iterReach tokens edges fuel vis
    (∀ x ∈ vis, x ∈ comp) ∧
    (∀ x ∈ comp, x ∈ tokenIds tokens) ∧
    (∀ l r, .blk l r ∈ tokens → (l ∈ comp ↔ r ∈ comp)) ∧
    (∀ u v, (u, v) ∈ edges → (u ∈ comp ↔ v ∈ comp)) := by
  induction fuel generalizing vis with
  | zero =>
    exfalso
    have hle := nodup_subset_length_le hnd hsub
    omega
  | succ k ih =>
    simp only [iterReach]
    let vis' := stepReach tokens edges vis
    have hvis_sub : ∀ x ∈ vis, x ∈ vis' := fun x hx =>
      stepReachEdges_subset edges _ x (stepReachToks_subset tokens vis x hx)
    have hvis'_nd : vis'.Nodup :=
      stepReachEdges_nodup edges _ (stepReachToks_nodup tokens vis hnd)
    have hvis'_in : ∀ x ∈ vis', x ∈ tokenIds tokens :=
      stepReachEdges_in_ids edges tokens _ hedges_in
        (stepReachToks_in_ids tokens tokens vis (fun _ h => h) hsub)
    by_cases hlen : vis'.length = vis.length
    · have hbeq : Nat.beq vis'.length vis.length = true := (natBeq_true_iff ..).mpr hlen
      simp only [vis', hbeq, ↓reduceIte]
      have hback : ∀ x ∈ vis', x ∈ vis := nodup_subset_eq_mem hnd hvis_sub hlen
      refine ⟨fun _ h => h, hsub, ?_, ?_⟩
      · intro l r hblk
        have hlr := stepReachToks_adds_blk tokens vis hblk
        constructor
        · intro hl; exact hback r (stepReachEdges_subset edges _ r (hlr.1 hl))
        · intro hr; exact hback l (stepReachEdges_subset edges _ l (hlr.2 hr))
      · intro u v he
        have huv := stepReachEdges_adds_edge edges (stepReachToks tokens vis) he
        constructor
        · intro hu; exact hback v (huv.1 (stepReachToks_subset tokens vis u hu))
        · intro hv; exact hback u (huv.2 (stepReachToks_subset tokens vis v hv))
    · have hbeq : Nat.beq vis'.length vis.length = false := (natBeq_false_iff ..).mpr hlen
      simp only [vis', hbeq, Bool.false_eq_true, ↓reduceIte]
      have hle_vis : vis.length ≤ vis'.length := nodup_subset_length_le hnd hvis_sub
      have hgt : vis.length < vis'.length := by omega
      have ⟨h1, h2, h3, h4⟩ := ih vis' hvis'_nd hvis'_in (by omega)
      exact ⟨fun x hx => h1 x (hvis_sub x hx), h2, h3, h4⟩

theorem reachComp_spec (tokens : List SymTok) (edges : List (Nat × Nat)) (start : Nat)
    (hstart : start ∈ tokenIds tokens)
    (hedges_in : ∀ e ∈ edges, e.1 ∈ tokenIds tokens ∧ e.2 ∈ tokenIds tokens) :
    let comp := reachComp tokens edges start
    start ∈ comp ∧
    (∀ x ∈ comp, x ∈ tokenIds tokens) ∧
    (∀ l r, .blk l r ∈ tokens → (l ∈ comp ↔ r ∈ comp)) ∧
    (∀ u v, (u, v) ∈ edges → (u ∈ comp ↔ v ∈ comp)) := by
  have h := iterReach_spec tokens edges hedges_in (tokenIds tokens).length [start]
    (by simp) (by intro x hx; simp at hx; subst hx; exact hstart) (by simp)
  exact ⟨h.1 start (List.mem_cons_self ..), h.2.1, h.2.2.1, h.2.2.2⟩

theorem compIsClosed_iff (tokens : List SymTok) (edges : List (Nat × Nat)) (comp : List Nat) :
    compIsClosed tokens edges comp = true ↔
      ∀ id ∈ comp, initCap tokens id = edgeDeg edges id := by
  induction comp with
  | nil => simp [compIsClosed]
  | cons a rest ih =>
    simp only [compIsClosed, Bool.and_eq_true, natBeq_true_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ id (rfl | hm)
      · exact h1
      · exact h2 id hm
    · intro h
      exact ⟨h a (Or.inl rfl), fun id hm => h id (Or.inr hm)⟩

theorem compCoversAll_iff (tokens : List SymTok) (comp : List Nat) :
    compCoversAll tokens comp = true ↔ ∀ id ∈ tokenIds tokens, id ∈ comp := by
  unfold compCoversAll
  generalize tokenIds tokens = ids
  induction ids with
  | nil => simp [compCoversAllAux]
  | cons a rest ih =>
    simp only [compCoversAllAux, Bool.and_eq_true, memNat_eq_true_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ id (rfl | hm)
      · exact h1
      · exact h2 id hm
    · intro h
      exact ⟨h a (Or.inl rfl), fun id hm => h id (Or.inr hm)⟩

/-! ### Master Cycle-Closure Theorem (`closedComp_covers_all`) -/

/-- Elements belonging to concrete tracked runs whose endpoint(s) are in `comp`. -/
def compElems (comp : List Nat) : List SymTok → List (List (List Nat)) → List Nat
  | [], [] => []
  | .gap :: ts, _ :: ss => compElems comp ts ss
  | .sing a :: ts, s :: ss =>
    (if memNat comp a then s.flatten else []) ++ compElems comp ts ss
  | .blk l _ :: ts, s :: ss =>
    (if memNat comp l then s.flatten else []) ++ compElems comp ts ss
  | _, _ => []

/-- Every `id ∈ comp ∩ tokenIds ts` satisfies `env id ∈ compElems comp ts ss`. -/
theorem env_mem_compElems {env : Nat → Nat} {comp : List Nat}
    {ts : List SymTok} {ss : List (List (List Nat))}
    (hmatch : SegsMatch env ts ss)
    (hblk_cl : ∀ l r, .blk l r ∈ ts → (l ∈ comp ↔ r ∈ comp))
    {id : Nat} (hid : id ∈ tokenIds ts) (hcomp : id ∈ comp) :
    env id ∈ compElems comp ts ss := by
  induction ts generalizing ss with
  | nil => cases hid
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim hmatch
    | cons s srest =>
      rcases hmatch with ⟨ht, hrest⟩
      have hblk_r : ∀ l r, .blk l r ∈ rest → (l ∈ comp ↔ r ∈ comp) :=
        fun l r hm => hblk_cl l r (List.mem_cons_of_mem _ hm)
      cases t with
      | gap =>
        simp only [tokenIds] at hid
        exact ih hrest hblk_r hid
      | sing a =>
        simp only [TokMatches] at ht; subst ht
        simp only [tokenIds, List.mem_cons] at hid
        rcases hid with rfl | hm
        · have hmc : memNat comp id = true := (memNat_eq_true_iff comp id).mpr hcomp
          simp [compElems, hmc]
        · exact List.mem_append_right _ (ih hrest hblk_r hm)
      | blk l r =>
        rcases ht with ⟨mid, rfl⟩
        simp only [tokenIds, List.mem_cons] at hid
        rcases hid with rfl | rfl | hm
        · have hmc : memNat comp id = true := (memNat_eq_true_iff comp id).mpr hcomp
          simp [compElems, hmc]
        · have hl : l ∈ comp := (hblk_cl l id (List.mem_cons_self ..)).mpr hcomp
          have hmc : memNat comp l = true := (memNat_eq_true_iff comp l).mpr hl
          simp [compElems, hmc]
        · exact List.mem_append_right _ (ih hrest hblk_r hm)

/-- Any element `x ∈ compElems comp ts ss` lies inside a concrete run of some tracked token
    in `ts` whose endpoint(s) are in `comp`, AND every element of another token's run is
    disjoint from that run (by `Nodup`). -/
theorem mem_compElems_iff {env : Nat → Nat} {comp : List Nat}
    {ts : List SymTok} {ss : List (List (List Nat))}
    (hmatch : SegsMatch env ts ss) (x : Nat) :
    x ∈ compElems comp ts ss →
      (∃ a, .sing a ∈ ts ∧ a ∈ comp ∧ x = env a) ∨
      (∃ l r mid, .blk l r ∈ ts ∧ l ∈ comp ∧ x ∈ env l :: mid ++ [env r] ∧
        (env l :: mid ++ [env r]) ∈ ss.flatten ∧
        (∀ y, env l :: mid ++ [env r] = [y] → False) ∧
        (∀ z ∈ env l :: mid ++ [env r], z ∈ compElems comp ts ss)) := by
  induction ts generalizing ss with
  | nil =>
    cases ss with
    | nil => simp [compElems]
    | cons _ _ => exact False.elim hmatch
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim hmatch
    | cons s srest =>
      rcases hmatch with ⟨ht, hrest⟩
      intro hx
      cases t with
      | gap =>
        rcases ih hrest hx with ⟨a, hm, hc, heq⟩ | ⟨l, r, mid, hm, hc, hxin, hrun, hne1, hsub⟩
        · exact Or.inl ⟨a, List.mem_cons_of_mem _ hm, hc, heq⟩
        · exact Or.inr ⟨l, r, mid, List.mem_cons_of_mem _ hm, hc, hxin,
            List.mem_append_right _ hrun, hne1, fun z hz => hsub z hz⟩
      | sing a =>
        simp only [TokMatches] at ht; subst ht
        simp only [compElems, List.mem_append] at hx
        rcases hx with hx1 | hx2
        · cases hmc : memNat comp a
          · rw [hmc] at hx1; simp at hx1
          · rw [hmc] at hx1
            simp only [↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil,
                       List.mem_singleton] at hx1
            exact Or.inl ⟨a, List.mem_cons_self .., (memNat_eq_true_iff comp a).mp hmc, hx1⟩
        · rcases ih hrest hx2 with ⟨a', hm, hc, heq⟩ | ⟨l, r, mid, hm, hc, hxin, hrun, hne1, hsub⟩
          · exact Or.inl ⟨a', List.mem_cons_of_mem _ hm, hc, heq⟩
          · exact Or.inr ⟨l, r, mid, List.mem_cons_of_mem _ hm, hc, hxin,
              List.mem_append_right _ hrun, hne1, fun z hz => List.mem_append_right _ (hsub z hz)⟩
      | blk l r =>
        rcases ht with ⟨mid, rfl⟩
        simp only [compElems, List.mem_append] at hx
        rcases hx with hx1 | hx2
        · cases hmc : memNat comp l
          · rw [hmc] at hx1; simp at hx1
          · rw [hmc] at hx1
            simp only [↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil] at hx1
            right
            refine ⟨l, r, mid, List.mem_cons_self .., (memNat_eq_true_iff comp l).mp hmc, hx1,
              by simp, ?_, ?_⟩
            · intro y heq
              have := congrArg List.length heq
              simp at this
            · intro z hz
              simp only [compElems, hmc, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil]
              exact List.mem_append_left _ hz
        · rcases ih hrest hx2 with ⟨a', hm, hc, heq⟩ | ⟨l', r', mid', hm, hc, hxin, hrun, hne1, hsub⟩
          · exact Or.inl ⟨a', List.mem_cons_of_mem _ hm, hc, heq⟩
          · exact Or.inr ⟨l', r', mid', List.mem_cons_of_mem _ hm, hc, hxin,
              List.mem_append_right _ hrun, hne1, fun z hz => List.mem_append_right _ (hsub z hz)⟩

/-- If `tok = .blk l r` matches `[run]` and `v ∈ tokenIds ts` is NOT in `tok` (`sameToken ts l v = false`),
    then `env v ∉ run` (by `Nodup` of `ss.flatten.flatten`)! -/
theorem other_tok_env_not_in_blk {env : Nat → Nat} {ts : List SymTok} {ss : List (List (List Nat))}
    (hmatch : SegsMatch env ts ss)
    (hnd_ids : (tokenIds ts).Nodup)
    (hnd_pi : ss.flatten.flatten.Nodup)
    {l r v : Nat} {mid : List Nat}
    (hblk : .blk l r ∈ ts)
    (hrun_in : (env l :: mid ++ [env r]) ∈ ss.flatten)
    (hv : v ∈ tokenIds ts) (hnot : sameToken ts l v = false) :
    env v ∉ env l :: mid ++ [env r] := by
  -- Induction on `ts, ss`!
  induction ts generalizing ss with
  | nil => cases hblk
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim hmatch
    | cons s srest =>
      rcases hmatch with ⟨ht, hrest⟩
      have hnd_app : (s.flatten ++ srest.flatten.flatten).Nodup := by
        simpa [List.flatten_cons, List.flatten_append] using hnd_pi
      have hdisj := (List.nodup_append.mp hnd_app).2.2
      have hnd_rest_pi : srest.flatten.flatten.Nodup := (List.nodup_append.mp hnd_app).2.1
      cases t with
      | gap =>
        cases hblk with
        | tail _ hblk' =>
          -- Is `env l :: mid ++ [env r]` in `s` or in `srest.flatten`?
          -- Since `env l ∈ srest.flatten.flatten` (as `l ∈ tokenIds rest`) and `s.flatten` is disjoint
          -- from `srest.flatten.flatten`, `env l ∉ s.flatten`, so `env l :: mid ++ [env r] ∈ srest.flatten`!
          have hl_rest : l ∈ tokenIds rest :=
            (mem_tokenIds_iff rest l).mpr ⟨.blk l r, hblk', by simp [tokContains]⟩
          have hl_in_sr : env l ∈ srest.flatten.flatten := segsMatch_mem_flatten hrest hl_rest
          have hrun_sr : (env l :: mid ++ [env r]) ∈ srest.flatten := by
            simp only [List.flatten_cons, List.mem_append] at hrun_in
            rcases hrun_in with hm_s | hm_sr
            · exfalso
              have hl_in_s : env l ∈ s.flatten := List.mem_flatten.mpr ⟨_, hm_s, by simp⟩
              exact hdisj (env l) hl_in_s (env l) hl_in_sr rfl
            · exact hm_sr
          have hnot_r : sameToken rest l v = false := by
            simpa [sameToken, tokContains] using hnot
          exact ih hrest hnd_ids hnd_rest_pi hblk' hrun_sr hv hnot_r
      | sing a =>
        simp only [TokMatches] at ht; subst ht
        simp only [tokenIds, List.nodup_cons] at hnd_ids
        cases hblk with
        | tail _ hblk' =>
          have hrun_sr : (env l :: mid ++ [env r]) ∈ srest.flatten := by
            simp only [List.flatten_cons, List.singleton_append, List.mem_cons] at hrun_in
            rcases hrun_in with heq | hm_sr
            · exfalso; have := congrArg List.length heq; simp at this
            · exact hm_sr
          have hnot_r : sameToken rest l v = false := by
            simp only [sameToken] at hnot
            split at hnot
            · cases hnot
            · exact hnot
          simp only [tokenIds, List.mem_cons] at hv
          rcases hv with rfl | hv'
          · -- `v = a`: `env a ∈ [[env a]].flatten`, while `env l :: mid ++ [env r] ⊆ srest.flatten.flatten`!
            intro hbad
            have hmem_sr : env v ∈ srest.flatten.flatten := List.mem_flatten.mpr ⟨_, hrun_sr, hbad⟩
            exact hdisj (env v) (by simp) (env v) hmem_sr rfl
          · exact ih hrest hnd_ids.2 hnd_rest_pi hblk' hrun_sr hv' hnot_r
      | blk l' r' =>
        rcases ht with ⟨mid', rfl⟩
        simp only [tokenIds, List.nodup_cons] at hnd_ids
        cases hblk with
        | head =>
          -- `l' = l, r' = r`! Since `sameToken (.blk l r :: rest) l v = false`, `v ≠ l` and `v ≠ r`!
          have hv_ne_l : v ≠ l := by
            intro heq; subst heq
            simp [sameToken, tokContains] at hnot
          have hv_ne_r : v ≠ r := by
            intro heq; subst heq
            simp [sameToken, tokContains] at hnot
          simp only [tokenIds, List.mem_cons] at hv
          have hv_rest : v ∈ tokenIds rest := by
            rcases hv with rfl | rfl | hm
            · exact False.elim (hv_ne_l rfl)
            · exact False.elim (hv_ne_r rfl)
            · exact hm
          have hv_in_sr : env v ∈ srest.flatten.flatten := segsMatch_mem_flatten hrest hv_rest
          -- Also `mid' = mid` because `env l ∈ [env l :: mid' ++ [env r]].flatten` is disjoint from `srest`!
          have hrun_eq : env l :: mid ++ [env r] = env l :: mid' ++ [env r] := by
            simp only [List.flatten_cons, List.singleton_append, List.mem_cons] at hrun_in
            rcases hrun_in with heq | hm_sr
            · exact heq
            · exfalso
              have hl_sr : env l ∈ srest.flatten.flatten := List.mem_flatten.mpr ⟨_, hm_sr, by simp⟩
              exact hdisj (env l) (by simp) (env l) hl_sr rfl
          rw [hrun_eq]
          intro hbad
          exact hdisj (env v) (by simpa using hbad) (env v) hv_in_sr rfl
        | tail _ hblk' =>
          have hl_rest : l ∈ tokenIds rest :=
            (mem_tokenIds_iff rest l).mpr ⟨.blk l r, hblk', by simp [tokContains]⟩
          have hl_in_sr : env l ∈ srest.flatten.flatten := segsMatch_mem_flatten hrest hl_rest
          have hrun_sr : (env l :: mid ++ [env r]) ∈ srest.flatten := by
            simp only [List.flatten_cons, List.singleton_append, List.mem_cons] at hrun_in
            rcases hrun_in with heq | hm_sr
            · exfalso
              have hl_s : env l ∈ [env l' :: mid' ++ [env r']].flatten := by
                rw [← heq]; simp
              exact hdisj (env l) hl_s (env l) hl_in_sr rfl
            · exact hm_sr
          have hnot_r : sameToken rest l v = false := by
            simp only [sameToken] at hnot
            split at hnot
            · cases hnot
            · exact hnot
          simp only [tokenIds, List.mem_cons] at hv
          rcases hv with rfl | rfl | hv'
          · intro hbad
            have hmem_sr : env v ∈ srest.flatten.flatten := List.mem_flatten.mpr ⟨_, hrun_sr, hbad⟩
            exact hdisj (env v) (by simp) (env v) hmem_sr rfl
          · intro hbad
            have hmem_sr : env v ∈ srest.flatten.flatten := List.mem_flatten.mpr ⟨_, hrun_sr, hbad⟩
            exact hdisj (env v) (by simp) (env v) hmem_sr rfl
          · exact ih hrest hnd_ids.2.2 hnd_rest_pi hblk' hrun_sr hv' hnot_r

/-- **Master Cycle-Closure Theorem**: if a nonempty component `comp ⊆ tokenIds st.tokens`
    is closed under internal block edges and `st.edges`, and every endpoint in `comp` has
    `initCap = edgeDeg` (`compIsClosed = true`), then `compElems comp st.tokens r.segs`
    contains EVERY element `y < n`! -/
theorem closedComp_covers_all {n : Nat} {pi : List Nat} {st : SymState}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (hwf : WFState st)
    (r : Realization n pi st) {comp : List Nat}
    (hne : ∃ s, s ∈ comp)
    (hsub : ∀ x ∈ comp, x ∈ tokenIds st.tokens)
    (hblk_cl : ∀ l r', .blk l r' ∈ st.tokens → (l ∈ comp ↔ r' ∈ comp))
    (hedge_cl : ∀ u v, (u, v) ∈ st.edges → (u ∈ comp ↔ v ∈ comp))
    (hclosed : compIsClosed st.tokens st.edges comp = true) :
    ∀ y, y < n → y ∈ compElems comp st.tokens r.segs := by
  have hcl_deg := (compIsClosed_iff st.tokens st.edges comp).mp hclosed
  have hnd_pi : r.segs.flatten.flatten.Nodup := by
    rw [r.hruns, maximalRuns_flatten]; exact isPerm_nodup hperm
  have hlt_edges : ∀ e ∈ st.edges, e.1 < e.2 := fun e he => (hwf.edges_ok e he).1
  have hedge_cl_norm : ∀ u v, normEdge u v ∈ st.edges → u ∈ comp → v ∈ comp := by
    intro u v hm hu
    rw [normEdge_eq] at hm
    split at hm
    · exact (hedge_cl u v hm).mp hu
    · exact (hedge_cl v u hm).mpr hu
  have hedge_adj_norm : ∀ u v, normEdge u v ∈ st.edges → cycAdj n (r.env u) (r.env v) := by
    intro u v hm
    have hc := r.hedges _ hm
    rw [normEdge_eq] at hc
    split at hc
    · exact hc
    · exact cycAdj_symm hc
  have hedge_in_norm : ∀ u v, normEdge u v ∈ st.edges → v ∈ tokenIds st.tokens := by
    intro u v hm
    have hok := hwf.edges_ok _ hm
    rw [normEdge_eq] at hok
    split at hok
    · exact hok.2.2.1
    · exact hok.2.1
  have hedge_not_same : ∀ u v, normEdge u v ∈ st.edges → sameToken st.tokens u v = false := by
    intro u v hm
    have hok := hwf.edges_ok _ hm
    rw [normEdge_eq] at hok
    split at hok
    · exact hok.2.2.2
    · -- `sameToken` is symmetric!
      cases hs : sameToken st.tokens u v
      · rfl
      · exfalso
        rcases (sameToken_eq_true_iff st.tokens u v).mp hs with ⟨t, ht, hu, hv⟩
        have hba := (sameToken_eq_true_iff st.tokens v u).mpr ⟨t, ht, hv, hu⟩
        rw [hok.2.2.2] at hba; cases hba
  -- Apply `cyc_closed_full` to `P x := x ∈ compElems comp st.tokens r.segs`!
  apply cyc_closed_full n (by omega) (fun x => x ∈ compElems comp st.tokens r.segs)
  · rcases hne with ⟨s, hs⟩
    have hs_in : s ∈ tokenIds st.tokens := hsub s hs
    exact ⟨r.env s, realization_env_lt hperm r hs_in,
           env_mem_compElems r.hmatch hblk_cl hs_in hs⟩
  · intro x hx hxU
    rcases mem_compElems_iff r.hmatch x hxU with
      ⟨a, ha_tok, ha_comp, rfl⟩ | ⟨l, r', mid, hblk, hl_comp, hxin, hrun_in, _, hrun_sub⟩
    · -- Singleton `a`: `edgeDeg = 2` gives two distinct neighbors `w1 ≠ w2` in `comp`!
      have ha_cap : initCap st.tokens a = 2 := initCap_of_sing hwf.ids_nd ha_tok
      have ha_deg : edgeDeg st.edges a = 2 := (hcl_deg a ha_comp).symm.trans ha_cap
      rcases exists_two_neighbors_of_edgeDeg_ge_two (ep := a) hwf.edges_nd hlt_edges (by omega) with
        ⟨w1, w2, hw12, _, _, hm1, hm2⟩
      have hw1_id : w1 ∈ tokenIds st.tokens := hedge_in_norm a w1 hm1
      have hw2_id : w2 ∈ tokenIds st.tokens := hedge_in_norm a w2 hm2
      have hw1_comp : w1 ∈ comp := hedge_cl_norm a w1 hm1 ha_comp
      have hw2_comp : w2 ∈ comp := hedge_cl_norm a w2 hm2 ha_comp
      have hne_val : r.env w1 ≠ r.env w2 := realization_env_inj hperm r hw1_id hw2_id hw12
      have hadj1 := (cycAdj_iff hx (realization_env_lt hperm r hw1_id)).mp (hedge_adj_norm a w1 hm1)
      have hadj2 := (cycAdj_iff hx (realization_env_lt hperm r hw2_id)).mp (hedge_adj_norm a w2 hm2)
      rcases hadj1 with h1 | h1 <;> rcases hadj2 with h2 | h2
      · exact False.elim (hne_val (h1.trans h2.symm))
      · rw [← h1]; exact env_mem_compElems r.hmatch hblk_cl hw1_id hw1_comp
      · rw [← h2]; exact env_mem_compElems r.hmatch hblk_cl hw2_id hw2_comp
      · exact False.elim (hne_val (h1.trans h2.symm))
    · -- Block `run = r.env l :: mid ++ [r.env r']`:
      have hrun_cyc : IsCycRun n (r.env l :: mid ++ [r.env r']) :=
        maximalRuns_valid hperm _ (r.hruns ▸ hrun_in)
      rcases hrun_cyc with ⟨fwd, hfwd⟩
      have hrun_len : 2 ≤ (r.env l :: mid ++ [r.env r']).length := by simp
      -- Split `x ∈ run` into head, last, or interior!
      by_cases hxl : x = r.env l
      · subst hxl
        -- Inside neighbor is `cycStep n fwd (r.env l) ∈ run ⊆ compElems`,
        -- outside neighbor comes from `edgeDeg l = 1`!
        have hin : cycStep n fwd (r.env l) ∈ r.env l :: mid ++ [r.env r'] :=
          isStepRun_head_inside hfwd hrun_len
        have hl_cap : initCap st.tokens l = 1 := initCap_of_blk hwf.ids_nd hblk (Or.inl rfl)
        have hl_deg : edgeDeg st.edges l = 1 := (hcl_deg l hl_comp).symm.trans hl_cap
        rcases exists_neighbor_of_edgeDeg_pos (ep := l) hlt_edges (by omega) with ⟨w, _, hmw⟩
        have hw_id : w ∈ tokenIds st.tokens := hedge_in_norm l w hmw
        have hw_comp : w ∈ comp := hedge_cl_norm l w hmw hl_comp
        have hw_not_in : r.env w ∉ r.env l :: mid ++ [r.env r'] :=
          other_tok_env_not_in_blk r.hmatch hwf.ids_nd hnd_pi hblk hrun_in hw_id
            (hedge_not_same l w hmw)
        have hne_in : r.env w ≠ cycStep n fwd (r.env l) := fun heq => hw_not_in (heq ▸ hin)
        have hadj_w := (cycAdj_iff hx (realization_env_lt hperm r hw_id)).mp (hedge_adj_norm l w hmw)
        cases fwd
        · -- `hin : cycPrev ∈ run`, so `r.env w` must be `cycNext`!
          simp only [cycStep, Bool.false_eq_true, ↓reduceIte] at hne_in
          rcases hadj_w with hnxt | hprv
          · rw [← hnxt]; exact env_mem_compElems r.hmatch hblk_cl hw_id hw_comp
          · exact False.elim (hne_in hprv)
        · -- `hin : cycNext ∈ run ⊆ compElems`!
          simp only [cycStep, ↓reduceIte] at hin
          exact hrun_sub _ hin
      · by_cases hxr : x = r.env r'
        · subst hxr
          have hin : cycStep n (!fwd) (r.env r') ∈ r.env l :: mid ++ [r.env r'] := by
            have := isStepRun_last_inside hfwd hrun_len
            rwa [getLast_cons_append_singleton] at this
          have hr_comp : r' ∈ comp := (hblk_cl l r' hblk).mp hl_comp
          have hr_cap : initCap st.tokens r' = 1 := initCap_of_blk hwf.ids_nd hblk (Or.inr rfl)
          have hr_deg : edgeDeg st.edges r' = 1 := (hcl_deg r' hr_comp).symm.trans hr_cap
          rcases exists_neighbor_of_edgeDeg_pos (ep := r') hlt_edges (by omega) with ⟨w, _, hmw⟩
          have hw_id : w ∈ tokenIds st.tokens := hedge_in_norm r' w hmw
          have hw_comp : w ∈ comp := hedge_cl_norm r' w hmw hr_comp
          have hnot_l : sameToken st.tokens l w = false := by
            have hnot_r := hedge_not_same r' w hmw
            cases hs : sameToken st.tokens l w
            · rfl
            · exfalso
              rcases (sameToken_eq_true_iff st.tokens l w).mp hs with ⟨t, ht, htl, htw⟩
              have htr : tokContains t r' = true := by
                have huniq : ∀ ts : List SymTok, (tokenIds ts).Nodup →
                    .blk l r' ∈ ts → ∀ t' ∈ ts, tokContains t' l = true → t' = .blk l r' := by
                  intro ts hnd_ts hb_ts t' ht' htl'
                  induction ts with
                  | nil => cases hb_ts
                  | cons hd tl iht =>
                    cases hd with
                    | gap =>
                      cases hb_ts with
                      | tail _ hb' =>
                        cases ht' with
                        | head => simp [tokContains] at htl'
                        | tail _ ht'' => exact iht hnd_ts hb' ht''
                    | sing a =>
                      simp only [tokenIds, List.nodup_cons] at hnd_ts
                      cases hb_ts with
                      | tail _ hb' =>
                        cases ht' with
                        | head =>
                          simp only [tokContains, natBeq_true_iff] at htl'
                          subst htl'
                          have hl_in := (mem_tokenIds_iff tl a).mpr ⟨.blk a r', hb', by simp [tokContains]⟩
                          exact False.elim (hnd_ts.1 hl_in)
                        | tail _ ht'' => exact iht hnd_ts.2 hb' ht''
                    | blk la ra =>
                      simp only [tokenIds, List.nodup_cons] at hnd_ts
                      cases hb_ts with
                      | head =>
                        cases ht' with
                        | head => rfl
                        | tail _ ht'' =>
                          have hl_in := (mem_tokenIds_iff tl l).mpr ⟨t', ht'', htl'⟩
                          exact False.elim (hnd_ts.1 (List.mem_cons_of_mem r' hl_in))
                      | tail _ hb' =>
                        cases ht' with
                        | head =>
                          simp only [tokContains, Bool.or_eq_true, natBeq_true_iff] at htl'
                          have hl_in := (mem_tokenIds_iff tl l).mpr ⟨.blk l r', hb', by simp [tokContains]⟩
                          rcases htl' with rfl | rfl
                          · exact False.elim (hnd_ts.1 (List.mem_cons_of_mem ra hl_in))
                          · exact False.elim (hnd_ts.2.1 hl_in)
                        | tail _ ht'' => exact iht hnd_ts.2.2 hb' ht''
                rw [huniq st.tokens hwf.ids_nd hblk t ht htl]
                simp [tokContains]
              have hbad := (sameToken_eq_true_iff st.tokens r' w).mpr ⟨t, ht, htr, htw⟩
              rw [hnot_r] at hbad; cases hbad
          have hw_not_in : r.env w ∉ r.env l :: mid ++ [r.env r'] :=
            other_tok_env_not_in_blk r.hmatch hwf.ids_nd hnd_pi hblk hrun_in hw_id hnot_l
          have hne_in : r.env w ≠ cycStep n (!fwd) (r.env r') := fun heq => hw_not_in (heq ▸ hin)
          have hadj_w := (cycAdj_iff hx (realization_env_lt hperm r hw_id)).mp (hedge_adj_norm r' w hmw)
          cases fwd
          · simp only [Bool.not_false, cycStep, ↓reduceIte] at hin
            exact hrun_sub _ hin
          · simp only [Bool.not_true, cycStep, Bool.false_eq_true, ↓reduceIte] at hne_in
            rcases hadj_w with hnxt | hprv
            · rw [← hnxt]; exact env_mem_compElems r.hmatch hblk_cl hw_id hw_comp
            · exact False.elim (hne_in hprv)
        · -- `x` is strictly interior to `run`!
          rcases List.append_of_mem hxin with ⟨pre, post, hsp⟩
          have hpre_ne : pre ≠ [] := by
            intro hnil; subst hnil
            have := congrArg List.head? hsp
            simp at this; exact hxl this.symm
          have hpost_ne : post ≠ [] := by
            intro hnil; subst hnil
            have h1 : (r.env l :: mid ++ [r.env r']).getLast (List.cons_ne_nil _ _) =
                      (pre ++ [x]).getLast (by simp) := by
              have hopt := congrArg List.getLast? hsp
              have hl1 : (r.env l :: mid ++ [r.env r']).getLast? =
                  some ((r.env l :: mid ++ [r.env r']).getLast (List.cons_ne_nil _ _)) :=
                List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
              have hl2 : (pre ++ [x]).getLast? = some ((pre ++ [x]).getLast (by simp)) :=
                List.getLast?_eq_some_getLast (by simp)
              rw [hl1, hl2] at hopt
              exact Option.some.inj hopt
            rw [getLast_cons_append_singleton, getLast_append_singleton] at h1
            exact hxr h1.symm
          have hfwd' : IsStepRun n fwd (pre ++ [x] ++ post) := by
            simpa [List.append_assoc] using (hsp ▸ hfwd)
          have hnxt_in := (isStepRun_interior_nbs hfwd' hpre_ne hpost_ne).1
          rw [List.append_assoc, List.singleton_append, ← hsp] at hnxt_in
          exact hrun_sub _ hnxt_in

theorem compElems_subset_flatten {env : Nat → Nat} {comp : List Nat}
    {ts : List SymTok} {ss : List (List (List Nat))} (hmatch : SegsMatch env ts ss) :
    ∀ x ∈ compElems comp ts ss, x ∈ ss.flatten.flatten := by
  induction ts generalizing ss with
  | nil =>
    cases ss with | nil => simp [compElems] | cons _ _ => exact False.elim hmatch
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim hmatch
    | cons s srest =>
      intro x hx
      simp only [List.flatten_cons, List.flatten_append]
      cases t with
      | gap => exact List.mem_append_right _ (ih hmatch.2 x hx)
      | sing a =>
        simp only [compElems, List.mem_append] at hx
        rcases hx with hx1 | hx2
        · split at hx1
          · exact List.mem_append_left _ hx1
          · cases hx1
        · exact List.mem_append_right _ (ih hmatch.2 x hx2)
      | blk l r =>
        simp only [compElems, List.mem_append] at hx
        rcases hx with hx1 | hx2
        · split at hx1
          · exact List.mem_append_left _ hx1
          · cases hx1
        · exact List.mem_append_right _ (ih hmatch.2 x hx2)

/-- Elements NOT in `compElems` (tracked tokens outside `comp`, or any run in any gap)
    are disjoint from `compElems` by `pi.Nodup`! -/
theorem compElems_disjoint_outside_id {env : Nat → Nat} {comp : List Nat}
    {ts : List SymTok} {ss : List (List (List Nat))}
    (hmatch : SegsMatch env ts ss) (hnd : ss.flatten.flatten.Nodup)
    (hblk_cl : ∀ l r, .blk l r ∈ ts → (l ∈ comp ↔ r ∈ comp))
    {id : Nat} (hid : id ∈ tokenIds ts) (hnot : id ∉ comp) :
    env id ∉ compElems comp ts ss := by
  induction ts generalizing ss with
  | nil => cases hid
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim hmatch
    | cons s srest =>
      rcases hmatch with ⟨ht, hrest⟩
      have hnd_app : (s.flatten ++ srest.flatten.flatten).Nodup := by
        simpa [List.flatten_cons, List.flatten_append] using hnd
      have hdisj := (List.nodup_append.mp hnd_app).2.2
      have hnd_r : srest.flatten.flatten.Nodup := (List.nodup_append.mp hnd_app).2.1
      have hblk_r : ∀ l r, .blk l r ∈ rest → (l ∈ comp ↔ r ∈ comp) :=
        fun l r hm => hblk_cl l r (List.mem_cons_of_mem _ hm)
      have hce_sub := compElems_subset_flatten (comp := comp) hrest
      cases t with
      | gap =>
        simp only [tokenIds] at hid
        exact ih hrest hnd_r hblk_r hid
      | sing a =>
        simp only [TokMatches] at ht; subst ht
        simp only [tokenIds, List.mem_cons] at hid
        rcases hid with rfl | hm
        · have hmf : memNat comp id = false := by
            cases h' : memNat comp id
            · rfl
            · exact False.elim (hnot ((memNat_eq_true_iff comp id).mp h'))
          simp only [compElems, hmf, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          intro hbad
          exact hdisj (env id) (by simp) (env id) (hce_sub _ hbad) rfl
        · simp only [compElems, List.mem_append]
          rintro (hx1 | hx2)
          · split at hx1
            · exact hdisj (env id) hx1 (env id) (segsMatch_mem_flatten hrest hm) rfl
            · cases hx1
          · exact ih hrest hnd_r hblk_r hm hx2
      | blk l r =>
        rcases ht with ⟨mid, rfl⟩
        simp only [tokenIds, List.mem_cons] at hid
        rcases hid with rfl | rfl | hm
        · have hmf : memNat comp id = false := by
            cases h' : memNat comp id
            · rfl
            · exact False.elim (hnot ((memNat_eq_true_iff comp id).mp h'))
          simp only [compElems, hmf, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          intro hbad
          exact hdisj (env id) (by simp) (env id) (hce_sub _ hbad) rfl
        · have hl_not : l ∉ comp := fun hl => hnot ((hblk_cl l id (List.mem_cons_self ..)).mp hl)
          have hmf : memNat comp l = false := by
            cases h' : memNat comp l
            · rfl
            · exact False.elim (hl_not ((memNat_eq_true_iff comp l).mp h'))
          simp only [compElems, hmf, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          intro hbad
          exact hdisj (env id) (by simp) (env id) (hce_sub _ hbad) rfl
        · simp only [compElems, List.mem_append]
          rintro (hx1 | hx2)
          · split at hx1
            · exact hdisj (env id) hx1 (env id) (segsMatch_mem_flatten hrest hm) rfl
            · cases hx1
          · exact ih hrest hnd_r hblk_r hm hx2

/-- Strip `.gap` segments from `(ts, ss)` simultaneously, proving that if every gap
    element is absent from `compElems` and `compElems` covers all `< n`, every gap is empty! -/
def stripGapSegs : List SymTok → List (List (List Nat)) → List (List (List Nat))
  | [], [] => []
  | .gap :: ts, _ :: ss => stripGapSegs ts ss
  | _ :: ts, s :: ss => s :: stripGapSegs ts ss
  | _, _ => []

theorem stripGapSegs_match {env : Nat → Nat} {ts : List SymTok} {ss : List (List (List Nat))}
    (hmatch : SegsMatch env ts ss) :
    SegsMatch env (stripGaps ts) (stripGapSegs ts ss) := by
  induction ts generalizing ss with
  | nil =>
    cases ss with
    | nil => trivial
    | cons _ _ => exact False.elim hmatch
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim hmatch
    | cons s srest =>
      cases t with
      | gap => exact ih hmatch.2
      | sing a => exact ⟨hmatch.1, ih hmatch.2⟩
      | blk l r => exact ⟨hmatch.1, ih hmatch.2⟩

theorem stripGapSegs_flatten_eq {n : Nat} {env : Nat → Nat} {comp : List Nat}
    {ts : List SymTok} {ss : List (List (List Nat))}
    (hmatch : SegsMatch env ts ss)
    (hnd : ss.flatten.flatten.Nodup)
    (hval : ∀ r ∈ ss.flatten, IsCycRun n r)
    (hfull : ∀ x ∈ ss.flatten.flatten, x ∈ compElems comp ts ss) :
    (stripGapSegs ts ss).flatten = ss.flatten := by
  induction ts generalizing ss with
  | nil =>
    cases ss with | nil => rfl | cons _ _ => exact False.elim hmatch
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim hmatch
    | cons s srest =>
      have hnd_app : (s.flatten ++ srest.flatten.flatten).Nodup := by
        simpa [List.flatten_cons, List.flatten_append] using hnd
      have hdisj := (List.nodup_append.mp hnd_app).2.2
      have hnd_r : srest.flatten.flatten.Nodup := (List.nodup_append.mp hnd_app).2.1
      have hval_r : ∀ r ∈ srest.flatten, IsCycRun n r :=
        fun r hr => hval r (List.mem_append_right _ hr)
      cases t with
      | gap =>
        have hs_nil : s = [] := by
          cases s with
          | nil => rfl
          | cons r0 rs0 =>
            exfalso
            have hr0 : IsCycRun n r0 := hval r0 (by simp)
            have hne0 : r0 ≠ [] := isCycRun_ne_nil hr0
            let x := r0.head hne0
            have hx_s : x ∈ (r0 :: rs0).flatten := List.mem_flatten.mpr ⟨r0, List.mem_cons_self .., List.head_mem hne0⟩
            have hx_all : x ∈ ((r0 :: rs0) :: srest).flatten.flatten := by
              simp only [List.flatten_cons, List.flatten_append]
              exact List.mem_append_left _ hx_s
            have hx_ce : x ∈ compElems comp rest srest := hfull x hx_all
            have hx_sr : x ∈ srest.flatten.flatten := compElems_subset_flatten hmatch.2 x hx_ce
            exact hdisj x hx_s x hx_sr rfl
        subst hs_nil
        simp only [stripGapSegs, List.flatten_cons, List.nil_append]
        apply ih hmatch.2 hnd_r hval_r
        intro x hx
        exact hfull x (by simp only [List.flatten_cons, List.flatten_append]; exact List.mem_append_right _ hx)
      | sing a =>
        simp only [stripGapSegs, List.flatten_cons]
        congr 1
        apply ih hmatch.2 hnd_r hval_r
        intro x hx
        have hx_ce := hfull x (by simp only [List.flatten_cons, List.flatten_append]; exact List.mem_append_right _ hx)
        simp only [compElems, List.mem_append] at hx_ce
        rcases hx_ce with hx1 | hx2
        · exfalso
          split at hx1
          · exact hdisj x hx1 x hx rfl
          · cases hx1
        · exact hx2
      | blk l r =>
        simp only [stripGapSegs, List.flatten_cons]
        congr 1
        apply ih hmatch.2 hnd_r hval_r
        intro x hx
        have hx_ce := hfull x (by simp only [List.flatten_cons, List.flatten_append]; exact List.mem_append_right _ hx)
        simp only [compElems, List.mem_append] at hx_ce
        rcases hx_ce with hx1 | hx2
        · exfalso
          split at hx1
          · exact hdisj x hx1 x hx rfl
          · cases hx1
        · exact hx2

/-- **Corollaries of Cycle Closure**: if `comp := reachComp st.tokens st.edges start` is closed
    (`compIsClosed = true`) on a realized well-formed state `st`, then:
    (1) `compCoversAll st.tokens comp = true` (no proper subcycles!), AND
    (2) stripping all `.gap` tokens preserves `Realizes`! -/
theorem closed_reachComp_implies_spanning {n : Nat} {pi : List Nat} {st : SymState}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (hwf : WFState st)
    (hreal : Realizes n pi st) {start : Nat} (hstart : start ∈ tokenIds st.tokens)
    (hclosed : compIsClosed st.tokens st.edges (reachComp st.tokens st.edges start) = true) :
    compCoversAll st.tokens (reachComp st.tokens st.edges start) = true ∧
    Realizes n pi { st with tokens := stripGaps st.tokens, cycle := true } := by
  rcases hreal with ⟨r⟩
  have hedges_in : ∀ e ∈ st.edges, e.1 ∈ tokenIds st.tokens ∧ e.2 ∈ tokenIds st.tokens :=
    fun e he => ⟨(hwf.edges_ok e he).2.1, (hwf.edges_ok e he).2.2.1⟩
  have ⟨hs_in, hcomp_sub, hblk_cl, hedge_cl⟩ := reachComp_spec st.tokens st.edges start hstart hedges_in
  have hfull := closedComp_covers_all hn hperm hwf r ⟨start, hs_in⟩ hcomp_sub hblk_cl hedge_cl hclosed
  have hnd : r.segs.flatten.flatten.Nodup := by
    rw [r.hruns, maximalRuns_flatten]; exact isPerm_nodup hperm
  constructor
  · apply (compCoversAll_iff st.tokens _).mpr
    intro id hid
    by_cases hmem : id ∈ reachComp st.tokens st.edges start
    · exact hmem
    · exfalso
      have hin := hfull (r.env id) (realization_env_lt hperm r hid)
      exact compElems_disjoint_outside_id r.hmatch hnd hblk_cl hid hmem hin
  · refine ⟨⟨r.env, stripGapSegs st.tokens r.segs, stripGapSegs_match r.hmatch, ?_, r.hedges⟩⟩
    rw [stripGapSegs_flatten_eq r.hmatch hnd
      (fun run hrun => maximalRuns_valid hperm run (r.hruns ▸ hrun))
      (fun x hx => hfull x ((isPerm_mem_iff hperm x).mp (by rwa [r.hruns, maximalRuns_flatten] at hx)))]
    exact r.hruns

/-- **Soundness of `impossibleCycle`**: any realized well-formed state fails `isImpossibleCycle`. -/
theorem impossibleCycle_sound {n : Nat} {pi : List Nat} {st : SymState}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (hwf : WFState st)
    (hreal : Realizes n pi st) (himp : isImpossibleCycle st = true) :
    False := by
  unfold isImpossibleCycle at himp
  rcases List.any_eq_true.mp himp with ⟨start, hstart, hcond⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
  rcases hcond with ⟨hclosed, hnot_cov | hadj_strip⟩
  · have ⟨hcov, _⟩ := closed_reachComp_implies_spanning hn hperm hwf hreal hstart hclosed
    rw [hcov] at hnot_cov; cases hnot_cov
  · have ⟨_, hreal_strip⟩ := closed_reachComp_implies_spanning hn hperm hwf hreal hstart hclosed
    exact impossibleAdjacent_sound hreal_strip hadj_strip

end Pancake.Proof
