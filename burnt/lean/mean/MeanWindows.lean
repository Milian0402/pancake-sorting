import mean.MeanTrial

/-!
# Counting oriented windows in a signed stack

A valid oriented cut is identified by either of its slots. Thus the
blue target matching determines the next cut and also the previous
one. An oriented window is determined by its length, one mark and
that mark's position. No distributional assumption is needed.
-/

namespace BurntMean.Coins

variable {w : List Int} {n k : Nat} {a b : Mark} {ms ns : List Mark}

/-- A directed window of k cuts. It need not be playable. -/
structure Window (w : List Int) (k : Nat) (ms : List Mark) : Prop where
  length : ms.length = k
  bounds : ∀ m ∈ ms, 1 ≤ m.1 ∧ m.1 < w.length
  fresh : (ms.map Prod.fst).Nodup
  chain : ∀ a ns, ms = a :: ns → Linked w (display w a).1 ns

theorem Trial.window {j : Nat} (tr : Trial w k j ms) :
    Window w (k+1) ((j,true) :: ms) := by
  refine ⟨by rw [List.length_cons,tr.length],tr.bounds,tr.fresh,?_⟩
  rintro a ns h
  obtain ⟨rfl,rfl⟩ := List.cons.inj h
  exact tr.linked

private def atPos (w : List Int) (i : Nat) := (w[i]?).getD 0

private theorem unique_label (hw : w ∈ sample n) {i j : Nat} (hi : i < w.length)
    (hj : j < w.length) (e : (atPos w i).natAbs = (atPos w j).natAbs) : i = j := by
  have nd := (mem_sample.mp hw).symm.nodup List.nodup_range'
  have im : i < (w.map Int.natAbs).length := by simpa using hi
  have jm : j < (w.map Int.natAbs).length := by simpa using hj
  apply (List.getElem_inj (h₀ := im) (h₁ := jm) nd).mp
  simp only [atPos,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] at e
  rw [List.getElem_map,List.getElem_map]
  exact e

private theorem opposite (hw : w ∈ sample n) {i j : Nat} (hi : i < w.length)
    (hj : j < w.length) (e : atPos w i = -atPos w j) : False := by
  have eq := unique_label hw hi hj (by rw [e,Int.natAbs_neg])
  subst j
  have zero : atPos w i = 0 := by omega
  have hx : atPos w i ∈ w := by
    simp only [atPos,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  exact (BurntLimit.valid_of_labels (mem_sample.mp hw)).2 (zero ▸ hx)

theorem input_unique (hw : w ∈ sample n)
    (ha : 1 ≤ a.1 ∧ a.1 < w.length) (hb : 1 ≤ b.1 ∧ b.1 < w.length)
    (eq : (display w a).2 = (display w b).2) : a = b := by
  obtain ⟨i,s⟩ := a
  obtain ⟨j,t⟩ := b
  dsimp at ha hb
  cases s <;> cases t
  · change -atPos w (i-1) = -atPos w (j-1) at eq
    have := unique_label hw (i := i-1) (j := j-1) (by omega) (by omega)
      (by rw [Int.neg_inj.mp eq])
    rw [show i = j by omega]
  · change -atPos w (i-1) = atPos w j at eq
    exact False.elim (opposite hw hb.2 (by omega) eq.symm)
  · change atPos w i = -atPos w (j-1) at eq
    exact False.elim (opposite hw ha.2 (by omega) eq)
  · change atPos w i = atPos w j at eq
    rw [unique_label hw ha.2 hb.2 (by rw [eq])]

theorem output_unique (hw : w ∈ sample n)
    (ha : 1 ≤ a.1 ∧ a.1 < w.length) (hb : 1 ≤ b.1 ∧ b.1 < w.length)
    (eq : (display w a).1 = (display w b).1) : a = b := by
  have swap (m : Mark) : (display w (m.1,!m.2)).2 = (display w m).1 := by
    cases h : m.2 <;> simp [display,h]
  have e := input_unique (a := (a.1,!a.2)) (b := (b.1,!b.2)) hw ha hb
    (by rw [swap,swap,eq])
  simpa [Prod.ext_iff] using e

private theorem right_unique (hw : w ∈ sample n)
    (ma : ∀ m ∈ ms, 1 ≤ m.1 ∧ m.1 < w.length)
    (mb : ∀ m ∈ ns, 1 ≤ m.1 ∧ m.1 < w.length)
    {x : Int} (ha : Linked w x ms) (hb : Linked w x ns) (len : ms.length = ns.length) :
    ms = ns := by
  induction ms generalizing x ns with
  | nil => cases ns <;> simp_all
  | cons a ms ih =>
    cases ns with
    | nil => simp at len
    | cons b ns =>
      rw [Linked] at ha hb
      have eq := input_unique hw (ma _ (.head _)) (mb _ (.head _)) (by omega)
      subst b
      rw [ih (fun _ h => ma _ (.tail _ h)) (fun _ h => mb _ (.tail _ h))
        ha.2 hb.2 (by simpa using len)]

private theorem after_mark {p r : List Mark} (h : Window w k (p ++ a :: r)) :
    Linked w (display w a).1 r := by
  have pass {u : List Mark} {x : Int} (link : Linked w x (u ++ a :: r)) :
      Linked w (display w a).1 r := by
    induction u generalizing x with
    | nil => exact (show Linked w x (a :: r) from link).2
    | cons b u ih =>
      rw [List.cons_append,Linked] at link
      exact ih link.2
  have ch := h.chain
  cases p with
  | nil => exact ch _ _ rfl
  | cons b u => exact pass (ch b _ rfl)

private theorem earlier (hw : w ∈ sample n) {p q r s : List Mark} {i : Nat}
    (hp : Window w k (p ++ a :: r)) (hq : Window w k (q ++ a :: s))
    (lp : p.length = i) (lq : q.length = i) : p = q := by
  induction i generalizing p q a r s with
  | zero => simp [List.length_eq_zero_iff.mp lp,List.length_eq_zero_iff.mp lq]
  | succ i ih =>
    have neP : p ≠ [] := by rintro rfl; simp at lp
    have neQ : q ≠ [] := by rintro rfl; simp at lq
    obtain ⟨u,b,rfl⟩ : ∃ u b, p = u ++ [b] := ⟨_,_,(List.dropLast_concat_getLast neP).symm⟩
    obtain ⟨v,c,rfl⟩ : ∃ v c, q = v ++ [c] := ⟨_,_,(List.dropLast_concat_getLast neQ).symm⟩
    simp only [List.append_assoc,List.singleton_append] at hp hq
    have e := after_mark hp
    have f := after_mark hq
    rw [Linked] at e f
    have eq := output_unique hw (hp.bounds b (by simp)) (hq.bounds c (by simp)) (by omega)
    subst c
    rw [ih hp hq (by simpa using lp) (by simpa using lq)]

/-- Specifying one oriented cut at a given index fixes the whole window. -/
theorem window_unique (hw : w ∈ sample n) {p q r s : List Mark}
    (hp : Window w k (p ++ a :: r)) (hq : Window w k (q ++ a :: s))
    (len : p.length = q.length) : p ++ a :: r = q ++ a :: s := by
  have eq := earlier hw hp hq len rfl
  subst q
  have e : r.length = s.length := by
    have e := hp.length.trans hq.length.symm
    simpa using e
  have tail := right_unique hw
    (fun _ m => hp.bounds _ (List.mem_append.mpr (.inr (.tail _ m))))
    (fun _ m => hq.bounds _ (List.mem_append.mpr (.inr (.tail _ m))))
    (after_mark hp) (after_mark hq) e
  rw [tail]

private theorem encode {α β : Type} {xs : List α} (ys : List β) (R : α → β → Prop)
    (nd : xs.Nodup) (total : ∀ x ∈ xs, ∃ y ∈ ys, R x y)
    (unique : ∀ x ∈ xs, ∀ z ∈ xs, ∀ y, R x y → R z y → x = z) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨y,mem,wit⟩ := total x (.head _)
    obtain ⟨p,q,rfl⟩ := List.append_of_mem mem
    have rest : ∀ z ∈ xs, ∃ u ∈ p ++ q, R z u := by
      intro z hz
      obtain ⟨u,hu,claim⟩ := total _ (.tail _ hz)
      refine ⟨u,?_,claim⟩
      rw [List.mem_append,List.mem_cons] at hu
      rcases hu with h|rfl|h
      · exact List.mem_append.mpr (.inl h)
      · exact False.elim (fresh ((unique z (.tail _ hz) x (.head _) u claim wit) ▸ hz))
      · exact List.mem_append.mpr (.inr h)
    have bound := ih _ tail rest (fun _ h _ g => unique _ (.tail _ h) _ (.tail _ g))
    simp only [List.length_append,List.length_cons] at bound ⊢
    omega

private def marks (xs : List Nat) := xs.map (fun i => (i,true)) ++ xs.map (fun i => (i,false))

private theorem mem_marks {xs : List Nat} (h : a.1 ∈ xs) : a ∈ marks xs := by
  obtain ⟨i,s⟩ := a
  cases s <;> simp [marks,h]

private theorem marks_size (xs : List Nat) : (marks xs).length = 2 * xs.length := by
  simp [marks,Nat.two_mul]

variable {ws : List (List Mark)}

/-- At most two starting orientations per rank for any fixed positive length. -/
theorem window_count (hw : w ∈ sample n) (hk : 0 < k)
    (nd : ws.Nodup) (ok : ∀ u ∈ ws, Window w k u) : ws.length ≤ 2*w.length := by
  let codes := marks (List.range w.length)
  have length : codes.length = 2*w.length := by simp [codes,marks_size]
  rw [← length]
  apply encode codes (fun u m => ∃ r, u = m :: r) nd
  · intro u hu
    have window := ok u hu
    cases u with
    | nil => have := window.length; simp at this; omega
    | cons m r =>
      exact ⟨m,mem_marks (List.mem_range.mpr (window.bounds m (.head _)).2),r,rfl⟩
  · rintro u hu v hv m ⟨r,rfl⟩ ⟨s,rfl⟩
    exact window_unique (p := []) (q := []) hw (ok _ hu) (ok _ hv) rfl

private def marked_positions (k : Nat) (ranks : List Nat) :=
  (List.range k).flatMap fun j => (marks ranks).map fun m => (j,m)

private theorem positions_size (k : Nat) (rs : List Nat) :
    (marked_positions k rs).length = 2*k*rs.length := by
  induction k with
  | zero => simp [marked_positions]
  | succ k ih =>
    unfold marked_positions at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,
      List.flatMap_singleton,List.length_map,marks_size,Nat.mul_succ,Nat.add_mul]

/-- A cut used in one of k positions has two possible orientations.
Summing this estimate over a list of b damaged ranks costs 2kb. -/
theorem windows_touching (hw : w ∈ sample n) (ranks : List Nat)
    (nd : ws.Nodup) (ok : ∀ u ∈ ws, Window w k u)
    (touch : ∀ u ∈ ws, ∃ m ∈ u, m.1 ∈ ranks) :
    ws.length ≤ 2*k*ranks.length := by
  rw [← positions_size]
  let R := fun (u : List Mark) (code : Nat × Mark) =>
    ∃ p r, u = p ++ code.2 :: r ∧ p.length = code.1
  apply encode _ R nd
  · intro u hu
    obtain ⟨m,hm,mr⟩ := touch u hu
    obtain ⟨p,r,rfl⟩ := List.append_of_mem hm
    have len := (ok _ hu).length
    simp only [List.length_append,List.length_cons] at len
    refine ⟨(p.length,m),?_,p,r,rfl,rfl⟩
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show p.length < k by omega),
      List.mem_map.mpr ⟨_,mem_marks mr,rfl⟩⟩
  · rintro u hu v hv code ⟨p,r,rfl,lp⟩ ⟨q,s,rfl,lq⟩
    exact window_unique hw (ok _ hu) (ok _ hv) (lp.trans lq.symm)

theorem windows_at_rank (hw : w ∈ sample n) (i : Nat)
    (nd : ws.Nodup) (ok : ∀ u ∈ ws, Window w k u)
    (touch : ∀ u ∈ ws, i ∈ u.map Prod.fst) : ws.length ≤ 2*k := by
  have all : ∀ u ∈ ws, ∃ m ∈ u, m.1 ∈ [i] := by
    intro u hu
    obtain ⟨m,hm,e⟩ := List.mem_map.mp (touch _ hu)
    exact ⟨m,hm,List.mem_singleton.mpr e⟩
  simpa using windows_touching hw [i] nd ok all

end BurntMean.Coins
