import Bonds

/-!
Turning common physical adjacencies into a common signed partition.
We cut at every missing adjacency, then recover each oriented piece by
following the common successor relation from an exposed end.
-/

namespace BurntLimit

/-- Count a physical bond once, even though it has two displays. -/
def commonCount (xs ys : List Int) : Nat :=
  ((directed xs).filter (fun e => e ∈ bonds ys)).length

namespace Fragments

private def slots : List Int → List (Int × Option Int)
  | [] => []
  | a :: xs => (a, xs.head?) :: slots xs

private theorem slot_keys (xs : List Int) : (slots xs).map Prod.fst = xs := by
  induction xs <;> simp_all [slots]

private theorem slot_mem (xs : List Int) (a b : Int) :
    (a, some b) ∈ slots xs ↔ (a,b) ∈ directed xs := by
  induction xs with
  | nil => simp [slots, directed]
  | cons c xs ih =>
    cases xs with
    | nil => simp [slots, directed]
    | cons d xs =>
      rw [slots, directed, List.mem_cons, List.mem_cons, ih]
      simp

private theorem last_slot (xs : List Int) (a : Int) :
    ((a :: xs).getLastD 0, none) ∈ slots (a :: xs) := by
  induction xs generalizing a with
  | nil => simp [slots]
  | cons b xs ih =>
    rw [slots]
    exact .tail _ (ih b)

private theorem separate {xs : List Int} (v : Valid xs) : (xs ++ flip xs).Nodup := by
  induction xs with
  | nil => simp [flip]
  | cons a xs ih =>
    simp only [Valid, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at v
    have nd := ih ⟨v.1.2, v.2.2⟩
    have nz := v.2.1
    have dis (b : Int) (hb : b ∈ xs) : a.natAbs ≠ b.natAbs := by
      intro eq
      exact v.1.1 (eq.symm ▸ List.mem_map_of_mem hb)
    have turn : flip (a :: xs) = flip xs ++ [-a] := by simp [flip]
    rw [turn, List.cons_append, ← List.append_assoc, List.nodup_cons, List.nodup_append]
    refine ⟨?_, nd, by simp, ?_⟩
    · simp [flip]
      grind
    · simp [flip]
      grind

private theorem single {α β : Type} {ps : List (α × β)}
    (nd : (ps.map Prod.fst).Nodup) {x : α} {y z : β}
    (hy : (x,y) ∈ ps) (hz : (x,z) ∈ ps) : y = z := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hy with rfl | hy₁
    · rcases List.mem_cons.mp hz with eq | hz
      · exact congrArg Prod.snd eq.symm
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,hz,rfl⟩))
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,hy₁,rfl⟩))
      · exact ih nd.2 hy₁ hz

private theorem successor {xs : List Int} (v : Valid xs) {a b : Int}
    (e : (a,b) ∈ bonds xs) {y : Option Int}
    (hy : (a,y) ∈ slots xs) : y = some b := by
  have nd : ((slots xs ++ slots (flip xs)).map Prod.fst).Nodup := by
    rw [List.map_append, slot_keys, slot_keys]
    exact separate v
  apply single nd (List.mem_append_left _ hy)
  simpa only [List.mem_append, slot_mem, bonds] using e

private theorem display (xs : List Int) (a b : Int) :
    (a,b) ∈ directed xs ↔ ∃ p s, xs = p ++ a :: b :: s := by
  induction xs with
  | nil => simp [directed]
  | cons c xs ih =>
    constructor
    · cases xs with
      | nil => simp [directed]
      | cons d xs =>
        rw [directed, List.mem_cons, ih]
        rintro (eq | ⟨p,s,eq⟩)
        · exact ⟨[], xs, by simp at eq; simp [eq.1, eq.2]⟩
        · exact ⟨c :: p,s,by rw [eq]; rfl⟩
    · rintro ⟨_ | ⟨d,p⟩,s,eq⟩
      · simp at eq
        simp [eq.1, eq.2, directed]
      · simp only [List.cons_append, List.cons.injEq] at eq
        have h := ih.mpr ⟨p,s,eq.2⟩
        cases xs with
        | nil => simp [directed] at h
        | cons d xs => exact .tail _ h

theorem rev_mem {a b : Int} {xs : List Int} (e : (a,b) ∈ directed xs) :
    (-b,-a) ∈ directed (flip xs) := by
  obtain ⟨p,s,rfl⟩ := (display xs a b).mp e
  apply (display _ _ _).mpr
  exact ⟨flip s, flip p, by simp [flip]⟩

theorem swap {a b : Int} {xs : List Int} (e : (a,b) ∈ bonds xs) :
    (-b,-a) ∈ bonds xs := by
  rcases List.mem_append.mp e with l | r
  · exact List.mem_append_right _ (rev_mem l)
  · exact List.mem_append_left _ (by simpa only [flip_flip] using rev_mem r)

private def common (xs ys : List Int) (a b : Int) : Prop :=
  (a,b) ∈ bonds xs ∧ (a,b) ∈ bonds ys

variable {xs ys : List Int}
private theorem functional (v : Valid xs) {a b c : Int} (e : common xs ys a b)
    (f : common xs ys a c) : b = c := by
  rcases List.mem_append.mp e.1 with h | h
  · exact Option.some.inj (successor v f.1 ((slot_mem _ _ _).mpr h))
  · have u : Valid (flip xs) := by simpa using valid_flip (s := []) (p := xs) (by simpa)
    have t : (a,c) ∈ bonds (flip xs) := by
      simpa only [bonds, flip_flip, List.mem_append, or_comm] using f.1
    exact Option.some.inj (successor u t ((slot_mem _ _ _).mpr h))

private def free (R : Int → Int → Prop) (a : Int) := ∀ b, ¬R a b
private def whole (R : Int → Int → Prop) (w : List Int) :=
  ∀ a b, (a,b) ∈ directed w → R a b
private def closed (R : Int → Int → Prop) (w : List Int) :=
  w ≠ [] ∧ free R (-w.headD 0) ∧ whole R w ∧ free R (w.getLastD 0)

private theorem closed_flip {w : List Int} (h : closed (common xs ys) w) :
    closed (common xs ys) (flip w) := by
  have hd : (flip w).headD 0 = -w.getLastD 0 := by
    simp [flip, List.headD_eq_head?_getD, List.getLastD_eq_getLast?, List.head?_reverse]
    cases w.getLast? <;> simp
  have tl : (flip w).getLastD 0 = -w.headD 0 := by
    simp [flip, List.headD_eq_head?_getD, List.getLastD_eq_getLast?, List.getLast?_reverse]
    cases w.head? <;> simp
  refine ⟨by simpa [flip] using h.1, by rw [hd, Int.neg_neg]; exact h.2.2.2,
    ?_, by rw [tl]; exact h.2.1⟩
  intro a b e
  have t := h.2.2.1 (-b) (-a) (by simpa only [flip_flip] using rev_mem e)
  exact ⟨by simpa using swap t.1, by simpa using swap t.2⟩

private theorem first_free {a : Int} {t : List Int} (v : Valid (a::t)) :
    free (common (a::t) ys) (-a) := by
  have u : Valid (flip (a::t)) := by simpa using valid_flip (s := []) (p := a::t) (by simpa)
  intro b e
  have t' : (-a,b) ∈ bonds (flip (a :: t)) := by
    simpa only [bonds, flip_flip, List.mem_append, or_comm] using e.1
  have endSlot : (-a, none) ∈ slots (flip (a::t)) := by
    have ne : flip (a::t) ≠ [] := by simp [flip]
    have last : (flip (a::t)).getLastD 0 = -a := by simp [flip]
    generalize flip (a::t) = l at ne last ⊢
    cases l with
    | nil => contradiction
    | cons b s => rw [← last]; exact last_slot _ _
  have := successor u t' endSlot
  contradiction

private theorem cut_free (v : Valid xs) {a b : Int} (h : (a,b) ∈ directed xs)
    (miss : (a,b) ∉ bonds ys) :
    free (common xs ys) a ∧ free (common xs ys) (-b) := by
  constructor
  · intro c e
    have eq := Option.some.inj (successor v e.1 ((slot_mem _ _ _).mpr h))
    exact miss (eq.symm ▸ e.2)
  · intro c e
    have u : Valid (flip xs) := by simpa using valid_flip (s := []) (p := xs) (by simpa)
    have t : (-b,c) ∈ bonds (flip xs) := by
      simpa only [bonds, flip_flip, List.mem_append, or_comm] using e.1
    have eq := Option.some.inj (successor u t ((slot_mem _ _ _).mpr (rev_mem h)))
    apply miss
    simpa [← eq] using swap e.2

/-- Split a suffix. The first piece can still grow at its left end. -/
private theorem pieces (v : Valid xs) (a : Int) (t : List Int)
    (sub : ∀ i j, (i,j) ∈ directed (a::t) → (i,j) ∈ directed xs)
    (last : ((a::t).getLastD 0, none) ∈ slots xs) :
    ∃ (u : List Int) (ps : List (List Int)), u ++ ps.flatten = t ∧
      whole (common xs ys) (a::u) ∧ free (common xs ys) ((a::u).getLastD 0) ∧
      (∀ w ∈ ps, closed (common xs ys) w) ∧
      ps.length + commonCount (a::t) ys = t.length := by
  induction t generalizing a with
  | nil =>
    refine ⟨[], [], rfl, by simp [whole, directed], ?_, by simp, rfl⟩
    intro b hb
    have := successor v hb.1 last
    contradiction
  | cons b t ih =>
    obtain ⟨u,ps,eq,inside,rim,cl,count⟩ :=
      ih b (fun i j m => sub i j (.tail _ m)) last
    have pair := sub a b (.head _)
    by_cases keep : (a,b) ∈ bonds ys
    · refine ⟨b::u, ps, by simp [eq], ?_, rim, cl, ?_⟩
      · intro i j m
        rw [directed, List.mem_cons] at m
        rcases m with e | e
        · simp at e
          exact e.1.symm ▸ e.2.symm ▸ (show common xs ys a b from
            ⟨List.mem_append_left _ pair, keep⟩)
        · exact inside i j e
      · simp [commonCount, directed, keep] at count ⊢
        omega
    · have h := cut_free v pair keep
      refine ⟨[], (b::u)::ps, by simp [eq], by simp [whole, directed],
        h.1, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | m
        · exact ⟨by simp, h.2, inside, rim⟩
        · exact cl _ m
      · simp [commonCount, directed, keep] at count ⊢
        omega

private theorem partition (v : Valid xs) (ys : List Int) :
    ∃ ps : List (List Int), ps.flatten = xs ∧
      (∀ w ∈ ps, closed (common xs ys) w) ∧ ps.length + commonCount xs ys = xs.length := by
  cases xs with
  | nil => exact ⟨[],rfl,by simp,rfl⟩
  | cons a t =>
    obtain ⟨u,ps,eq,inside,rim,cl,count⟩ :=
      pieces (ys := ys) v a t (fun _ _ h => h) (last_slot t a)
    refine ⟨(a::u)::ps, by simp [eq], ?_, by simp; omega⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | m
    · exact ⟨by simp, first_free v, inside, rim⟩
    · exact cl _ m

private theorem from_head (v : Valid xs) (a : Int) {s t : List Int}
    (l : whole (common xs ys) (a::s)) (r : whole (common xs ys) (a::t))
    (endL : free (common xs ys) ((a::s).getLastD 0))
    (endR : free (common xs ys) ((a::t).getLastD 0)) : s = t := by
  induction s generalizing a t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t => exact False.elim (endL b (r a b (.head _)))
  | cons b s ih =>
    cases t with
    | nil => exact False.elim (endR b (l a b (.head _)))
    | cons c t =>
      have bc := functional v (l a b (.head _)) (r a c (.head _))
      subst c
      exact congrArg (List.cons b) (ih b (fun i j m => l i j (.tail _ m))
        (fun i j m => r i j (.tail _ m)) endL endR)

private theorem exposed {a : Int} {t : List Int} (v : Valid xs)
    (p : closed (common xs ys) (a::t)) {w : List Int}
    (q : closed (common xs ys) w) (m : a ∈ w) : a::t = w := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp m
  rcases List.eq_nil_or_concat l with rfl | ⟨l,b,rfl⟩
  ·
    exact congrArg (List.cons a) (from_head v a p.2.2.1 q.2.2.1 p.2.2.2 q.2.2.2)
  · rw [List.concat_eq_append] at q ⊢
    have e := q.2.2.1 b a ((display _ _ _).mpr ⟨l,r, by simp⟩)
    exact False.elim (p.2.1 (-b) ⟨swap e.1, swap e.2⟩)

private theorem recover (v : Valid xs) {ps qs : List (List Int)}
    (l : ∀ w ∈ ps, closed (common xs ys) w)
    (r : ∀ w ∈ qs, closed (common xs ys) w)
    (labels : (ps.flatten.map Int.natAbs).Perm (qs.flatten.map Int.natAbs)) :
    ∀ z ∈ ps.map blockKey, z ∈ qs.map blockKey := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  have cl := l p hp
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil cl.1
  have mem : a ∈ ps.flatten := List.mem_flatten.mpr ⟨_, hp, .head _⟩
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp (labels.mem_iff.mp (List.mem_map_of_mem mem))
  obtain ⟨q,hq,m⟩ := List.mem_flatten.mp hb
  refine List.mem_map.mpr ⟨q,hq,Eq.symm (blockKey_eq.mpr ?_)⟩
  rcases Int.natAbs_eq_natAbs_iff.mp eq with rfl | rfl
  · exact .inl (exposed v cl (r q hq) m)
  · exact .inr (exposed v cl (closed_flip (r q hq)) (by simp [flip]; exact ⟨_,m,by simp⟩))

private theorem unique_keys {ps : List (List Int)}
    (nd : (ps.flatten.map Int.natAbs).Nodup) (used : ∀ w ∈ ps, w ≠ []) :
    (ps.map blockKey).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatten_cons, List.map_append, List.nodup_append] at nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih nd.2.1 (fun w h => used w (.tail _ h))⟩
    intro m
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp m
    obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil (used p (.head _))
    apply nd.2.2 _ (List.mem_map_of_mem (List.mem_cons_self (a := a) (l := t))) a.natAbs _ rfl
    rcases blockKey_eq.mp eq with rfl | rfl
    · exact List.mem_map_of_mem (List.mem_flatten.mpr ⟨_,hq,.head _⟩)
    · exact List.mem_map.mpr ⟨-a, List.mem_flatten.mpr ⟨_,hq, by simp [flip]⟩, by simp⟩

private theorem matching {ps qs : List (List Int)}
    (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (p : ps.flatten = xs) (q : qs.flatten = ys)
    (l : ∀ w ∈ ps, closed (common xs ys) w)
    (r : ∀ w ∈ qs, closed (common ys xs) w) :
    (ps.map blockKey).Perm (qs.map blockKey) := by
  have nd := unique_keys (ps := ps) (by rw [p]; exact v.1) (fun w m => (l w m).1)
  have md := unique_keys (ps := qs) (by rw [q]; exact u.1) (fun w m => (r w m).1)
  have symm : common xs ys = common ys xs := by
    funext a b
    exact propext and_comm
  have sub := recover v l (qs := qs) (by rw [symm]; exact r) (by rw [p,q]; exact labels)
  have sup := recover u r (qs := ps) (by rw [← symm]; exact l) (by rw [q,p]; exact labels.symm)
  apply List.perm_iff_count.mpr
  intro z
  have n := List.nodup_iff_count.mp nd z
  have m := List.nodup_iff_count.mp md z
  have iff : z ∈ ps.map blockKey ↔ z ∈ qs.map blockKey := ⟨sub z, sup z⟩
  rw [← List.count_pos_iff, ← List.count_pos_iff] at iff
  omega

end Fragments

open Fragments

/-- All surviving physical adjacencies can be used at once. The empty
stack has zero pieces. Common adjacencies need not be disjoint. -/
theorem shared_bonds {xs ys : List Int} (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) :
    Shared xs ys (xs.length - commonCount xs ys) := by
  obtain ⟨ps,p,l,n⟩ := Fragments.partition v ys
  obtain ⟨qs,q,r,_⟩ := Fragments.partition u xs
  have perm := matching v u labels p q l r
  have len := perm.length_eq
  simp only [List.length_map] at len
  exact ⟨ps,qs,p,q,perm,by omega⟩

theorem route_by_bonds {xs ys : List Int} (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) :
    ∃ m, Path xs ys m ∧ m ≤ 2 * (xs.length - commonCount xs ys) :=
  (shared_bonds v u labels).route

end BurntLimit
