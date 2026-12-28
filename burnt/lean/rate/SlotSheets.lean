import rate.OrientSlots

/-!
Insert precisely the unmarked good boundaries in the real slot matching.
The resulting partial injection uses an orientation constructed from
the incidence relation. Its labels are the original signed link names,
including when a link is traversed backwards.
-/
namespace BurntLimit.Rate.Freezing
open Clocks Scan
open scoped Classical

variable {n h k r L t : Nat} {D : Data h L k r} {v : State} {S : Signals}
    {x y z : Slot} {i j : Nat} {e f : Int × Int} {es : Links}

def decode (a : Int) : Slot := (a.natAbs,decide (a < 0))

theorem decode_eq {a b : Int} (e : decode a = decode b) : a = b := by
  simp [decode] at e
  omega

def Joins (e : Int × Int) (x y : Slot) :=
  (x = decode e.1 ∧ y = decode e.2) ∨ (x = decode e.2 ∧ y = decode e.1)

theorem Joins.symm (p : Joins e x y) : Joins e y x :=
  p.elim (fun h => .inr h.symm) (fun h => .inl h.symm)

theorem Joins.route (p : Joins e x y) (F : Ground) : F.Route x.1 y.1 1 [e] := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .added _ _
  · exact .backward _ _

private theorem slot_mem (m : e ∈ es) (p : Joins e x y) : x ∈ (ports es).map decode := by
  induction es with
  | nil => contradiction
  | cons a es ih =>
    obtain ⟨u,w⟩ := a
    rcases List.mem_cons.mp m with rfl|u
    · rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .head _
      · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (ih u))

private theorem slot_rule (nd : (ports es).Nodup)
    (m : e ∈ es) (p : Joins e x y) (u : f ∈ es) (q : Joins f x z) :
    x ≠ y ∧ e = f ∧ y = z := by
  induction es with
  | nil => contradiction
  | cons a es ih =>
    obtain ⟨a,b⟩ := a
    have d : ((ports ((a,b)::es)).map decode).Nodup :=
      List.pairwise_map.mpr (nd.imp (fun ne eq => ne (decode_eq eq)))
    simp only [ports,List.map_cons,List.nodup_cons,List.mem_cons,not_or] at d
    rcases List.mem_cons.mp m with rfl|m <;> rcases List.mem_cons.mp u with rfl|u
    · simp only [Joins] at p q
      grind
    · have off := slot_mem u q
      rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact False.elim (d.1.2 off)
      · exact False.elim (d.2.1 off)
    · have off := slot_mem m p
      rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact False.elim (d.1.2 off)
      · exact False.elim (d.2.1 off)
    · simp only [ports,List.nodup_cons] at nd
      exact ih nd.2.2 m u

/-- Input on real pieces prior to adding the temporary links. The rank
of an exit counts from the end opposite to that exit. In a real piece
the rank increases along each direction of traversal. -/
structure Sheet (n : Nat) (D : Data h L k r) (S : Signals) (v : State) (t : Nat) where
  real : Pairing
  piece : Nat → Nat
  rank : Slot → Nat
  old : ∀ a b, real.bond a b → D.ground.Route a.1 b.1 1 []
  within : ∀ a b, real.bond a b → a.1 ∈ List.range' 1 n
  rise : ∀ a b, real.bond a b → piece a.1 = piece b.1 ∧ rank a < rank (turn b)
  ports : (Scan.ports D.good).Nodup
  inside : ∀ a ∈ Scan.ports D.good, a.natAbs ∈ List.range' 1 n
  free : ∀ a b, real.bond a b → a ∉ (Scan.ports D.good).map decode
  owner : ∀ a ∈ D.bands, S.owner a.item = some a.row
  bounded : ∀ i j, S.owner i = some j → j < k
  apart : ∀ a ∈ D.bands, ∀ b ∈ D.bands, v a.row = t → v b.row = t →
    piece a.item = piece b.item → a = b
  uniform : ∀ a b, real.bond a b → S.owner a.1 = S.owner b.1
  nextReal : ∀ a b, real.bond a b →
    ∃ q, S.reply t a ((S.owner a.1).map v) = some (turn b,q)
  nextSeam : ∀ e ∈ D.good, ∀ a b, Joins e a b →
    ∃ q, S.reply t a ((S.owner a.1).map v) = some (turn b,q) ∧
      ∀ j, S.owner b.1 = some j → S.owner a.1 ≠ some j →
        q ∈ ids k D.eligible.length ∧ Freezing.edge k D.eligible q = e

namespace Sheet
variable (P : Sheet n D S v t)

def Extra (D : Data h L k r) (v : State) (x y : Slot) :=
  ∃ e, D.unmarked v e ∧ Joins e x y

theorem away (old : P.real.bond x y) (fresh : Extra D v x z) : False := by
  obtain ⟨e,m,q⟩ := fresh
  exact P.free _ _ old (slot_mem m.1 q)

def combined : Pairing where
  bond a b := P.real.bond a b ∨ Extra D v a b
  symmetric := by
    rintro a b (m|⟨e,h,q⟩)
    · exact .inl (P.real.symmetric m)
    · exact .inr ⟨e,h,q.symm⟩
  proper := by
    rintro a (m|⟨e,h,q⟩)
    · exact P.real.proper m
    · exact (slot_rule P.ports h.1 q h.1 q).1 rfl
  unique := by
    rintro a b c (p|p) (q|q)
    · exact P.real.unique p q
    · exact False.elim (P.away p q)
    · exact False.elim (P.away q p)
    · obtain ⟨e,m,p⟩ := p
      obtain ⟨f,u,q⟩ := q
      exact (slot_rule P.ports m.1 p u.1 q).2.2

def attached (D : Data h L k r) (v : State) (x : Slot) (e : Int × Int) :=
  D.unmarked v e ∧ ∃ y, Joins e x y

noncomputable def labels (i : Nat) : Links :=
  if has : ∃ e, attached D v (P.combined.outgoing i) e then [has.choose] else []

theorem label_old {b : Slot} (p : P.real.bond (P.combined.outgoing i) b) :
    P.labels i = [] := by
  apply dif_neg
  rintro ⟨e,m,y,h⟩
  exact P.away p ⟨_,m,h⟩

theorem label_new {b : Slot} (m : D.unmarked v e)
    (p : Joins e (P.combined.outgoing i) b) : P.labels i = [e] := by
  have a : ∃ f, attached D v (P.combined.outgoing i) f := ⟨e,m,b,p⟩
  obtain ⟨z,q⟩ := a.choose_spec.2
  rw [labels,dif_pos a,(slot_rule P.ports a.choose_spec.1.1 q m.1 p).2.1]

theorem attached_of_mem (m : e ∈ P.labels i) : attached D v (P.combined.outgoing i) e := by
  unfold labels at m
  split at m
  · rename_i h
    rw [List.mem_singleton.mp m]
    exact h.choose_spec
  · contradiction

private theorem label_unique (p : e ∈ P.labels i) (q : e ∈ P.labels j) : i = j := by
  obtain ⟨m,y,left⟩ := P.attached_of_mem p
  obtain ⟨_,z,right⟩ := P.attached_of_mem q
  have same : P.combined.outgoing i = P.combined.outgoing j ∨
      Joins e (P.combined.outgoing i) (P.combined.outgoing j) := by
    unfold Joins at *
    grind
  rcases same with eq|hit
  · exact congrArg Prod.fst eq
  have no := Pairing.opposite (A := P.combined) (x := P.combined.outgoing i)
    (y := P.combined.outgoing j) (.inr ⟨e,m,hit⟩)
  exact False.elim ((no.mp ((P.combined.chosen _).mpr rfl)) ((P.combined.chosen _).mpr rfl))

noncomputable def road : Road n D S v t where
  graph := P.combined.track
  side := P.combined.side
  labels := P.labels
  piece := P.piece
  rank i := P.rank (P.combined.outgoing i)
  position := by
    rintro a b (p|⟨e,m,q⟩)
    · exact P.within _ _ p
    · have h := slot_mem m.1 q
      obtain ⟨z,mz,eq⟩ := List.mem_map.mp h
      have pos := P.inside z mz
      change (decode z).1 ∈ List.range' 1 n at pos
      rw [eq] at pos
      exact pos
  edge := by
    rintro a b (p|⟨e,m,q⟩)
    · rw [P.label_old p]
      exact P.old _ _ p
    · rw [P.label_new m q]
      exact q.route _
  free := fun _ _ m => (P.attached_of_mem m).1
  single := by
    intro i
    unfold labels
    split <;> simp
  unique := fun _ _ _ a b => P.label_unique a b
  real := by
    rintro a b (p|⟨e,m,q⟩) eq
    · have h := P.rise _ _ p
      rw [turn_turn] at h
      exact h
    · rw [P.label_new m q] at eq
      contradiction
  owner := P.owner
  bounded := P.bounded
  apart := P.apart
  localStep := by
    rintro a b (p|⟨e,m,q⟩)
    · obtain ⟨i,num⟩ := P.nextReal _ _ p
      rw [turn_turn] at num
      exact ⟨i,num,fun _ own diff => False.elim (diff ((P.uniform _ _ p).trans own))⟩
    · obtain ⟨i,num,seen⟩ := P.nextSeam e m.1 _ _ q
      rw [turn_turn] at num
      refine ⟨i,num,?_⟩
      intro j own diff
      obtain ⟨a,b⟩ := seen _ own diff
      exact ⟨a,by rw [b,P.label_new m q];exact .head _⟩

/-- All surviving real adjacencies and retained temporary links are
present in the directed graph, up to choice of traversal direction. -/
def Joined (P : Sheet n D S v t) (frozen : Links) (x y : Slot) :=
  P.real.bond x y ∨ ∃ e ∈ frozen, Joins e x y

theorem Joined.symm {P : Sheet n D S v t} {frozen : Links} (p : P.Joined frozen x y) :
    P.Joined frozen y x := by
  rcases p with m|⟨e,m,q⟩
  · exact .inl (P.real.symmetric m)
  · exact .inr ⟨e,m,q.symm⟩

variable {P} {frozen : Links}

theorem Joined.forward (p : P.Joined frozen x y)
    (live : ∀ e ∈ frozen, D.unmarked v e) (out : P.combined.Chosen x) :
    (P.road.retain frozen).step x.1 y.1 := by
  have oriented := (P.combined.chosen _).mp out
  rcases p with old|⟨e,m,q⟩
  · refine ⟨P.combined.follows (.inl old) out,?_⟩
    change P.labels x.1 ⊆ frozen
    have eq := P.label_old (i := x.1) (b := y) (by rwa [← oriented])
    rw [eq]
    exact List.nil_subset _
  have tagged := live e m
  refine ⟨P.combined.follows (.inr ⟨e,tagged,q⟩) out,?_⟩
  change P.labels x.1 ⊆ frozen
  rw [P.label_new (i := x.1) (b := y) tagged (by rwa [← oriented])]
  exact fun _ h => (List.mem_singleton.mp h).symm ▸ m

theorem Joined.directed (p : P.Joined frozen x y)
    (live : ∀ e ∈ frozen, D.unmarked v e) :
    let A := P.road.retain frozen
    A.step x.1 y.1 ∨ A.step y.1 x.1 := by
  by_cases e : P.combined.Chosen x
  · exact .inl (p.forward live e)
  have joined : P.combined.bond y x := by
    rcases p.symm with old|⟨e,m,q⟩
    · exact .inl old
    · exact .inr ⟨e,live e m,q⟩
  exact .inr (p.symm.forward live ((Pairing.opposite joined).mpr e))

end Sheet
end BurntLimit.Rate.Freezing
