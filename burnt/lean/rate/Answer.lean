import rate.TraceChase
import rate.OrientPass
import rate.AllSafe

/-! Every projected input link, oriented from its terminal, has a
unique signed endpoint and avoids the two forbidden contacts. -/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Phases Wiring Timing FinalSteps Readings Clocks
open scoped Classical

namespace Input
open Dependencies Mounting

variable {xs ys : Word} {h i x y z lo hi : Nat} {u a : Word} {τ : Word → Nat} {fired : List Nat}
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test)

local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D
local notation "R" => Dependencies.direction xs ys sys.past D

open ComponentOrder
variable {ws : Chain} {t : Nat} {b : Dependencies.Board} {dir : Nat → Bool} {keep : List Nat}
    {d : View} {p q : Int} {rows : List Nat}

variable {v : Word} {a₁ a₂ b₁ b₂ : Nat}
local notation "F" => Classical.choose (facing sys.wire.ok)

local notation "U" => forwardWord sys d z
variable {c e j k m n : Nat} {r : Int}
open Trimming

structure Answer (d : View) (z : Nat) (p q : Int) : Prop where
  source : visitIndex p = z
  nz : p ≠ 0
  travel : Trail sys d z z (sideIndex (-p)) q
  safe : (-p,-q) ∉ directed (forwardWord sys d z) ∧ (q,p) ∉ directed (forwardWord sys d z)

include vx vy labels in
theorem Answer.unique {a₃ : Int} (first : Answer sys d z p q) (second : Answer sys d z r a₃) :
    p = r ∧ q = a₃ := by
  obtain ⟨eq,same⟩ := Trail.determined vx vy labels sys first.travel second.travel (.inl rfl)
  refine ⟨?_,same⟩
  have e := first.source.trans second.source.symm
  have np := first.nz
  have nr := second.nz
  simp only [sideIndex,visitIndex,Int.natAbs_neg] at eq e
  by_cases hp : 0 < p <;> by_cases hr : 0 < r <;> simp [hp,hr] at eq <;> omega

theorem answer (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    d = ComponentOrder.view A sys.pool kept z → (∃ x qs, Whole A kept ⟨x,z,qs⟩) →
    let live := (s.x (w.fired i)).live
    Refined s.a.out live s.left.time τ → u ∈ live → 2 ≤ u.length →
    u = (if (ComponentOrder.choose test d).sign z then U else turn U) →
    p.natAbs ∈ u.map Int.natAbs → q.natAbs ∈ u.map Int.natAbs →
    p.natAbs ≠ q.natAbs → Passage live τ (τ u) p q →
    visitIndex p = z → sends A kept (visitIndex q) →
    Answer sys d z p q := by
  intro plan w kept good s seen run live ref mu len eq mp mq diff pass start send
  have info (a : Int) (m : a.natAbs ∈ u.map Int.natAbs) :
      a ≠ 0 ∧ visitIndex a ∈ u.map visitIndex := by
    obtain ⟨b,mb,e⟩ := List.mem_map.mp m
    have nz := (s.input_sites vx vy good.contacts _ mu b mb).1
    exact ⟨by omega,List.mem_map.mpr ⟨b,mb,by simp [visitIndex,e]⟩⟩
  obtain ⟨np,mz⟩ := info p mp
  obtain ⟨nq,iq⟩ := info q mq
  rw [start] at mz
  have walk := follows vx vy labels ne hh hn sys test order i good s ref mu len iq send pass
  refine ⟨start,np,?_,all_safe vx vy labels ne hh hn sys test order i good s seen run
      ref mu len eq mp mq diff start send walk⟩
  have mem (k : Nat) : k ∈ u.map visitIndex ↔ k ∈ (U).map visitIndex := by
    rw [eq]
    split
    · rfl
    · have neg (j : Int) : visitIndex (-j) = visitIndex j := by simp [visitIndex]
      simp [turn,List.map_reverse,Function.comp_def,neg]
  obtain ⟨x,qs,whole⟩ := run
  have h : z ≤ sideIndex (-p) ∧ sideIndex (-p) ≤ z+1 := by
    rw [← start,sideIndex,show visitIndex (-p) = visitIndex p by simp [visitIndex]]
    exact near _ _
  exact trace_chase vx vy labels ne hh hn sys test order i good s ref mu len seen mz whole.sink
    mem nq iq send walk z ⟨u,mu,len,Nat.le_refl _,mz⟩ whole.sink (.refl _) h.1 h.2

theorem resolve (m : Possible vx vy labels ne hh hn sys d rows z p q) :
    Answer sys d z p q ∨ Answer sys d z (-q) (-p) := by
  obtain ⟨test,ord,i,good,_,seen,_,run,_,s,τ,u,ref,mu,len,eq,mp,mq,diff,pass⟩ := m
  rcases orient_pass vx vy labels ne hh hn sys test ord i good s seen run ref mu len eq
    mp mq diff pass with ⟨term,send⟩|⟨term,send⟩
  · exact .inl (answer vx vy labels ne hh hn sys test ord i good s seen run ref mu len eq
      mp mq diff pass term send)
  · exact .inr (answer vx vy labels ne hh hn sys test ord i good s seen run ref mu len eq
      (by simpa using mq) (by simpa using mp) (by simpa using diff.symm) pass.reverse
      (by simpa [visitIndex] using term) (by simpa [visitIndex] using send))

theorem compatible : Compatible vx vy labels ne hh hn sys := by
  intro d rows z
  constructor
  · intro i j p q m n
    rcases resolve vx vy labels ne hh hn sys m with a|a <;>
      rcases resolve vx vy labels ne hh hn sys n with b|b <;>
      obtain ⟨l,r⟩ := Answer.unique vx vy labels sys a b
    · exact .inl ⟨l.symm,r.symm⟩
    · right; constructor <;> omega
    · exact .inr ⟨l.symm,r.symm⟩
    · left; constructor <;> omega
  · intro i j m
    rcases resolve vx vy labels ne hh hn sys m with a|a
    · exact a.safe
    · simpa using a.safe.symm

theorem input_policy : Schedule.RedPolicy vx vy labels ne hh hn :=
  policy vx vy labels ne hh hn (compatible vx vy labels ne hh hn)

end Input
end BurntLimit.Rate
