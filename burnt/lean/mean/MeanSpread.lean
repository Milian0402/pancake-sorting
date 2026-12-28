import mean.MeanNamed
import mean.MeanMarginal

/-!
# Uniform rank order conditional on the pivot names

The expectation identity includes a board recording all candidate
windows. Only the named setup choices affect that board. In particular
the ranks are allowed to correlate with the physical signs.
-/
namespace BurntMean.Named
open Names Families

def Spread (t : Nat) (zs : List State) (bs : List Board) : Prop :=
  ∀ f : Board → Order → Nat, mass zs (fun z => f z.board z.order) =
    mass bs (fun b => mass (orders (t-1)) (f b))

theorem mass_eq {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : mass xs f = mass xs g := by
  unfold mass
  rw [List.map_congr_left h]

theorem mass_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    mass xs (fun x => mass ys (f x)) = mass ys (fun y => mass xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [mass_const]
  | cons x xs ih =>
    simp only [mass_cons]
    rw [mass_add, ih]

variable {s t : Nat} {zs : List State} {bs : List Board}

theorem Spread.len (h : Spread t zs bs) :
    zs.length = bs.length * (orders (t-1)).length := by
  simpa only [mass_const,Nat.mul_one] using h (fun _ _ => 1)

theorem spread_start : Spread 1 [start] [Families.empty] := by
  intro f
  rfl

theorem Spread.birth (h : Spread t zs bs) (ht : 0 < t) :
    Spread (t+1) (zs.flatMap (births t)) (bs.map (Families.insert t)) := by
  intro f
  rw [mass_flat,mass_map]
  simp only [births, mass_map, Named.birth]
  rw [h (fun b u => mass (List.range t) (fun i => f (Families.insert t b) (push t i u)))]
  apply mass_eq
  intro b _
  cases t with
  | zero => omega
  | succ t =>
    have a := mass_perm (uniform_add t) (f (Families.insert (t+1) b))
    rw [mass_flat] at a
    simpa only [adds, mass_map,Nat.succ_sub_one] using a

theorem Spread.iterate (h : Spread s zs bs) (hs : 0 < s) (l : Nat) :
    Spread (s+l) (Named.iterate s zs l) (bs.map (grow s l)) := by
  induction l with
  | zero =>
    have e : grow s 0 = id := by funext; rfl
    simpa only [e,List.map_id,Named.iterate,Nat.add_zero]
  | succ l ih =>
    have g : grow s (l+1) = Families.insert (s+l) ∘ grow s l := by funext; rfl
    rw [Named.iterate,g,← List.map_map]
    exact ih.birth (by omega)

theorem Spread.pivot (h : Spread t zs bs) (a s l : Nat) :
    Spread t (zs.flatMap (setups a s l))
      (bs.flatMap fun b => (pivots s).map fun x => setup x b) := by
  intro f
  rw [mass_flat,mass_flat]
  simp only [setups,mass_map,prepare]
  rw [h (fun b u => mass (pivots s) (fun x => f (setup x b) (Names.pivot x u)))]
  apply mass_eq
  intro b _
  rw [mass_swap]
  apply mass_eq
  intro x _
  simpa only [mass_map] using mass_perm (uniform_pivot (t-1) x) (f (setup x b))

theorem spread_output (hs : 0 < s) (a l j : Nat) :
    Spread (s+j*l) (output a s l j) (histories s l j) := by
  induction j with
  | zero =>
    have eq := spread_start.iterate (by decide) (s-1)
    rw [show 1+(s-1) = s by omega] at eq
    rw [Nat.zero_mul,Nat.add_zero]
    exact eq
  | succ j ih =>
    have res := (ih.iterate (by omega) l).pivot a (s+j*l) l
    rw [List.flatMap_map] at res
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact res

end BurntMean.Named
