import Direct.Necklace
import Direct.Labels

/-!
Collapse a group of original letters to a single bar. A singleton dot
keeps its orientation-free status. A qualifying cut in a collapsed bar
is also a cut in the entire expression that bar represents.
-/
namespace Pancakes.Direct.Trio
open List Endgame Endgame.Mark
variable {n a b i j : Nat} {s t u v : Pattern} {x y : Mark} {p q : Row}
    {r : Rows} {g h : Group}

def solo : Pattern → Bool
  | [dot _] => true
  | _ => false

def names : Nat → Bits → Pattern
  | _, [] => []
  | i, b::bs => (if b then dot i else bar i false) :: names (i+1) bs

abbrev Registry := Nat → Pattern
def unpack (f : Registry) : Mark → Pattern
  | dot i => f i
  | bar i b => if b then invert (f i) else f i

def expand (f : Registry) (w : Pattern) := w.flatMap (unpack f)

def bank (g : Group) : Registry := fun j => g[j]?.getD []
def physical (r : Rows) (f : Registry) : Rows := fun j => render r (f j)

variable {f : Registry}

theorem soloEq (r : Rows) (u : Pattern) (ok : solo u) :
    render r u = [(render r u).headD 0] := by
  unfold solo at ok
  split at ok
  · rfl
  · contradiction

theorem collapse (sound : ∀ a ∈ g, Sound n r a)
    (link : ∀ j, f (i+j) = g[j]?.getD []) :
    let src := names i (g.map solo)
    render (physical r f) src = render r g.flatten ∧ arcs n (physical r f) src ∧
    ∀ x : Mark, plain x ∈ src.map plain →
      Endgame.read (physical r f) x = render r (unpack f x) := by
  induction g generalizing i with
  | nil => simp [names,render,arcs]
  | cons u g ih =>
    have here : f i = u := by simpa using link 0
    have later : ∀ j, f (i+1+j) = g[j]?.getD [] := by
      intro j
      rw [show i+1+j=i+(j+1) by omega,link]
      simp
    obtain ⟨eq,ok,readOK⟩ := ih (fun z hz => sound z (by simp [hz])) later
    let x := if solo u then dot i else bar i false
    have h : Endgame.read (physical r f) x = render r u := by
      dsimp only [x]
      split
      · rename_i h;simpa [Endgame.read,physical,here] using (soloEq r u h).symm
      · simp [Endgame.read,physical,here]
    simp only [map_cons,names,flatten_cons,render_append]
    refine ⟨?_,?_,?_⟩
    · change Endgame.read (physical r f) x ++ render _ _ = _
      rw [h,eq]
    · intro y m
      rcases mem_cons.mp m with rfl|m
      · rw [h]; exact sound u (by simp)
      · exact ok y m
    · intro y m
      rcases mem_cons.mp m with m|m
      · cases y with
        | dot j =>
          split at m
          · injection m with he
            subst j
            simpa [Endgame.read,physical,unpack,here] using (soloEq r u (by assumption)).symm
          · contradiction
        | bar j b => cases b <;> simp [Endgame.read,physical,unpack]
      · exact readOK y m

theorem expandReads (ok : ∀ x : Mark, plain x ∈ t.map plain →
    Endgame.read (physical r f) x = render r (unpack f x))
    (sub : ∀ x ∈ s, plain x ∈ t.map plain) :
    render (physical r f) s = render r (expand f s) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [show expand f (x::s) = unpack f x ++ expand f s from rfl,render_append]
    change Endgame.read (physical r f) x ++ render _ _ = _
    rw [ok x (sub x (by simp)),ih (by intro a ha; exact sub a (by simp [ha]))]

end Pancakes.Direct.Trio
