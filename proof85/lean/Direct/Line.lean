import Direct.Letters
namespace Pancakes.Direct.Endgame
open List Mark Tok

abbrev Ends := Nat → Nat × Nat
def bump {α : Type} (x : α) (t : Nat → α) : Nat → α
  | 0 => x
  | i+1 => t i

def seed : View → Pattern
  | [] => []
  | gap :: ts => seed ts
  | run a b :: ts =>
    (if a=b then dot 0 else bar 0 false) :: (seed ts).map (raise 1)

def ends : View → Ends
  | [] => fun _ => (0,0)
  | gap :: ts => ends ts
  | run a b :: ts => bump (a,b) (ends ts)

def start (g : Ends) : Mark → Nat
  | dot i => (g i).1
  | bar i d => if d then (g i).2 else (g i).1

def stop (g : Ends) (x : Mark) : Nat := start g (rev x)

def Valid (n : Nat) (f : Env) (g : Ends) (r : Rows) (u : Pattern) : Prop :=
  ∀ x ∈ u, Arc n (f (start g x)) (f (stop g x)) (read r x)

variable {i j k n a b w : Nat} {f : Env} {g : Ends} {r : Rows}
  {x y : Mark} {u v : Pattern} {p q : Row} {e : Edges} {ts : View}

@[simp] theorem raised (t : Row) (r : Rows) (x : Mark) :
    read (bump t r) (raise 1 x) = read r x := by cases x <;> rfl
@[simp] theorem raisedStart (t : Nat × Nat) (g : Ends) (x : Mark) :
    start (bump t g) (raise 1 x) = start g x := by cases x <;> rfl
@[simp] theorem raisedStop (t : Nat × Nat) (g : Ends) (x : Mark) :
    stop (bump t g) (raise 1 x) = stop g x := by cases x <;> rfl
@[simp] theorem render_bump (r : Rows) (t : Row) (u : Pattern) :
    render (bump t r) (u.map (raise 1)) = render r u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    simp only [render] at *
    simp [ih]

def pieces {ts : View} {p : Row} {w : Nat} (h : Pack n f ts p w)
    (nd : p.Nodup) (hw : w = 0) :
    {r : Rows // render r (seed ts) = p ∧ Valid n f (ends ts) r (seed ts)} := by
  cases h with
  | nil => exact ⟨fun _ => [],rfl,by simp [Valid,seed]⟩
  | @cons t ts u v i j z tail =>
    have facts := nodup_append.mp nd
    rw [Nat.add_eq_zero_iff] at hw
    obtain ⟨r,eq,ok⟩ := pieces tail facts.2.1 hw.2
    cases z with
    | hole h =>
      exact ⟨r,by simpa [seed,h.forget.empty hw.1] using eq,ok⟩
    | @named a b _ arc =>
      have here : read (bump u r) (if a=b then dot 0 else bar 0 false) = u := by
        by_cases same : a=b
        · subst b; simp [read,bump,arc.same facts.1]
        · simp [read,same,bump]
      refine ⟨bump u r,?_,?_⟩
      · rw [seed]
        change read _ _ ++ render _ _ = _
        rw [here,render_bump,eq]
      · intro x hx
        rw [seed,mem_cons] at hx
        rcases hx with rfl|hx
        · rw [here]
          split
          · rename_i h; subst b;exact arc
          · exact arc
        · obtain ⟨y,mem,rfl⟩ := mem_map.mp hx
          rw [ends,raisedStart,raisedStop,raised]
          exact ok y mem

theorem Valid.twist (h : Valid n f g r u) (k : Nat) :
    Valid n f g r (Endgame.twist u k) := by
  intro x hx
  rcases mem_append.mp hx with hx|hx
  · obtain ⟨y,mem,rfl⟩ := mem_map.mp hx
    have := arcRev (h y (mem_of_mem_take (mem_reverse.mp mem)))
    simpa [stop] using this
  · exact h x (mem_of_mem_drop hx)

theorem Valid.arrange (h : Valid n f g r u) (ks : Row) :
    Valid n f g r (Endgame.arrange u ks) := by
  induction ks generalizing u with
  | nil => exact h
  | cons k ks ih => exact ih (h.twist k)

/-- A proposed order of all of the pieces must be a single chain. -/
def along (g : Ends) (e : Edges) (x : Mark) : Pattern → Bool
  | [] => true
  | y::ys => linked e (stop g x) (start g y) && along g e y ys

theorem alongSound (he : Holds n f e) (h : Valid n f g r (x :: u))
    (ok : along g e x u) : ∃ b, Arc n (f (start g x)) b (render r (x::u)) := by
  induction u generalizing x with
  | nil => exact ⟨_,by simpa [render] using h x (by simp)⟩
  | cons y ys ih =>
    rw [along,Bool.and_eq_true] at ok
    obtain ⟨b,rest⟩ := ih (x:=y) (fun i m => h i (by simp [m])) ok.2
    exact ⟨b,(h x (by simp)).join (he.link ok.1) rest⟩

def sequenceOK (g : Ends) (e : Edges) : Pattern → Bool
  | [] => false
  | x :: u => along g e x u

theorem sequenceSound (he : Holds n f e) (h : Valid n f g r u)
    (ok : sequenceOK g e u) : ∃ a b, Arc n a b (render r u) := by
  cases u with
  | nil => contradiction
  | cons x u => exact ⟨_,alongSound he h ok⟩

/-- Count abstract pieces affected by each flip. This only proposes a
permutation. The independent adjacency test rechecks the full result. -/
def cuts : Row → Row → Row
  | _, [] => []
  | ns, k :: ks =>
    let l := ns.take (k/2)
    let r := ns.drop (k/2)
    if k%2=0 then l.sum :: cuts (l.reverse ++ r) ks
    else match r with
         | a::b::t => cuts (l++(a+b)::t) ks
         | _ => []

def order (ts : View) (cmd : Row) :=
  cuts (ts.map fun t => match t with | gap => 0 | run .. => 1) cmd

end Pancakes.Direct.Endgame
