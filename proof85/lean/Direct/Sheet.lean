import Direct.Rotations

/-!
A sheet tracks a signed expression for each run. Hidden regions keep separate
expressions for all their runs. The proof below relates the sheet interpreter
to an actual sequence of prefix reversals.
-/
namespace Pancakes.Direct.Trio
open List Endgame Endgame.Mark Tok

abbrev Group := List Pattern
abbrev Sheet := List Group
def line (a : Sheet) : Pattern := a.flatten.flatten
def mirror (g : Group) : Group := g.reverse.map invert
def back (s : Sheet) : Sheet := s.reverse.map mirror

def Sound (n : Nat) (r : Rows) (u : Pattern) := ∃ x y, Arc n x y (render r u)

inductive Stamp (n : Nat) (f : Env) (r : Rows) : Tok → Group → Prop
| hole {g : Group} : (∀ u ∈ g, Sound n r u) → Stamp n f r gap g
| name {x y : Nat} {u : Pattern} : Arc n (f x) (f y) (render r u) → Stamp n f r (run x y) [u]

inductive Paint (n : Nat) (f : Env) (r : Rows) : View → Sheet → Prop
| nil : Paint n f r [] []
| cons {t g ts s} : Stamp n f r t g → Paint n f r ts s → Paint n f r (t::ts) (g::s)

variable {n x y a b c d k i j w : Nat} {p q : Row} {f : Env} {r : Rows} {t : Tok}
    {ts us vs : View} {e : Edges} {u v : Pattern} {g h : Group} {s z : Sheet}

theorem Stamp.rev (m : Stamp n f r t g) : Stamp n f r t.rev (mirror g) := by
  cases m with
  | hole hy =>
    refine .hole ?_
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
    obtain ⟨i,j,h⟩ := hy v (mem_reverse.mp hv)
    exact ⟨_,_,by rw [render_invert]; exact arcRev h⟩
  | name h => exact .name (by rw [render_invert]; exact arcRev h)

theorem Paint.sound (m : Paint n f r ts s) : ∀ u ∈ s.flatten, Sound n r u := by
  induction m with
  | nil => simp
  | cons h _ ih =>
    intro u hu
    rcases mem_append.mp hu with hm|hm
    · cases h with
      | hole a => exact a u hm
      | name a =>
        rw [mem_singleton] at hm
        subst u
        exact ⟨_,_,a⟩
    · exact ih u hm

theorem Paint.cat (m : Paint n f r ts s) (h : Paint n f r us z) :
    Paint n f r (ts++us) (s++z) := by
  induction m with
  | nil => exact h
  | cons a _ ih => exact .cons a ih

theorem Paint.rev (m : Paint n f r ts s) : Paint n f r (turnV ts) (back s) := by
  induction m with
  | nil => exact .nil
  | cons a _ ih =>
    simpa [turnV,back] using ih.cat (.cons a.rev .nil)

theorem Paint.cut (m : Paint n f r ts s) (i : Nat) :
    Paint n f r (ts.take i) (s.take i) ∧ Paint n f r (ts.drop i) (s.drop i) := by
  induction m generalizing i with
  | nil => simp;exact .nil
  | cons a h ih =>
    cases i with
    | zero => exact ⟨.nil,.cons a h⟩
    | succ i => exact ⟨.cons a (ih i).1,(ih i).2⟩

theorem Paint.head (m : Paint n f r (run a b :: ts) s) :
    ∃ (u : Pattern) (z : Sheet), s = [u]::z ∧ Arc n (f a) (f b) (render r u) ∧ Paint n f r ts z := by
  cases m with
  | cons h m =>
    cases h with
    | name a => exact ⟨_,_,rfl,a,m⟩

@[simp] theorem line_cat (s z : Sheet) : line (s++z) = line s ++ line z := by simp [line]

@[simp] theorem readMirror (r : Rows) (g : Group) :
    render r (mirror g).flatten = (render r g.flatten).reverse := by
  induction g with
  | nil => rfl
  | cons x xs ih =>
    simp only [mirror,reverse_cons,map_append,map_singleton,flatten_append,flatten_cons,flatten_nil,
      append_nil,render_append,reverse_append,render_invert] at *
    rw [ih]

@[simp] theorem readBack (r : Rows) (s : Sheet) :
    render r (line (back s)) = (render r (line s)).reverse := by
  induction s with
  | nil => rfl
  | cons g s ih =>
    simp only [back,reverse_cons,map_append,map_singleton,line_cat,render_append] at *
    rw [ih]
    simp [line]

def gluePieces : Sheet → Sheet
  | [a]::[b]::rest => [a++b]::rest
  | _ => []

def motion (s : Sheet) : Row → Sheet
  | [] => s
  | c::cmd =>
    let i := c/2
    if c%2=0 then motion (back (s.take i) ++ s.drop i) cmd
    else motion (s.take i ++ gluePieces (s.drop i)) cmd

theorem readCut (r : Rows) (s : Sheet) (i : Nat) :
    render r (line (s.take i)) ++ render r (line (s.drop i)) = render r (line s) := by
  rw [← render_append,← line_cat,take_append_drop]

def motionSound (he : Holds n f e) (cmd : Row) {ts us : View} {k : Nat} {s : Sheet}
    (m : Paint n f r ts s) (ok : execute e ts cmd = some (us,k)) :
    Script (render r (line s)) (render r (line (motion s cmd))) k ×
      PLift (Paint n f r us (motion s cmd)) := by
  cases cmd with
  | nil =>
    simp only [execute,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨.nil _,⟨m⟩⟩
  | cons c cmd =>
    obtain ⟨lft,rgt⟩ := m.cut (c/2)
    rw [execute] at ok
    rw [motion]
    if par : c % 2 = 0 then
      simp only [par,if_true] at ok ⊢
      cases hu : execute e (turnV (ts.take (c/2)) ++ ts.drop (c/2)) cmd with
      | none => simp [hu] at ok
      | some val =>
        obtain ⟨t,j⟩ := val
        simp only [hu,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨step,proof⟩ := motionSound he cmd (lft.rev.cat rgt) hu
        have g := turn (render r (line (s.take (c/2)))) (render r (line (s.drop (c/2))))
        rw [readCut,← readBack,← render_append,← line_cat] at g
        exact ⟨g.seq step,proof⟩
    else
      simp only [par,if_false] at ok ⊢
      cases hu : ts.drop (c/2) with
      | nil => simp [hu] at ok
      | cons t ts' =>
        cases t with
        | gap => simp [hu] at ok
        | run a b =>
          cases ts' with
          | nil => simp [hu] at ok
          | cons t more =>
            cases t with
            | gap => simp [hu] at ok
            | run d g =>
              have lnk : linked e b d := by
                cases e1 : linked e b d with
                | false => simp [hu,e1] at ok
                | true => rfl
              simp only [hu,lnk,if_true] at ok
              rw [hu] at rgt
              have joined : Paint n f r (run a g :: more) (gluePieces (s.drop (c/2))) ∧
                  line (gluePieces (s.drop (c/2))) = line (s.drop (c/2)) := by
                obtain ⟨v,r1,h1,h2,h3⟩ := rgt.head
                obtain ⟨u,r2,h4,h5,h6⟩ := h3.head
                rw [h1,h4,gluePieces]
                exact ⟨.cons (.name (by rw [render_append];exact h2.join (he.link lnk) h5)) h6,
                  by simp [line]⟩
              obtain ⟨step,proof⟩ := motionSound he cmd (lft.cat joined.1) ok
              have same : line (s.take (c/2) ++ gluePieces (s.drop (c/2))) = line s := by
                rw [line_cat,joined.2,← line_cat,take_append_drop]
              rw [same] at step
              exact ⟨step,proof⟩

end Pancakes.Direct.Trio
