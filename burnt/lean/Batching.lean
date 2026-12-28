import Centers
import Columns
import Bonds

/-!
Physical execution of a projected row with arbitrarily many linked marks
and arbitrary intervening words. A gap can contain unvisited bands or
pieces from earlier visits. It is never split by an active visit.

We use the gap argument of Qin, Sun and Wang, arXiv:2612.29200,
Section 6.1. The proof here constructs the initial order backwards.
Each step inverts the signed permutation of gaps for an arbitrary
subdivision chosen by the caller. The bands may have several cuts,
and different rounds may even have different numbers of bands.

Rows.execute gives the physical path from a suitable initial order.
prepared_batch additionally handles an existing stack whose projected
order is a signed permutation of the chosen packets. Obtaining the
right packets with small total preparation cost remains a separate
combinatorial problem. This file does not establish Proposition 9.
-/

namespace BurntLimit.Batching

open Centers.Projection

/-- Each gap names an arbitrary signed word. Distinct gaps, items and
marks may use the same integer because they have distinct constructors. -/
inductive Token
  | item : Int → Token
  | gap : Int → Token
  | mark : Int → Token

open Token

abbrev Tape := List Token

def invert : Token → Token
  | item i => item (-i)
  | gap i => gap (-i)
  | mark i => mark (-i)

def over (t : Tape) := t.reverse.map invert

@[simp] theorem over_append (p s : Tape) : over (p ++ s) = over s ++ over p := by
  simp [over]

@[simp] theorem over_cons (i : Token) (t : Tape) : over (i :: t) = over t ++ [invert i] := by
  simp [over]

@[simp] theorem over_over (t : Tape) : over (over t) = t := by
  have inv : invert ∘ invert = id := by
    funext i
    cases i <;> simp [invert]
  simp [over,List.map_reverse,inv]

def marks (t : Tape) : Word :=
  t.flatMap (fun i => match i with | mark x => [x] | _ => [])

def gaps (t : Tape) : Word :=
  t.flatMap (fun i => match i with | gap x => [x] | _ => [])

@[simp] theorem marks_append (p s : Tape) : marks (p ++ s) = marks p ++ marks s :=
  List.flatMap_append

@[simp] theorem gaps_append (p s : Tape) : gaps (p ++ s) = gaps p ++ gaps s :=
  List.flatMap_append

@[simp] theorem marks_over (t : Tape) : marks (over t) = turn (marks t) := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [over_cons,marks_append,ih]
    cases i <;> simp [marks,invert,turn]

@[simp] theorem gaps_over (t : Tape) : gaps (over t) = turn (gaps t) := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [over_cons,gaps_append,ih]
    cases i <;> simp [gaps,invert,turn]

private theorem split_mark {t : Tape} {u v : Word} {x : Int}
    (h : marks t = u ++ x :: v) :
    ∃ p s, t = p ++ mark x :: s ∧ marks p = u ∧ marks s = v := by
  induction t generalizing u with
  | nil => simp [marks] at h
  | cons i t ih =>
    cases i with
    | item i =>
      obtain ⟨p,s,rfl,hp,hs⟩ := ih h
      exact ⟨item i :: p,s,rfl,hp,hs⟩
    | gap i =>
      obtain ⟨p,s,rfl,hp,hs⟩ := ih h
      exact ⟨gap i :: p,s,rfl,hp,hs⟩
    | mark i =>
      change i :: marks t = _ at h
      cases u with
      | nil =>
        obtain ⟨rfl,vv⟩ := List.cons.inj h
        exact ⟨[],t,rfl,rfl,vv⟩
      | cons j u =>
        obtain ⟨rfl,hh⟩ := List.cons.inj h
        obtain ⟨p,s,rfl,hp,hs⟩ := ih hh
        exact ⟨mark i :: p,s,rfl,congrArg (List.cons _) hp,hs⟩

/-- The left item at cut x is out x. The right item is -out (-x)
since turning a cut exchanges the roles and negates both labels. -/
def Safe (out : Int → Int) (t : Tape) : Prop :=
  ∀ p x s, t = p ++ mark x :: s → s.head? = some (item (-out (-x)))

def Flanked (out : Int → Int) (t : Tape) : Prop :=
  Safe out t ∧ Safe out (over t)

variable {out : Int → Int} {p s : Tape} {x : Int}

private theorem Safe.left (h : Safe out (p ++ mark x :: s)) : Safe out p := by
  intro a i b eq
  subst p
  have f := h a i (b ++ mark x :: s) (by simp)
  cases b with
  | nil => simp at f
  | cons => exact f

private theorem Safe.right (h : Safe out (p ++ mark x :: s)) : Safe out s := by
  intro a i b eq
  exact h (p ++ mark x :: a) i b (by simp [eq])

private theorem Safe.append (hp : Safe out p) (hs : Safe out s) : Safe out (p ++ s) := by
  intro a i b eq
  rcases List.append_eq_append_iff.mp eq with ⟨z,rfl,rfl⟩ | ⟨z,rfl,hh⟩
  · exact hs z i b rfl
  · cases z with
    | nil => exact hs [] i b hh.symm
    | cons j z =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hh
      have hh := hp a i z rfl
      simp [List.head?_append,hh]

private theorem over_split (p : Tape) (x : Int) (s : Tape) :
    over (p ++ mark x :: s) = over s ++ mark (-x) :: over p := by
  simp [invert]

private theorem Flanked.visit (h : Flanked out (p ++ mark x :: s)) :
    (over p).head? = some (item (-out x)) ∧ s.head? = some (item (-out (-x))) ∧
    Flanked out (over p ++ s) := by
  obtain ⟨h,h'⟩ := h
  rw [over_split] at h'
  refine ⟨by simpa using h' _ _ _ rfl,h _ _ _ rfl,h'.right.append h.right,?_⟩
  rw [over_append,over_over]
  exact h'.left.append h.left

/-- Symbolic execution does not mention any contents of gaps. -/
inductive Run (out : Int → Int) : Word → Tape → Tape → Prop
  | done {t} (clean : marks t = []) : Run out [] t t
  | next {x w p s q}
      (front : (over p).head? = some (item (-out x)))
      (back : s.head? = some (item (-out (-x))))
      (rest : Run out w (over p ++ s) q) :
      Run out (x :: w) (p ++ mark x :: s) q

variable {w : Word} {t q : Tape}

theorem run (safe : Flanked out t) (play : Plays w (marks t)) :
    ∃ q, Run out w t q := by
  generalize he : marks t = m at play
  induction play generalizing t with
  | done => exact ⟨_,.done he⟩
  | next u v _ ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := split_mark he
    obtain ⟨l,r,ok⟩ := safe.visit
    obtain ⟨q,hr⟩ := ih ok (by simp [ha,hb])
    exact ⟨q,.next l r hr⟩

/-- The order and signs of the gap labels at the end of the run are
fixed before any of the gap words are chosen. -/
theorem Run.perm (r : Run out w t q) :
    ((gaps t).map Int.natAbs).Perm ((gaps q).map Int.natAbs) := by
  induction r with
  | done => exact .refl _
  | @next x w p s q _ _ _ ih =>
    have tg : (turn (gaps p)).map Int.natAbs = ((gaps p).map Int.natAbs).reverse := by
      simp [turn,List.map_reverse,Function.comp_def]
    have skip : gaps (mark x :: s) = gaps s := rfl
    rw [gaps_append,gaps_over,List.map_append,tg] at ih
    rw [gaps_append,skip,List.map_append]
    exact ((List.reverse_perm _).symm.append_right _).trans ih

def read (fill : Int → Word) (t : Tape) : Word :=
  t.flatMap (fun i => match i with | item k => [k] | gap k => fill k | mark _ => [])

variable {fill : Int → Word}

@[simp] theorem read_append (fill : Int → Word) (a b : Tape) :
    read fill (a ++ b) = read fill a ++ read fill b := List.flatMap_append

@[simp] theorem read_mark (fill : Int → Word) (x : Int) (a : Tape) :
    read fill (mark x :: a) = read fill a := rfl

theorem read_over (turns : ∀ i, fill (-i) = flip (fill i)) (a : Tape) :
    read fill (over a) = flip (read fill a) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [over_cons,read_append,ih]
    cases i <;> simp [read,invert,flip,turns]

private theorem read_head (fill : Int → Word) {t : Tape} {i : Int}
    (h : t.head? = some (item i)) :
    (read fill t).head? = some i := by
  obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp h
  rfl

theorem Run.path (r : Run out w t q) (turns : ∀ i, fill (-i) = flip (fill i)) :
    Path (read fill t) (read fill q) w.length := by
  induction r with
  | done => exact .done _
  | @next x w p s q front _ _ ih =>
    rw [read_append,read_over turns] at ih
    rw [read_append,read_mark,List.length_cons]
    have h := read_head fill front
    rw [read_over turns] at h
    exact .step _ _ (by intro eq; simp [eq,flip] at h) ih

/-- Both directed presentations of an adjacency. -/
def bond (a b : Int) := [(a,b),(-b,-a)]

private theorem directed_append (a b : Word) (x y : Int) :
    directed (a ++ x :: y :: b) = directed (a ++ [x]) ++ (x,y) :: directed (y :: b) := by
  induction a with
  | nil => rfl
  | cons z a ih =>
    cases a with
    | nil => rfl
    | cons j a =>
      simp only [List.cons_append,directed] at ih ⊢
      rw [ih]

private theorem attach {a b : Word} {x y : Int}
    (ha : (flip a).head? = some x) (hb : b.head? = some y) :
    (bonds (a ++ b)).Perm (bonds a ++ bonds b ++ bond (-x) y) := by
  obtain ⟨u,hu⟩ := List.head?_eq_some_iff.mp ha
  obtain ⟨v,rfl⟩ := List.head?_eq_some_iff.mp hb
  have ha : a = flip u ++ [-x] := by
    rw [← flip_flip a,hu]
    simp [flip]
  apply List.perm_iff_count.mpr
  intro z
  have hh : flip (y :: v) = flip v ++ [-y] := by simp [flip]
  unfold bonds
  rw [flip_append,hu,ha,hh]
  simp only [bond,List.append_assoc,List.cons_append,
    List.nil_append,directed_append,Int.neg_neg,List.count_append,List.count_cons,List.count_nil]
  omega

/-- The cuts opened by a visit sequence. -/
def openings (out : Int → Int) (w : Word) :=
  w.flatMap (fun x => bond (out x) (-out (-x)))

/-- The first bond uses the old top, all remaining ones are exactly the
specified contacts. In a combined row the first visits of later rows
therefore install the joins between rows. -/
def joins (out : Int → Int) : Int → Word → List (Int × Int)
  | _, [] => []
  | a, x :: w => bond (-a) (-out (-x)) ++ joins out (-out x) w

def exposed (out : Int → Int) : Int → Word → Int
  | a, [] => a
  | _, x :: w => exposed out (-out x) w

/-- Exact accounting on signed bonds including multiplicities. Repeated
labels and empty gap words are allowed. -/
theorem Run.balance (r : Run out w t q) (turns : ∀ i, fill (-i) = flip (fill i))
    {a : Int} (head : (read fill t).head? = some a) :
    (read fill q).head? = some (exposed out a w) ∧
    (bonds (read fill q) ++ openings out w).Perm
      (bonds (read fill t) ++ joins out a w) := by
  induction r generalizing a with
  | done => exact ⟨head,.refl _⟩
  | @next x w p s q front back _ ih =>
    have hp := read_head fill front
    have hs := read_head fill back
    have hl := hp
    rw [read_over turns] at hl
    have ne : read fill p ≠ [] := by
      intro eq
      simp [eq,flip] at hl
    rw [read_append,read_mark] at head ⊢
    have ha : (read fill p).head? = some a := by
      cases he : read fill p with
      | nil => contradiction
      | cons => rw [he] at head; exact head
    have init := attach hl hs
    have update := attach (a := flip (read fill p)) (by rw [flip_flip]; exact ha) hs
    obtain ⟨endHead,inv⟩ := ih (a := -out x) (by simp [List.head?_append,hp])
    refine ⟨endHead,List.perm_iff_count.mpr ?_⟩
    intro z
    have init' := List.perm_iff_count.mp init z
    have update' := List.perm_iff_count.mp update z
    have inv' := List.perm_iff_count.mp inv z
    have key : (bonds (flip (read fill p))).count z =
        (bonds (read fill p)).count z := by
      simp [bonds,flip_flip,List.count_append,Nat.add_comm]
    have split : openings out (x :: w) =
        bond (out x) (-out (-x)) ++ openings out w := rfl
    simp only [joins,split,read_append,read_over turns,Int.neg_neg,List.count_append,key]
      at init' update' inv' ⊢
    omega

/-- A row has one front exposure which does not count towards its
prescribed contacts. -/
def internal (out : Int → Int) : Word → List (Int × Int)
  | [] => []
  | x :: w => joins out (-out x) w

theorem Run.ledger (r : Run out w t q) (nonempty : w ≠ [])
    (turns : ∀ i, fill (-i) = flip (fill i)) :
    ∃ extra : List (Int × Int), extra.length = 2 ∧
       (bonds (read fill q) ++ openings out w).Perm
       (bonds (read fill t) ++ internal out w ++ extra) := by
  cases r with
  | done => contradiction
  | @next x w p s q front back rest =>
    have ne : read fill (p ++ mark x :: s) ≠ [] := by
      have hh := read_head fill back
      rw [read_append,read_mark]
      intro h
      rw [(List.append_eq_nil_iff.mp h).2] at hh
      contradiction
    obtain ⟨a,u,e⟩ := List.exists_cons_of_ne_nil ne
    have same := (Run.next front back rest).balance turns (a := a) (by rw [e]; rfl)
    refine ⟨bond (-a) (-out (-x)),rfl,same.2.trans ?_⟩
    rw [internal,joins,List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

/-- A single projected row suffices for all gap contents. -/
theorem row_execution (safe : Flanked out t) (play : Plays w (marks t)) (ne : w ≠ []) :
    ∃ q, ((gaps t).map Int.natAbs).Perm ((gaps q).map Int.natAbs) ∧
      ∀ fill : Int → Word, (∀ i, fill (-i) = flip (fill i)) →
      Path (read fill t) (read fill q) w.length ∧
      ∃ extra : List (Int × Int), extra.length = 2 ∧
         (bonds (read fill q) ++ openings out w).Perm
         (bonds (read fill t) ++ internal out w ++ extra) := by
  obtain ⟨q,r⟩ := run safe play
  exact ⟨q,r.perm,fun _ turns => ⟨r.path turns,r.ledger ne turns⟩⟩

/-- Projection on still active bands. Everything between the displayed
bands, including material at either extreme, may be arbitrary. -/
inductive Visible : List Word → Word → Prop
  | nil (s : Word) : Visible [] s
  | cons (p b : Word) {bs s} (rest : Visible bs s) :
      Visible (b :: bs) (p ++ b ++ s)

variable {u v : List Word} {a b : Word}

theorem Visible.before (p : Word) (h : Visible u a) : Visible u (p ++ a) := by
  cases h with
  | nil => exact .nil _
  | cons z i rest => simpa only [List.append_assoc] using Visible.cons (p ++ z) i rest

theorem Visible.append (ha : Visible u a) (hb : Visible v b) :
    Visible (u ++ v) (a ++ b) := by
  induction ha with
  | nil => exact hb.before _
  | cons z i _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons z i ih

theorem Visible.split (h : Visible (u ++ a :: v) b) :
    ∃ p s, b = p ++ a ++ s ∧ Visible u p ∧ Visible v s := by
  induction u generalizing b with
  | nil =>
    cases h with
    | cons p _ rest => exact ⟨_,_,rfl,.nil p,rest⟩
  | cons x u ih =>
    cases h with
    | cons z _ rest =>
      obtain ⟨p,s,rfl,hp,hs⟩ := ih rest
      exact ⟨z ++ x ++ p,s,by simp [List.append_assoc],.cons z x hp,hs⟩

theorem Visible.one (a : Word) : Visible [a] a := by
  simpa using Visible.cons [] a (.nil [])

theorem Visible.reflect (h : Visible u a) : Visible (u.reverse.map flip) (flip a) := by
  induction h with
  | nil => exact .nil _
  | cons z i _ ih =>
    simp only [List.reverse_cons,List.map_append,List.map_singleton,flip_append]
    exact ih.append ((Visible.one _).append (.nil _))

theorem Visible.flatten (u : List Word) : Visible u u.flatten := by
  induction u with
  | nil => exact .nil _
  | cons i u ih => exact .cons [] i ih

/-- Literal items and marks of an active band, with no gaps inside. -/
structure Band where
  tokens : Tape
  closed : gaps tokens = []

def Band.word (b : Band) := read (fun _ => []) b.tokens

theorem Band.rigid (b : Band) (fill : Int → Word) : read fill b.tokens = b.word := by
  obtain ⟨t,h⟩ := b
  change read fill t = read (fun _ => []) t
  induction t with
  | nil => rfl
  | cons i t ih =>
    cases i with
    | mark i => exact ih h
    | item i => exact congrArg (List.cons i) (ih h)
    | gap i => simp [gaps] at h

/-- Use gap indices r+1 through 1 from left to right. -/
def display : List Band → Tape
  | [] => [gap 1]
  | b :: bs => gap (Int.ofNat (bs.length + 2)) :: (b.tokens ++ display bs)

/-- Unvisited bands in each gap are listed in the original orientation. -/
def layout (f : Nat → List Word) : List Band → List Word
  | [] => f 0
  | b :: bs => f (bs.length + 1) ++ b.word :: layout f bs

def units (f : Nat → List Word) : Int → List Word
  | .ofNat 0 => []
  | .ofNat (n + 1) => f n
  | .negSucc n => (f n).reverse.map flip

def wordAt (g : Nat → Word) : Int → Word
  | .ofNat 0 => []
  | .ofNat (n + 1) => g n
  | .negSucc n => flip (g n)

theorem wordAt_turn (g : Nat → Word) (i : Int) :
    wordAt g (-i) = flip (wordAt g i) := by
  cases i with
  | ofNat i => cases i <;> rfl
  | negSucc i => exact (flip_flip (g i)).symm

private theorem read_gap (fill : Int → Word) (i : Int) (t : Tape) :
    read fill (gap i :: t) = fill i ++ read fill t := rfl

private theorem read_display (g : Nat → Word) (b : Band) (bs : List Band) :
    read (wordAt g) (display (b :: bs)) =
    g (bs.length + 1) ++ b.word ++ read (wordAt g) (display bs) := by
  rw [display,read_gap,read_append,Band.rigid,List.append_assoc]
  rfl

private theorem same_display {g g' : Nat → Word} (bs : List Band)
    (h : ∀ i ≤ bs.length, g i = g' i) :
    read (wordAt g) (display bs) = read (wordAt g') (display bs) := by
  induction bs with
  | nil =>
    change g 0 ++ [] = g' 0 ++ []
    rw [h 0 (by simp)]
  | cons b bs ih =>
    rw [read_display,read_display,ih (fun i l => h i (by simp; omega)),
      h (bs.length + 1) (by simp)]

theorem fill_display (f : Nat → List Word) (bs : List Band)
    (h : Visible (layout f bs) a) :
    ∃ g : Nat → Word, read (wordAt g) (display bs) = a ∧ ∀ i, Visible (f i) (g i) := by
  induction bs generalizing a with
  | nil =>
    refine ⟨fun i => if i = 0 then a else (f i).flatten,?_,?_⟩
    · exact List.append_nil _
    · intro i
      dsimp only
      split
      · subst i; exact h
      · exact .flatten _
  | cons b bs ih =>
    rw [layout] at h
    obtain ⟨p,s,rfl,hp,hs⟩ := h.split
    obtain ⟨g,eq,vis⟩ := ih hs
    let g' := fun i => if i = bs.length + 1 then p else g i
    refine ⟨g',?_,?_⟩
    · rw [read_display,same_display (g' := g) bs (by intro i hi; simp [g']; omega),eq]
      simp [g']
    · intro i
      unfold g'
      split
      · subst i; exact hp
      · exact vis _

theorem see_gaps (f : Nat → List Word) (g : Nat → Word)
    (vis : ∀ i, Visible (f i) (g i)) (t : Tape) :
    Visible ((gaps t).flatMap (units f)) (read (wordAt g) t) := by
  induction t with
  | nil => exact .nil _
  | cons i t ih =>
    cases i with
    | mark _ => exact ih
    | item i => exact ih.before [i]
    | gap i =>
      have h : Visible (units f i) (wordAt g i) := by
        cases i with
        | ofNat i => cases i with
          | zero => exact .nil _
          | succ i => exact vis _
        | negSucc i => exact (vis i).reflect
      exact h.append ih

/-- Only the surviving signed order is needed by the next round.
This is checked on symbols. The certificate contains no physical paths
and places no constraints on fragments from earlier rounds. -/
inductive Batch (out : Int → Int) : List Word → List Word → Prop
  | done {u : List Word} : Batch out u []
  | next {bs : List Band} {f : Nat → List Word} {w : Word} {q : Tape} {rows : List Word}
      (ne : w ≠ []) (r : Run out w (display bs) q)
      (rest : Batch out ((gaps q).flatMap (units f)) rows) :
      Batch out (layout f bs) (w :: rows)

variable {rows : List Word}

theorem Batch.prepend {bs : List Band} {f : Nat → List Word}
    (ne : w ≠ []) (safe : Flanked out (display bs)) (play : Plays w (marks (display bs)))
    (rest : ∀ q, Run out w (display bs) q → Batch out ((gaps q).flatMap (units f)) rows) :
    Batch out (layout f bs) (w :: rows) := by
  obtain ⟨q,r⟩ := run safe play
  exact .next ne r (rest q r)

/-- Execute all rounds. There is exactly one flip per mark. The two
directed bonds per row not explicitly requested are retained as `extra`.
The equality is a multiset identity, including bonds in all unmarked
material. -/
theorem Batch.execute (plan : Batch out u rows) (vis : Visible u a) :
    ∃ b, Path a b rows.flatten.length ∧
      ∃ extra : List (Int × Int), extra.length = 2 * rows.length ∧
        (bonds b ++ rows.flatMap (openings out)).Perm
          (bonds a ++ rows.flatMap (internal out) ++ extra) := by
  induction plan generalizing a with
  | done =>
    exact ⟨_,.done _,[],by simp,by simp⟩
  | @next bs f w q rows ne r _ ih =>
    obtain ⟨g,eq,showing⟩ := fill_display f bs vis
    have path := r.path (wordAt_turn g)
    obtain ⟨e,he,first⟩ := r.ledger ne (wordAt_turn g)
    rw [eq] at path first
    obtain ⟨b,rest,d,hd,last⟩ := ih (see_gaps f g showing q)
    refine ⟨b,?_,e ++ d,?_,List.perm_iff_count.mpr ?_⟩
    · rw [List.flatten_cons,List.length_append]
      exact path.trans rest
    · rw [List.length_append,he,hd,List.length_cons,Nat.mul_succ,Nat.add_comm]
    · intro z
      have aa := List.perm_iff_count.mp first z
      have bb := List.perm_iff_count.mp last z
      simp only [List.flatMap_cons,List.count_append] at aa bb ⊢
      omega

/-- If all scheduled cuts are present in the input, all prescribed
contacts and all untouched bonds occur in the result. -/
theorem Batch.install {fixed : List (Int × Int)} (plan : Batch out u rows)
    (vis : Visible u a) (start : (bonds a).Perm (fixed ++ rows.flatMap (openings out))) :
    ∃ b, Path a b rows.flatten.length ∧
      ∃ extra : List (Int × Int), extra.length = 2 * rows.length ∧
        (bonds b).Perm (fixed ++ rows.flatMap (internal out) ++ extra) := by
  obtain ⟨b,p,e,h,final⟩ := plan.execute vis
  refine ⟨b,p,e,h,List.perm_iff_count.mpr ?_⟩
  intro z
  have aa := List.perm_iff_count.mp start z
  have bb := List.perm_iff_count.mp final z
  simp only [List.count_append] at aa bb ⊢
  omega

/-- A packet is a segment of the visible list together with the actual
interval carrying it. Extra pieces need not be visible. -/
structure Packet where
  bands : List Word
  word : Word
  shows : Visible bands word

def reflect (u : List Word) := u.reverse.map flip

theorem reflect_reflect (u : List Word) : reflect (reflect u) = u := by
  simp [reflect,List.map_reverse,show flip ∘ flip = id from funext flip_flip]

def key (u : List Word) := if u ≤ reflect u then u else reflect u

theorem key_eq {u v : List Word} (h : key u = key v) :
    u = v ∨ u = reflect v := by
  unfold key at h
  split at h <;> split at h
  · exact .inl h
  · exact .inr h
  · exact .inr (by rw [← h,reflect_reflect])
  · exact .inl (by simpa only [reflect_reflect] using congrArg reflect h)

def Packet.turn (p : Packet) : Packet := ⟨reflect p.bands,flip p.word,p.shows.reflect⟩

private theorem bisect (h : Visible (u ++ v) a) :
    ∃ l r, a = l ++ r ∧ Visible u l ∧ Visible v r := by
  induction u generalizing a with
  | nil => exact ⟨[],a,rfl,.nil _,h⟩
  | cons i u ih =>
    cases h with
    | cons z _ rest =>
      obtain ⟨l,r,rfl,left,right⟩ := ih rest
      exact ⟨z ++ i ++ l,r,by simp [List.append_assoc],.cons z i left,right⟩

variable {xs ys : List (List Word)}

private theorem divide (h : Visible xs.flatten a) :
    ∃ (ps : List Packet) (tail : Word),
      a = (ps.map Packet.word).flatten ++ tail ∧ ps.map Packet.bands = xs := by
  induction xs generalizing a with
  | nil => exact ⟨[],a,rfl,rfl⟩
  | cons x xs ih =>
    rw [List.flatten_cons] at h
    obtain ⟨l,r,rfl,left,right⟩ := bisect h
    obtain ⟨ps,tail,rfl,e⟩ := ih right
    refine ⟨⟨x,l,left⟩ :: ps,tail,?_,?_⟩
    · simp [List.append_assoc]
    · simp [e]

private theorem arrange {ps : List Packet}
    (h : ((ps.map Packet.bands).map key).Perm (ys.map key)) :
    ∃ qs : List Packet, qs.map Packet.bands = ys ∧
      ((ps.map Packet.word).map blockKey).Perm ((qs.map Packet.word).map blockKey) := by
  induction ys generalizing ps with
  | nil =>
    have : ps = [] := by simpa using h.eq_nil
    subst ps
    exact ⟨[],rfl,.nil⟩
  | cons y ys ih =>
    rw [List.map_cons] at h
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_cons_self ..))
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,s,rfl⟩ := List.mem_iff_append.mp hp
    simp only [List.map_append,List.map_cons,eq] at h
    have rem := (List.perm_middle.symm.trans h).cons_inv
    obtain ⟨qs,qa,qw⟩ := ih (ps := l ++ s) (by simpa only [List.map_append] using rem)
    have choose : ∃ q : Packet, q.bands = y ∧ blockKey p.word = blockKey q.word := by
      rcases key_eq eq with e | e
      · exact ⟨p,e,rfl⟩
      · exact ⟨p.turn,by simp [Packet.turn,e,reflect_reflect],(blockKey_flip _).symm⟩
    obtain ⟨q,qy,qk⟩ := choose
    refine ⟨q :: qs,by simp [qy,qa],?_⟩
    simp only [List.map_append,List.map_cons,qk] at qw ⊢
    exact List.perm_middle.trans (.cons _ qw)

private theorem shows_all (ps : List Packet) (t : Word) :
    Visible (ps.map Packet.bands).flatten ((ps.map Packet.word).flatten ++ t) := by
  induction ps with
  | nil => exact .nil _
  | cons p ps ih =>
    simp only [List.map_cons,List.flatten_cons,List.append_assoc]
    exact p.shows.append ih

/-- Arrange signed packets of bands at a cost of at most two flips per
packet. Each packet may contain an arbitrary number of marked pieces. -/
theorem prepare (vis : Visible xs.flatten a) (h : (xs.map key).Perm (ys.map key)) :
    ∃ b m, Path a b m ∧ m ≤ 2 * ys.length ∧ Visible ys.flatten b := by
  obtain ⟨ps,t,rfl,rfl⟩ := divide vis
  obtain ⟨qs,rfl,hq⟩ := arrange h
  obtain ⟨m,path,cost⟩ := two_per_block hq
  exact ⟨_,m,path.append t,by simpa using cost,shows_all qs t⟩

private theorem one_flip (p s : Word) (ne : p ≠ []) :
    ∃ lost new : List (Int × Int), lost.length = new.length ∧ new.length ≤ 2 ∧
      (bonds (flip p ++ s) ++ lost).Perm (bonds (p ++ s) ++ new) := by
  cases s with
  | nil =>
    refine ⟨[],[],rfl,by decide,?_⟩
    simp only [List.append_nil,bonds,flip_flip]
    exact List.perm_append_comm
  | cons y s =>
    have turn : flip p ≠ [] := by simpa [flip] using ne
    obtain ⟨x,u,hu⟩ := List.exists_cons_of_ne_nil turn
    obtain ⟨z,v,hv⟩ := List.exists_cons_of_ne_nil ne
    have old := attach (a := p) (b := y :: s) (x := x) (y := y) (by rw [hu]; rfl) rfl
    have now := attach (a := flip p) (b := y :: s) (x := z) (y := y)
      (by rw [flip_flip,hv]; rfl) rfl
    refine ⟨bond (-x) y,bond (-z) y,rfl,by simp [bond],List.perm_iff_count.mpr ?_⟩
    intro i
    have ho := List.perm_iff_count.mp old i
    have hn := List.perm_iff_count.mp now i
    have h : (bonds (flip p)).count i = (bonds p).count i := by
      simp [bonds,flip_flip,List.count_append,Nat.add_comm]
    simp only [List.count_append,h] at ho hn ⊢
    omega

/-- Each prefix flip changes at most one undirected bond, both
orientations counted, and a full-stack flip changes none. -/
theorem bond_loss {m : Nat} (path : Path a b m) :
    ∃ lost new : List (Int × Int), lost.length = new.length ∧ new.length ≤ 2 * m ∧
      (bonds b ++ lost).Perm (bonds a ++ new) := by
  induction path with
  | done => exact ⟨[],[],rfl,by simp,.refl _⟩
  | step p s ne _ ih =>
    obtain ⟨l,r,eq,le,first⟩ := one_flip p s ne
    obtain ⟨l',r',eq',le',later⟩ := ih
    refine ⟨l ++ l',r ++ r',by simp [eq,eq'],by rw [List.length_append]; omega,
      List.perm_iff_count.mpr ?_⟩
    intro i
    have ho := List.perm_iff_count.mp first i
    have hn := List.perm_iff_count.mp later i
    simp only [List.count_append] at ho hn ⊢
    omega

/-- Any number of bands and rounds, with a preparation cost depending
only on the number of packets. The possible loss of old bonds also
depends only on packet count. All scheduled cuts in the original word
are accounted for by `start`. -/
theorem prepared_batch {fixed : List (Int × Int)}
    (vis : Visible xs.flatten a) (reorder : (xs.map key).Perm (ys.map key))
    (plan : Batch out ys.flatten rows)
    (start : (bonds a).Perm (fixed ++ rows.flatMap (openings out))) :
    ∃ b m, Path a b (m + rows.flatten.length) ∧ m ≤ 2 * ys.length ∧
      ∃ lost extra : List (Int × Int), lost.length ≤ 2 * m ∧
        extra.length = lost.length + 2 * rows.length ∧
        (bonds b ++ lost).Perm (fixed ++ rows.flatMap (internal out) ++ extra) := by
  obtain ⟨c,m,p,cost,showing⟩ := prepare vis reorder
  obtain ⟨l,r,eq,le,changed⟩ := bond_loss p
  obtain ⟨d,q,e,he,installed⟩ := plan.execute showing
  refine ⟨d,m,p.trans q,cost,l,r ++ e,by omega,by simp [he,eq],List.perm_iff_count.mpr ?_⟩
  intro i
  have h₀ := List.perm_iff_count.mp start i
  have h₁ := List.perm_iff_count.mp changed i
  have h₂ := List.perm_iff_count.mp installed i
  simp only [List.count_append] at h₀ h₁ h₂ ⊢
  omega

/-- The gap names are distinct and nonzero. -/
private theorem order (bs : List Band) :
    (gaps (display bs)).map Int.natAbs = (List.range' 1 (bs.length + 1)).reverse := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (bs.length + 2) :: (gaps (b.tokens ++ display bs)).map Int.natAbs = _
    rw [gaps_append,b.closed,List.nil_append,ih,List.length_cons,
      List.range'_concat (n := bs.length + 1),List.reverse_append]
    simp only [List.reverse_singleton,List.singleton_append,Nat.one_mul]
    congr 1
    omega

/-- Pull a chosen output subdivision back through any signed permutation
of the gaps. A previously reversed gap must be loaded back to front. -/
private theorem load_gaps {is : Word} {packets : List (List Word)}
    (distinct : (is.map Int.natAbs).Nodup) (pos : 0 ∉ is.map Int.natAbs)
    (len : packets.length = is.length) :
    ∃ f : Nat → List Word, is.map (units f) = packets := by
  induction is generalizing packets with
  | nil =>
    simp at len
    subst packets
    exact ⟨fun _ => [],rfl⟩
  | cons i is ih =>
    cases packets with
    | nil => simp at len
    | cons u us =>
      simp only [List.map_cons,List.nodup_cons] at distinct
      simp only [List.map_cons,List.mem_cons,not_or] at pos
      obtain ⟨f,eq⟩ := ih distinct.2 pos.2 (by simpa using len)
      let g := fun k => if k + 1 = i.natAbs then
          (if i < 0 then reflect u else u) else f k
      refine ⟨g,?_⟩
      have tail : is.map (units g) = is.map (units f) := by
        apply List.map_congr_left
        intro j hj
        have different : j.natAbs ≠ i.natAbs := by
          intro h
          exact distinct.1 (List.mem_map.mpr ⟨j,hj,h⟩)
        cases j with
        | ofNat j =>
          cases j with
          | zero => rfl
          | succ j =>
            change j + 1 ≠ _ at different
            simp [units,g,different]
        | negSucc j =>
          change j + 1 ≠ _ at different
          simp [units,g,different]
      rw [List.map_cons,tail,eq]
      congr 1
      cases i with
      | ofNat i =>
        cases i with
        | zero => exact (pos.1 rfl).elim
        | succ i =>
          change g i = u
          unfold g
          rw [if_pos (show i + 1 = (Int.ofNat (i + 1)).natAbs from rfl),
            if_neg (show ¬ Int.ofNat (i + 1) < 0 from Int.not_lt.mpr (Int.natCast_nonneg _))]
      | negSucc i =>
        have ge : g i = reflect u := by simp [g]
        change reflect (g i) = u
        rw [ge,reflect_reflect]

private def initial (f : Nat → List Word) : Nat → List Word
  | 0 => []
  | n+1 => f n

private theorem units_perm (f : Nat → List Word) (is : Word) :
    ((is.flatMap (units f)).map blockKey).Perm
      (((is.map Int.natAbs).flatMap (initial f)).map blockKey) := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_cons]
    refine List.Perm.append ?_ ih
    cases i with
    | ofNat i => cases i <;> exact .refl _
    | negSucc i =>
      change ((f i).reverse.map flip |>.map blockKey).Perm ((f i).map blockKey)
      rw [List.map_map,show blockKey ∘ flip = blockKey from funext blockKey_flip]
      exact (List.reverse_perm (f i)).map blockKey

private theorem inventory (f : Nat → List Word) (bs : List Band) :
    (layout f bs).Perm
      (bs.map Band.word ++ (gaps (display bs)).flatMap (units f)) := by
  induction bs with
  | nil =>
    change (f 0).Perm (f 0 ++ [])
    rw [List.append_nil]
  | cons b bs ih =>
    have eq : gaps (display (b :: bs)) =
        Int.ofNat (bs.length + 2) :: gaps (display bs) := by
      change _ :: gaps (b.tokens ++ display bs) = _
      rw [gaps_append,b.closed,List.nil_append]
    rw [layout,eq,List.flatMap_cons,List.map_cons,List.cons_append]
    change (f (bs.length + 1) ++ b.word :: layout f bs).Perm
      (b.word :: (bs.map Band.word ++ (f (bs.length + 1) ++ _)))
    apply List.perm_iff_count.mpr
    intro z
    have hc := List.perm_iff_count.mp ih z
    simp only [List.count_append,List.count_cons] at hc ⊢
    omega

/-- Construct the preceding round backwards. Split the already prepared
future list into any r+1 packets and invert the signed gap permutation.
No order of the pieces within an output packet is assumed. -/
theorem pullback {bs : List Band} {packets : List (List Word)}
    (safe : Flanked out (display bs)) (play : Plays w (marks (display bs)))
    (ne : w ≠ []) (len : packets.length = bs.length + 1)
    (tail : Batch out packets.flatten rows) :
    ∃ (q : Tape) (f : Nat → List Word),
      Run out w (display bs) q ∧ (gaps q).map (units f) = packets ∧
      Batch out (layout f bs) (w :: rows) ∧
      ((layout f bs).map blockKey).Perm
        ((bs.map Band.word ++ packets.flatten).map blockKey) := by
  obtain ⟨q,r⟩ := run safe play
  have hp := r.perm
  rw [order] at hp
  have pr := hp.symm.trans (List.reverse_perm _)
  have nodup := pr.nodup_iff.mpr (List.nodup_range' 1)
  have pos : 0 ∉ (gaps q).map Int.natAbs := by
    rw [pr.mem_iff]
    simp [List.mem_range']
    intro i hi
    omega
  have eq := pr.length_eq
  rw [List.length_map,List.length_range'] at eq
  obtain ⟨f,fill⟩ := load_gaps nodup pos (len.trans eq.symm)
  have packed : (gaps q).flatMap (units f) = packets.flatten := by
    rw [List.flatMap_def,fill]
  refine ⟨q,f,r,fill,.next ne r (by rw [packed]; exact tail),?_⟩
  apply ((inventory f bs).map blockKey).trans
  rw [List.map_append,List.map_append,← packed]
  apply List.Perm.append_left
  exact ((units_perm f _).trans ((r.perm.flatMap_right (initial f)).map blockKey)).trans
    (units_perm f _).symm

/-- All supplied rows are independently playable on their own active
bands. No interleaving or combined plan is supplied. -/
inductive Rows (out : Int → Int) : List Word → List Word → Prop
  | nil : Rows out [] []
  | cons {bs : List Band} {w : Word} {u rows : List Word}
      (safe : Flanked out (display bs)) (play : Plays w (marks (display bs)))
      (ne : w ≠ []) (tail : Rows out u rows) :
      Rows out (bs.map Band.word ++ u) (w :: rows)

/-- There is always a signed arrangement of the active bands permitting
all rounds, with no preparation during visits. This existence theorem
does not bound the number of packets needed to obtain the initial
arrangement from an arbitrary given stack. -/
theorem Rows.synthesize (h : Rows out u rows) :
    ∃ v, (u.map blockKey).Perm (v.map blockKey) ∧ Batch out v rows := by
  induction h with
  | nil => exact ⟨[],.nil,.done⟩
  | @cons bs w u rows safe play ne _ ih =>
    obtain ⟨v,p,plan⟩ := ih
    let packets := v :: List.replicate bs.length ([] : List Word)
    have flat : packets.flatten = v := by
      have empty (n : Nat) : (List.replicate n ([] : List Word)).flatten = [] := by
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ,ih]
      simp [packets,empty]
    obtain ⟨q,f,_,_,ready,order⟩ := pullback (packets := packets) safe play ne
      (by simp [packets]) (by rw [flat]; exact plan)
    refine ⟨layout f bs,List.Perm.trans ?_ order.symm,ready⟩
    rw [flat,List.map_append,List.map_append]
    exact .append_left _ p

/-- No joint layout needs to be supplied. Independent projections give
one common arrangement from which every realization, even with arbitrary
unmarked pieces between the bands, has the requested path. -/
theorem Rows.execute (h : Rows out u rows) :
    ∃ v, (u.map blockKey).Perm (v.map blockKey) ∧
      ∀ a, Visible v a → ∃ b, Path a b rows.flatten.length ∧
      ∃ extra : List (Int × Int), extra.length = 2 * rows.length ∧
        (bonds b ++ rows.flatMap (openings out)).Perm
          (bonds a ++ rows.flatMap (internal out) ++ extra) := by
  obtain ⟨v,p,ready⟩ := h.synthesize
  exact ⟨v,p,fun _ vis => ready.execute vis⟩

end BurntLimit.Batching
