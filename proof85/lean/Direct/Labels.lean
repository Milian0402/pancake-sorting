import Direct.Sheet

/-!
Name every piece present at the start of an episode, including pieces
inside hidden regions. With at most 36 units of hidden credit
there are at most four such pieces across all gaps.
-/
namespace Pancakes.Direct.Trio
open List Endgame Endgame.Mark Tok
abbrev Bits := List Bool
abbrev Plan := List Bits

def debit (bits : Bits) := (bits.map (fun b => if b then 8 else 10)).sum

def symbols : Nat → Bits → Group
  | _, [] => []
  | i, b::bs => [if b then dot i else bar i false] :: symbols (i+1) bs

def make : Nat → Plan → Sheet
  | _,[] => []
  | i,g::tail => symbols i g :: make (i+g.length) tail

def flags : View → Row
  | [] => []
  | gap :: ts => 0 :: flags ts
  | run a b :: ts => (if a=b then 1 else 2) :: flags ts

def options : Nat → Nat → List Bits
  | 0, _ => [[]]
  | d+1, w => [] ::
      ((if 8 ≤ w then (options d (w-8)).map (true :: ·) else []) ++
       (if 10 ≤ w then (options d (w-10)).map (false :: ·) else []))

def layouts : Row → Nat → List Plan
  | [], w => if w=0 then [[]] else []
  | x :: ts, w =>
    if x=0 then (options 4 w).flatMap (fun bits =>
      if debit bits ≤ w then (layouts ts (w-debit bits)).map (fun tail => bits::tail) else [])
    else (layouts ts w).map (fun tail => [decide (x=1)]::tail)

def Binds (r : Rows) : Nat → List Row → Prop
  | _,[] => True
  | i,v::vs => r i = v ∧ Binds r (i+1) vs

variable {n x y a b c d k i j w : Nat} {p q : Row} {f : Env} {r : Rows} {t : Tok}
    {ts us vs : View} {e : Edges} {u v : Pattern} {g h : Group} {s z : Sheet}
    {l m : List Row}

theorem Binds.cut (ok : Binds r i (l++m)) : Binds r i l ∧ Binds r (i+l.length) m := by
  induction l generalizing i with
  | nil => exact ⟨trivial,ok⟩
  | cons x l ih =>
    rw [cons_append,Binds] at ok
    have h := ih ok.2
    exact ⟨⟨ok.1,h.1⟩,by rw [length_cons,show i+(l.length+1)=i+1+l.length by omega];exact h.2⟩

theorem bindRows (r : Rows) (i : Nat) (l : List Row)
    (h : ∀ j, r (i+j) = l[j]?.getD []) : Binds r i l := by
  induction l generalizing i with
  | nil => trivial
  | cons x l ih =>
    rw [Binds]
    refine ⟨by simpa using h 0,ih _ ?_⟩
    intro j
    rw [show i+1+j=i+(j+1) by omega,h]
    simp

theorem readSingle (h : p.length=1) (hr : r i=p) : Endgame.read r (dot i) = p := by
  obtain ⟨x,hx⟩ := length_eq_one_iff.mp h
  simp [Endgame.read,hr,hx]

structure Hidden (n : Nat) (p : Row) (w : Nat) where
  bits : Bits
  contents : List Row
  size : bits.length = contents.length
  value : debit bits = w
  correct : ∀ r i, Binds r i contents →
    (∀ u ∈ symbols i bits, Sound n r u) ∧ render r (symbols i bits).flatten = p

def hideRows {p : Row} {w : Nat} (m : Pile n p w) : Hidden n p w := by
  cases m with
  | nil => exact ⟨[],[],rfl,rfl,by simp [symbols,render]⟩
  | @cons x y a b v ar pile =>
    obtain ⟨bs,vals,size,value,correct⟩ := hideRows pile
    refine ⟨decide (a.length=1)::bs,a::vals,by simp [size],?_,?_⟩
    · simp [debit,cost] at value ⊢
      exact value
    intro r i bind
    rw [Binds] at bind
    have h := correct r (i+1) bind.2
    have ha : Endgame.read r (if decide (a.length=1) then dot i else bar i false) = a := by
      split
      · rename_i eq;exact readSingle (of_decide_eq_true eq) bind.1
      · exact bind.1
    rw [symbols]
    constructor
    · intro u hu
      rcases mem_cons.mp hu with rfl|hu
      · exact ⟨x,y,by simpa only [render,flatMap_singleton,ha] using ar⟩
      · exact h.1 u hu
    · rw [flatten_cons,render_append,h.2]
      simp only [render,flatMap_singleton,ha]

theorem shortBits (bs : Bits) (h : debit bs ≤ w) (bound : w < 8*(k+1)) :
    bs ∈ options k w := by
  induction k generalizing w bs with
  | zero =>
    cases bs with
    | nil => simp [options]
    | cons x xs =>
      simp [debit] at h;split at h <;> omega
  | succ k ih =>
    cases bs with
    | nil => simp [options]
    | cons x xs =>
      rw [options]
      cases x
      · change 10 + debit xs ≤ w at h
        rw [if_pos (show 10 ≤ w by omega)]
        exact mem_cons_of_mem _ (mem_append_right _ (mem_map.mpr ⟨_,ih xs (by omega) (by omega),rfl⟩))
      · change 8 + debit xs ≤ w at h
        rw [if_pos (show 8 ≤ w by omega)]
        exact mem_cons_of_mem _ (mem_append_left _ (mem_map.mpr ⟨_,ih xs (by omega) (by omega),rfl⟩))

structure Naming (n : Nat) (f : Env) (ts : View) (p : Row) (w : Nat) where
  plan : Plan
  contents : List Row
  allowed : plan ∈ layouts (flags ts) w
  correct : ∀ r i, Binds r i contents →
    Paint n f r ts (make i plan) ∧ render r (line (make i plan)) = p

def assign {ts : View} {p : Row} {w : Nat} (pack : Pack n f ts p w) (nd : p.Nodup) (bound : w ≤ 36) :
    Naming n f ts p w := by
  cases pack with
  | nil => exact ⟨[],[],by simp [layouts,flags],fun _ _ _ => ⟨.nil,rfl⟩⟩
  | @cons t ts u v b j head tail =>
    obtain ⟨nu,nv,_⟩ := nodup_append.mp nd
    obtain ⟨ls,vals,mem,h⟩ := assign tail nv (by omega)
    cases head with
    | hole stack =>
      obtain ⟨bs,rows,sz,eq,valid⟩ := hideRows stack
      refine ⟨bs::ls,rows++vals,?_,?_⟩
      · rw [flags,layouts,if_pos rfl]
        refine mem_flatMap.mpr ⟨bs,shortBits bs (by omega) (by omega),?_⟩
        rw [if_pos (by omega),eq,Nat.add_sub_cancel_left]
        exact mem_map.mpr ⟨ls,mem,rfl⟩
      intro r i bind
      obtain ⟨x,y⟩ := bind.cut
      obtain ⟨a,b⟩ := valid r i x
      obtain ⟨post,ep⟩ := h r _ y
      rw [make,sz]
      refine ⟨.cons (.hole a) post,?_⟩
      rw [line,flatten_cons,flatten_append,render_append,b]
      exact congrArg (u++·) ep
    | @named a b _ ar =>
      refine ⟨[decide (a=b)]::ls,u::vals,?_,?_⟩
      · by_cases same : a=b <;> simp [flags,layouts,same,mem]
      intro r i bind
      rw [Binds] at bind
      obtain ⟨post,ep⟩ := h r _ bind.2
      have ha : Endgame.read r (if decide (a=b) then dot i else bar i false) = u := by
        split
        · rename_i eq
          have same := of_decide_eq_true eq
          subst b
          exact readSingle (by rw [ar.same nu];rfl) bind.1
        · exact bind.1
      have g : render r [if decide (a=b) then dot i else bar i false] = u := by
        simp only [render,flatMap_singleton,ha]
      rw [make]
      refine ⟨.cons (.name (by rw [g];exact ar)) post,?_⟩
      simp only [symbols,length_singleton,line,flatten_cons,flatten_nil,append_nil,flatten_append,render_append,g] at ep ⊢
      rw [ep]

end Pancakes.Direct.Trio
