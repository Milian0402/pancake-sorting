import Direct.Peek
namespace Pancakes.Direct
open List Tok

instance nearDecidable (n x y : Nat) : Decidable (Near n x y) := by
  unfold Near Step
  infer_instance

variable {n a b i j k l w z W x : Nat} {p q r : Row} {f g : Env}
    {ts us vs : View} {e : Edges} {xs : Row} {s : State}

/-- Searching the hidden runs either supplies a particular gap or shows
that all possible destinations are already visible. -/
inductive Located (n : Nat) (f : Env) (x : Nat) (ts : View) (p : Row) (w : Nat) : Type
| absent (h : Fits n f (fun y => ¬ Near n x y) ts p w)
| found {l r : View} {u v t : Row} {i j k : Nat}
    (eq : ts=l++gap::r) (ep : p=u++(v++t)) (ew : w=i+(j+k))
    (hl : Pack n f l u i) (st : Pile n v j)
    (matchFound : ∃ y ∈ v, Near n x y) (hr : Pack n f r t k)

def locate (x : Nat) {ts : View} {p : Row} {w : Nat} (h : Pack n f ts p w) :
    Located n f x ts p w := by
  cases h with
  | nil => exact .absent .nil
  | @cons tok ts u v i j a tail =>
    have pass (piece : Piece n f (fun y => ¬ Near n x y) tok u i) :
        Located n f x (tok :: ts) (u ++ v) (i+j) := by
      cases locate x tail with
      | absent g => exact .absent (.cons piece g)
      | found eq ep ew hl st matchFound hr =>
        exact .found (by simp [eq]) (by simp [ep]) (by simp [ew,Nat.add_assoc])
          (.cons a hl) st matchFound hr
    cases a with
    | named ar => exact pass (.named ar)
    | hole stack =>
      if pos : ∃ y ∈ u, Near n x y then
        exact .found rfl (by simp) (by simp) .nil stack pos tail
      else exact pass (.hole stack.forget (by intro y m t;exact pos ⟨y,m,t⟩))

structure Hit (n x : Nat) (q : Row) (w : Nat) where
  a : Nat
  b : Nat
  l : Row
  u : Row
  r : Row
  i : Nat
  j : Nat
  shape : q=l++(u++r)
  wt : w=i+(cost u+j)
  before : Pile n l i
  ar : Arc n a b u
  found : ∃ y ∈ u, Near n x y
  after : Pile n r j

def findRun (x : Nat) {q : Row} {w : Nat} (pile : Pile n q w)
    (hit : ∃ y ∈ q, Near n x y) : Hit n x q w := by
  cases pile with
  | nil => simp at hit
  | @cons a b p q w ar tail =>
    if pos : ∃ y ∈ p, Near n x y then
      exact ⟨_,_,_,_,_,_,_,by simp,by simp,.nil,ar,pos,tail⟩
    else
      have right : ∃ y ∈ q, Near n x y := by
        obtain ⟨y,m,t⟩ := hit
        exact ⟨_,(mem_append.mp m).resolve_left (fun h => pos ⟨y,h,t⟩),t⟩
      obtain ⟨a',b',l,u,r,i,j,shape,wt,hl,chain,g,hr⟩ := findRun x tail right
      exact ⟨_,_,_,_,_,_,_,by simp [shape], by simp [wt,Nat.add_assoc],.cons ar hl,chain,g,hr⟩

def newTarget (he : Holds n f e) (h1 : Pack n f ts p i)
    (h2 : Pack n f us r j) (sq : Pile n q w)
    (s : small (ts++gap::us) z) (o : old e z)
    (pm : (p++(q++r)).Perm (range n))
    (hx : x ∈ ports (ts++gap::us)) (xz : x < z)
    (positive : ∃ y ∈ q, Near n (f x) y) :
    Pick n (p++(q++r)) (weight (ts++gap::us)+(i+(w+j))) (fresh ts us e z x) := by
  have other : f x ∈ p ∨ f x ∈ r := by
    rw [portApp,mem_append] at hx
    exact hx.imp (fun a => h1.forget.member a) (fun a => h2.forget.member a)
  have no : f x ∉ q := by
    intro m
    obtain ⟨_,nr,ds⟩ := nodup_append.mp (pm.nodup_iff.mpr nodup_range)
    rcases other with h|h
    · exact ds _ h _ (mem_append_left _ m) rfl
    · exact (nodup_append.mp nr).2.2 _ m _ h rfl
  have lq : InRange n q := rangeOf pm (by intro v hv;simp [hv])
  have lx : f x < n := mem_range.mp (pm.subset (by rcases other with hi|hi <;> simp [hi]))
  have nq := (nodup_append.mp (nodup_append.mp (pm.nodup_iff.mpr nodup_range)).2.1).1
  obtain ⟨a,b,u,t,v,i1,i2,eq,ew,hg,ar,found,hv⟩ := findRun (f x) sq positive
  have edge : Near n (f x) a ∨ Near n (f x) b := by
    have inside : t ⊆ q := by intro i hi; simp [eq,hi]
    have subnd : t.Nodup := by
      rw [eq] at nq
      exact (nodup_append.mp (nodup_append.mp nq).2.1).1
    obtain ⟨y,yt,ad⟩ := found
    rcases interior ar yt ad (fun _ hi => lq _ (inside hi)) lx subnd
      (fun h => no (inside h)) with rfl|rfl
    · exact .inl ad
    · exact .inr ad
  obtain ⟨tok,form,one,bal⟩ := expose f z ar
  let g := ext f z a b
  have hmid : Pack n g [gap,tok,gap] q (i1+(0+i2)) := by
    rw [eq]
    exact .cons (.hole hg) (.cons one (Tile.hole hv).pack)
  let d := if Near n (f x) a then z else z+1
  have target : Near n (f x) (g d) ∧
      State.mk (ts++[gap,tok,gap]++us) ((x,d)::e) (z+2) ∈ fresh ts us e z x := by
    unfold d
    split
    · rename_i h
      rcases form with ⟨rfl,_⟩|rfl <;> simp [fresh,g,ext,h]
    · rename_i h
      have right := edge.resolve_left h
      rcases form with ⟨rfl,rfl⟩|rfl
      · contradiction
      · simp [fresh,g,ext,right]
  have valid : Holds n g [(x,d)] := by
    intro u v m
    simp at m
    obtain ⟨hu,hv⟩ := m; subst u; subst v
    rw [show g x=f x from kept f z a b x xz]
    exact target.1
  exact ⟨_,target.2,replaceGap he h1 h2 s o (kept f z a b) valid hmid
    (by simp [bal,ew];omega)⟩
end Pancakes.Direct
