import Direct.Fence

/-!
Existing bars are kept intact during a local improvement. Every new
query is confined to singleton labels. All remaining runs stay in gaps.
-/
namespace Pancakes.Direct.Boost
open List Tok

variable {p q l r marks u v : Row} {n x y a b i j k : Nat} {w : Tally}
    {f : Env} {ts us vs : View}

inductive Store (n : Nat) (marks : Row) : Row → Tally → Type where
| nil : Store n marks [] 0
| cons {x y : Nat} {p q : Row} {w : Tally} : Arc n x y p → (p = [x] ∨ p ⊆ marks) →
    Store n marks q w → Store n marks (p++q) (fee p+w)

def Store.pile {p : Row} {w : Tally} (s : Store n marks p w) : Blocks n p w := by
  cases s with
  | nil => exact .nil
  | cons a _ h => exact .cons a h.pile

def Store.weaken {p : Row} {w : Tally} (s : Store n marks p w)
    (sub : marks ⊆ q) : Store n q p w := by
  cases s with
  | nil => exact .nil
  | cons a g h => exact .cons a (g.imp_right (fun k => Subset.trans k sub)) (h.weaken sub)

/-- A bar of length l excludes at most l origins at the root and
one per nonempty path. Existing singletons exclude none. -/
def risk (count : Nat) (w : Tally) := (10 + 8*(count-1))*w.bars

structure Covered (n : Nat) (full p : Row) (net : Net) (w : Tally) where
  marks : Row
  bad : Row
  store : Store n marks p w
  sound : ∀ x, x < n → x ∉ bad → Clean net full n x marks
  bound : 8*bad.length+w.w ≤ 8*p.length + risk net.size w

def cover (net : Net) (one : 1 ∈ net.names)
    {full l p : Row} {w : Tally} (h : Blocks n p w) (pm : full.Perm (range n))
    (sh : full=l++p) : Covered n full p net w := by
  cases h with
  | nil => exact ⟨[],[],.nil,by simp [Clean],by simp [risk]⟩
  | @cons x y a t i seg rest =>
    obtain ⟨marks,bad,s,good,h⟩ := cover net one rest pm (l:=l++a) (by rw [sh,append_assoc])
    if len : a.length = 1 then
      have small : a = [x] := by
        obtain ⟨u,rfl⟩ := seg.front
        simp at len;rw [len]
      refine ⟨marks,bad,.cons seg (.inl small) s,good,?_⟩
      simp only [risk,add_bars,add_w,fee,cost,len,if_true,length_append,Nat.zero_add] at h ⊢
      omega
    else
      have sub : marks ⊆ a++marks := fun _ h => mem_append_right _ h
      refine ⟨a++marks,excluded net full n a++bad,
        .cons seg (.inr (fun _ m => mem_append_left _ m)) (s.weaken sub),?_,?_⟩
      · intro x lt clear
        simp only [mem_append,not_or] at clear
        exact (excluded_ok pm net a lt clear.1).cat (good x lt clear.2)
      · have v := excluded_le pm sh seg net one
        simp only [risk,add_w,add_bars,fee,cost,len,if_false,length_append,Nat.mul_add,
          Nat.mul_one] at h ⊢
        omega


structure TileAt (n : Nat) (marks p : Row) (w : Tally) (x : Nat) where
  left : Row
  right : Row
  lo : Tally
  hi : Tally
  pre : Store n marks left lo
  post : Store n marks right hi
  shape : p = left ++ x :: right
  charge : w = lo + (single 1 + hi)

def Store.atLabel {p : Row} {w : Tally} (s : Store n marks p w)
    (m : x ∈ p) (g : x ∉ marks) : TileAt n marks p w x := by
  cases s with
  | nil => simp at m
  | @cons a b h t i seg flags rest =>
    if e : x ∈ h then
      have eq := flags.resolve_right (fun sub => g (sub e))
      subst h
      have r : x=a := by simpa using e
      subst x
      exact ⟨[],t,0,i,.nil,rest,rfl,by simp⟩
    else
      obtain ⟨l,r,j,k,left,right,eq,bal⟩ := rest.atLabel ((mem_append.mp m).resolve_left e) g
      exact ⟨_,_,_,_,.cons seg flags left,right,by rw [eq,append_assoc],by rw [bal,assoc]⟩

/-- A view of the same original pile, before any moves are made. -/
inductive Panel (n : Nat) (marks : Row) (f : Env) : View → Row → Tally → Type where
| nil : Panel n marks f [] [] 0
| dot {ts : View} {p : Row} {w : Tally} (i : Nat) : f i ∉ marks → Panel n marks f ts p w →
    Panel n marks f (run i i::ts) (f i::p) w
| hidden {ts : View} {p q : Row} {i j : Tally} : Store n marks p i →
    Panel n marks f ts q j → Panel n marks f (gap::ts) (p++q) (i+j)

def Panel.pack {ts : View} {p : Row} {w : Tally} (h : Panel n marks f ts p w) :
    Packet n f ts p w := by
  cases h with
  | nil => exact .nil
  | dot i _ t => simpa using Packet.cons (Entry.named (a:=i) (b:=i) (.one (f i))) t.pack
  | hidden a t => exact .cons (.hole a.pile) t.pack

def Panel.cat {ts us : View} {p q : Row} {i j : Tally}
    (h : Panel n marks f ts p i) (t : Panel n marks f us q j) :
    Panel n marks f (ts++us) (p++q) (i+j) := by
  cases h with
  | nil => simpa using t
  | dot x clear h => exact .dot x clear (h.cat t)
  | hidden a h => simpa [assoc] using Panel.hidden a (h.cat t)

theorem Panel.inject (h : Panel n marks f ts p w) (nd : p.Nodup)
    (a : i ∈ ports ts) (b : j ∈ ports ts) (eq : f i=f j) : i=j := by
  induction h with
  | nil => simp [ports] at a
  | dot z _ t ih =>
    obtain ⟨ne,d⟩ := nodup_cons.mp nd
    simp only [portCons,or_self_left] at a b
    rcases a with rfl|a
    · rcases b with rfl|b
      · rfl
      · exact False.elim (ne (eq.symm ▸ t.pack.forget.member b))
    · rcases b with rfl|b
      · exact False.elim (ne (eq ▸ t.pack.forget.member a))
      · exact ih d a b
  | hidden a t ih => exact ih (nodup_append.mp nd).2.1 ‹i ∈ ports _› ‹j ∈ ports _›


structure Window (n : Nat) (marks : Row) (f : Env) (ts : View) (p : Row) (w : Tally) where
  a : View
  b : View
  l : Row
  u : Row
  r : Row
  i : Tally
  j : Tally
  k : Tally
  left : Panel n marks f a l i
  center : Store n marks u j
  right : Panel n marks f b r k
  form : ts=a++gap::b
  shape : p=l++(u++r)
  charge : w=i+(j+k)

def Panel.hideAt {ts : View} {p : Row} {w : Tally}
    (h : Panel n marks f ts p w) (a b : View) (eq : ts=a++gap::b) :
    {z : Window n marks f ts p w // z.a=a ∧ z.b=b} := by
  cases h with
  | nil => simp at eq
  | dot i clear t =>
    cases a with
    | nil => simp at eq
    | cons x a =>
      simp only [cons_append,cons.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      obtain ⟨⟨_,_,_,_,_,_,_,_,lft,m,rgt,form,shape,c⟩,rfl,rfl⟩ := t.hideAt a b eq
      exact ⟨⟨_,_,_,_,_,_,_,_,.dot i clear lft,m,rgt,by simp [form],by simp [shape],c⟩,rfl,rfl⟩
  | hidden s t =>
    cases a with
    | nil =>
      simp at eq
      subst b
      exact ⟨⟨[],_,[],_,_,0,_,_,.nil,s,t,rfl,rfl,by simp⟩,rfl,rfl⟩
    | cons x a =>
      simp only [cons_append,cons.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      obtain ⟨⟨_,_,_,_,_,_,_,_,lft,m,rgt,form,shape,c⟩,rfl,rfl⟩ := t.hideAt a b eq
      exact ⟨⟨_,_,_,_,_,_,_,_,.hidden s lft,m,rgt,by simp [form],by simp [shape],
        by rw [c,assoc]⟩,rfl,rfl⟩

def Panel.hiddenLabel {ts : View} {p : Row} {w : Tally}
    (h : Panel n marks f ts p w) (m : x ∈ p)
    (miss : ∀ i ∈ ports ts, f i ≠ x) :
    {z : Window n marks f ts p w // x ∈ z.u} := by
  cases h with
  | nil => simp at m
  | dot i clear t =>
    have mt := (mem_cons.mp m).resolve_left (miss i (by simp [ports]) |>.symm)
    have hq := fun j hj => miss j (by rw [portCons];exact .inr (.inr hj))
    obtain ⟨⟨_,_,_,_,_,_,_,_,lft,c,rgt,form,shape,price⟩,seen⟩ := t.hiddenLabel mt hq
    exact ⟨⟨_,_,_,_,_,_,_,_,.dot i clear lft,c,rgt,by simp [form],by simp [shape],price⟩,seen⟩
  | @hidden ts l r u v s t =>
    if hit : x ∈ l then
      exact ⟨⟨[],_,[],_,_,0,_,_,.nil,s,t,rfl,rfl,by simp⟩,hit⟩
    else
      obtain ⟨⟨_,_,_,_,_,_,_,_,lft,c,rgt,form,shape,price⟩,seen⟩ :=
        t.hiddenLabel ((mem_append.mp m).resolve_left hit) miss
      exact ⟨⟨_,_,_,_,_,_,_,_,.hidden s lft,c,rgt,by simp [form],by simp [shape],
        by rw [price,assoc]⟩,seen⟩

theorem Panel.ends (h : Panel n marks f (ts++[run i i]) p w) : ∃ t, p=t++[f i] := by
  generalize eq : ts++[run i i] = us at h
  induction h generalizing ts with
  | nil => simp at eq
  | dot x _ t ih =>
    cases ts with
    | nil =>
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      cases t
      exact ⟨[],rfl⟩
    | cons u v =>
      obtain ⟨a,rfl⟩ := ih (ts:=v) (cons.inj eq).2
      exact ⟨_::a,rfl⟩
  | hidden a t ih =>
    cases ts with
    | nil => simp at eq
    | cons u v =>
      obtain ⟨b,rfl⟩ := ih (ts:=v) (cons.inj eq).2
      exact ⟨_++b,by rw [append_assoc]⟩

theorem Panel.starts (h : Panel n marks f (run i i::ts) p w) : ∃ t, p=f i::t := by
  cases h
  exact ⟨_,rfl⟩


theorem Panel.clear (h : Panel n marks f ts p w) (m : i ∈ ports ts) : f i ∉ marks := by
  induction h with
  | nil => simp [ports] at m
  | dot j clear _ ih =>
    simp [ports] at m
    rcases m with rfl|mt
    · exact clear
    · exact ih mt
  | hidden _ _ ih => exact ih m


theorem Panel.singletons (h : Panel n marks f ts p w) : big ts = 0 := by
  induction h with
  | nil => rfl
  | dot i _ t ih => simp [bigToken,ih]
  | hidden a _ ih => simp [bigToken,ih]

def Store.start (n : Nat) (p : Row) : Store n [] p (single p.length) := by
  cases p with
  | nil => exact .nil
  | cons x q =>
    have eq : single (x::q).length = fee [x] + single q.length := by
      simp [tally_eq,single,Nat.mul_add,Nat.add_comm]
    rw [eq]
    exact .cons (.one x) (.inl rfl) (Store.start n q)

end Pancakes.Direct.Boost
