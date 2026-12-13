import Direct.Reach

/-!
Physical inspection at a gap. Empty gaps disappear, including those
that touch a stack boundary. A nonempty gap yields one new singleton
on the inspected side. The two sides use inverse physical paths.
-/
namespace Pancakes.Direct.Boost
open List Tok

variable {a : Net} {p q l r marks u v : Row} {n i k x y z : Nat} {w j : Tally}
    {ts us vs : View} {e : Edges}

variable {c : Base a n p} {s : Board} {d : Bool}

theorem first_only (nd : (l++x::r).Nodup) (h : (l++x::r).head? = some x) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons y l =>
    simp at h
    subst y
    have ne := (nodup_cons.mp nd).1
    simp at ne

theorem last_only (nd : (l++x::r).Nodup) (h : (l++x::r).getLast? = some x) :
    r = [] := by
  have q := (reverse_perm _).nodup_iff.mpr nd
  rw [← head?_reverse] at h
  simp only [reverse_append,reverse_cons,append_assoc,cons_append,nil_append] at h q
  exact reverse_eq_nil_iff.mp (first_only q h)

theorem atFront (left : Panel n c.marks c.val ts l j) (big : 4 ≤ i)
    (dir : i%4=2) (side : ts.getLast? = some (run (i/4) (i/4)))
    (shape : p=l++(u++r)) (ne : u≠[]) :
    u.head? = some (c.val i) := by
  obtain ⟨_,rfl⟩ := getLast?_eq_some_iff.mp side
  obtain ⟨t,rfl⟩ := left.ends
  cases u with
  | nil => contradiction
  | cons y v =>
    simp only [append_assoc,cons_append,nil_append] at shape
    rw [c.child big,dir]
    change some y = some (along p (c.val (i/4)))
    have nd := c.nd
    rw [shape] at nd
    have e : along p (c.val (i/4)) = y := by
      exact (congrArg (fun q => along q (c.val (i/4))) shape).trans (along_edge nd)
    rw [e]

theorem atBack (right : Panel n c.marks c.val ts r j) (big : 4 ≤ i)
    (dir : i%4=3) (side : ts.head? = some (run (i/4) (i/4)))
    (shape : p=l++(u++r)) (ne : u≠[]) :
    u.getLast? = some (c.val i) := by
  obtain ⟨_,rfl⟩ := head?_eq_some_iff.mp side
  obtain ⟨t,rfl⟩ := right.starts
  have existsLast : ∃ v y, u=v++[y] := by
    obtain ⟨v,eq⟩ := getLast?_eq_some_iff.mp (getLast?_eq_some_getLast ne)
    exact ⟨v,_,eq⟩
  obtain ⟨v,y,rfl⟩ := existsLast
  rw [c.child big,dir]
  have e : p=(l++v)++y::c.val (i/4)::t := by simpa using shape
  have nd := c.nd
  rw [e] at nd
  have f : along p.reverse (c.val (i/4)) = y :=
    (congrArg (fun q => along q.reverse (c.val (i/4))) e).trans (back_edge nd)
  change _ = some (along p.reverse (c.val (i/4)))
  simp [f]


def canLook (l r : View) (i : Nat) : Bool :=
  let t := run (i/4) (i/4)
  4 ≤ i && ((i%4 == 2 && l.getLast? == some t) || (i%4 == 3 && r.head? == some t))

def views (e : Edges) (l r : View) (i : Nat) : List Board :=
  [⟨l++r,e⟩,⟨l++(if i%4=2 then run i i::gap::r else gap::run i i::r),e⟩]

def look (st : Ready c w s) (i : Nat) (l r : View) (frm : s.ts=l++gap::r)
    (ok : canLook l r i) (safe : 4 ≤ i → c.val (i/4) ∉ c.marks → c.val i ∉ c.marks) : Choice c w (views s.e l r i) := by
  obtain ⟨⟨l',r',a₁,u,a₂,b,t,g,left,mid,right,_,sh,pr⟩,e₁,e₂⟩ := st.tiles.hideAt l r frm
  dsimp only at e₁ e₂
  subst l' r'
  have bal := st.price
  simp [tally_eq] at pr
  simp [frm,Tok.val] at bal
  if e : u=[] then
    simp [e] at sh
    refine ⟨⟨l++r,s.e⟩,by simp [views],b+g,?_,by simp;omega,st.arrows.more ?_⟩
    · simpa only [← sh] using left.cat right
    · simp [frm,ports,portApp]
  else
    have nd := c.nd
    rw [sh] at nd
    have nu := (nodup_append.mp (nodup_append.mp nd).2.1).1
    simp [canLook] at ok
    obtain ⟨big,alt⟩ := ok
    have hx : i/4 ∈ ports s.ts := by
      rw [frm,portApp]
      rcases alt with ⟨_,side⟩|⟨_,side⟩
      · obtain ⟨t,eq⟩ := getLast?_eq_some_iff.mp side
        rw [eq]
        simp [portApp,ports]
      · obtain ⟨t,eq⟩ := head?_eq_some_iff.mp side
        rw [eq]
        simp [ports]
    have clear := safe big (st.tiles.clear hx)
    if f : i%4=2 then
      have h := atFront left big f (by simp [f] at alt;exact alt) sh e
      obtain ⟨l₁,r₁,j₁,j₂,pre,post,msh,rate⟩ := mid.atLabel (mem_of_head? h) clear
      rw [msh] at nu h sh
      have em := first_only nu h
      simp [tally_eq,single] at rate
      simp only [em,nil_append,cons_append] at sh
      refine ⟨⟨l++run i i::gap::r,s.e⟩,by simp [views,f],b+(j₂+g),?_,
        by simp [Tok.val];omega,st.arrows.more ?_⟩
      · simpa only [← sh] using left.cat (.dot i clear (.hidden post right))
      · intro x m
        simp [frm,portApp,ports] at m ⊢
        exact m.imp_right (.inr)
    else
      have ans : i%4=3 ∧ r.head? = some (run (i/4) (i/4)) := by simpa [f] using alt
      have h := atBack right big ans.1 ans.2 sh e
      obtain ⟨l₁,r₁,j₁,j₂,pre,post,msh,rate⟩ := mid.atLabel (mem_of_getLast? h) clear
      rw [msh] at nu h sh
      have em := last_only nu h
      simp [tally_eq,single] at rate
      simp only [em,append_assoc,cons_append,nil_append] at sh
      refine ⟨⟨l++gap::run i i::r,s.e⟩,by simp [views,f],b+(j₁+g),?_,
        by simp [Tok.val];omega,st.arrows.more ?_⟩
      · simpa only [← sh] using left.cat (.hidden pre (.dot i clear right))
      · intro x m
        simp [frm,portApp,ports] at m ⊢
        exact m.imp_right (.inr)

end Pancakes.Direct.Boost
