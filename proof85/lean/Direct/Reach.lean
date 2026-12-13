import Direct.Contact

/-!
Query the other end of a label contact. A previously unseen singleton can
fall in any gap. The source and destination of each recorded arrow stay
visible, so conflicting arrows can never enter a real execution.
-/
namespace Pancakes.Direct.Boost
open List Tok

variable {a : Net} {p q l r marks u v : Row} {n i j k x y z : Nat} {w : Tally}
    {ts us vs : View} {e : Edges}

variable {c : Base a n p} {s : Board} {d : Bool}

def neighbors (s : Board) (i : Nat) : List Board :=
  let x := i/4
  let d := i%4 == 1
  let known := ((ports s.ts).filter (candidate s.e d x)).map fun y =>
    (⟨s.ts,edge d x y :: s.e⟩ : Board)
  known ++ (positions s.ts).map fun (l,r) =>
    ⟨l++gap::run i i::gap::r,edge d x i :: s.e⟩

def readyToAsk (s : Board) (i : Nat) : Bool :=
  4 ≤ i && i%4 < 2 && (ports s.ts).contains (i/4) && free s.e (i%4 == 1) (i/4)

def ask (st : Ready c w s) (i : Nat) (ok : readyToAsk s i)
    (safe : 4 ≤ i → c.val (i/4) ∉ c.marks → c.val i ∉ c.marks) : Choice c w (neighbors s i) := by
  simp [readyToAsk] at ok
  obtain ⟨⟨⟨big,dir⟩,hx⟩,fr⟩ := ok
  have clear := safe big (st.tiles.clear hx)
  have adj := Related.fromChild c big dir
  match eq : (ports s.ts).find? (fun y => c.val y == c.val i) with
  | some y =>
    have hy := mem_of_find?_eq_some eq
    have link := adj.eq (z:=y) (by simpa using find?_some eq)
    have valid := link.possible st hx fr
    refine ⟨⟨s.ts,edge (i%4 == 1) (i/4) y::s.e⟩,?_,st.h,st.tiles,st.price,link.append st.arrows hx hy⟩
    exact mem_append_left _ (mem_map.mpr ⟨y,mem_filter.mpr ⟨hy,valid⟩,rfl⟩)
  | none =>
    have miss : ∀ j ∈ ports s.ts, c.val j ≠ c.val i :=
      fun j hj => by simpa using find?_eq_none.mp eq j hj
    have m := c.pm.symm.subset (mem_range.mpr (c.lt i))
    obtain ⟨⟨l,r,u,v,t,b,k,g,left,mid,right,frm,sh,price⟩,hit⟩ := st.tiles.hiddenLabel m miss
    obtain ⟨a₁,a₂,j₁,j₂,pre,post,msh,rate⟩ := mid.atLabel hit clear
    let view := l++gap::run i i::gap::r
    have sub : ports s.ts ⊆ ports view := by
      intro z h
      simp only [frm,view,portApp,mem_append,ports,if_true,mem_cons] at h ⊢
      exact h.imp_right (.inr)
    have mi : i ∈ ports view := by simp [view,portApp,ports]
    have arrows := adj.append (st.arrows.more sub) (sub hx) mi
    refine ⟨_,?_,b+(j₁+(j₂+g)),?_,?_,arrows⟩
    · exact mem_append_right _ (mem_map.mpr ⟨(l,r),by rw [frm];exact position _ _,rfl⟩)
    · have panel := left.cat (.hidden pre (.dot i clear (.hidden post right)))
      simp only [msh,append_assoc,cons_append] at sh
      simpa only [← sh] using panel
    · have pr := st.price
      simp [tally_eq] at price rate
      simp [frm,view,Tok.val,single] at price rate pr ⊢
      omega

def start : Board := ⟨[gap,run 1 1,gap],[]⟩

def launch (c : Base a n p) (h : Store n c.marks p w) :
    Ready c w start := by
  have m := c.pm.symm.subset (mem_range.mpr (c.lt 1))
  obtain ⟨l,r,b,k,pre,post,shape,price⟩ := h.atLabel m c.rootClear
  refine ⟨b+(k+0),?_,by simp [tally_eq,single] at price;simp [start,Tok.val];omega,by intro i j m;simp [start] at m⟩
  simpa [start,← shape] using Panel.hidden pre (Panel.dot (f:=c.val) 1 c.rootClear (Panel.hidden post .nil))

end Pancakes.Direct.Boost
