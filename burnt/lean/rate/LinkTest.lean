import rate.InsertPair
import rate.OtherCuts
import rate.PairFits
import rate.NextCut

/-! Turn the one-link projection test into flanked bands on distinct physical pieces. -/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Schedule.Sheet BandCode Runs Boxes Register Clocks
namespace Mounting
variable {ps qs : Chain} {fixed : Edges} {out : Int → Int} {r h n k t : Nat} {code : List BandEntry}
    {bands : Row → List Batching.Band} {rows : List Row} {y z : Row} {b c : Batching.Band}
    {u w : Word} {x a : Int} {i j : Nat}

variable {row : Word} {u v : Int} {R S : Int → Int → Prop}

/-- Only two distinct unsigned cuts can participate in links, and
each possible signed link can be played in this traversal. -/
def LinkTest (row : Word) (R : Int → Int → Prop) : Prop :=
  ∃ x y : Nat, ∀ p q : Int, p.natAbs ∈ row.map Int.natAbs →
    q.natAbs ∈ row.map Int.natAbs → p.natAbs ≠ q.natAbs → R p q →
    (p.natAbs = x ∨ p.natAbs = y) ∧ (q.natAbs = x ∨ q.natAbs = y) ∧ Fits row [p,q]

theorem LinkTest.restrict (ok : LinkTest row R) (sub : ∀ i j, S i j → R i j) :
    LinkTest row S := by
  obtain ⟨x,y,h⟩ := ok
  exact ⟨x,y,fun p q a b d link => h p q a b d (sub p q link)⟩

private theorem realize_pair (real : Scan.Pieces ps) (ne : row ≠ [])
    (nd : (row.map Int.natAbs).Nodup) (cover : openings out row ⊆ ps.flatMap bonds)
    (key : blockKey w ∈ ps.map blockKey)
    (order : PairOn out w u v) (one : Lone out row ps u v)
    {l r : Word} (play : Plays row (l ++ [u,v] ++ r)) :
    ∃ bs, Shows out row ps bs := by
  have hit : OnCut out w u := by
    obtain ⟨a,b,c,rfl,start,mid,_⟩ := order
    obtain ⟨t,eq⟩ := List.head?_eq_some_iff.mp start
    obtain ⟨s,rfl⟩ := List.head?_eq_some_iff.mp mid
    have left : a = flip t ++ [out u] := by rw [← flip_flip a,eq];simp [flip]
    rw [left,List.append_assoc,List.append_assoc]
    have aux (w : Word) : (out u,-out (-u)) ∈ directed (w ++ out u :: -out (-u) :: (s ++ c)) := by
      induction w with
      | nil => exact .head _
      | cons j w ih => cases w <;> exact .tail _ ih
    exact List.mem_append_left _ (aux _)
  obtain ⟨apart,avoid⟩ := other_cuts real nd cover key hit play one
  obtain ⟨b,eq,marks,safe⟩ := order.band
  exact insert_pair real ne nd cover key eq safe marks play apart avoid

theorem pair_working (real : Scan.Pieces ps) (ne : row ≠ [])
    (nd : (row.map Int.natAbs).Nodup) (cover : openings out row ⊆ ps.flatMap bonds)
    (key : blockKey w ∈ ps.map blockKey)
    (order : PairOn out w u v) (one : Lone out row ps u v) (fits : Fits row [u,v]) :
    ∃ bs, Shows out row ps bs := by
  obtain ⟨l,r,play|play⟩ := fits
  · exact realize_pair real ne nd cover key order one play
  have act : Plays row (l ++ [-v,-u] ++ r) := by simpa using play
  have rev : Lone out row ps (-v) (-u) := by
    intro i mi j mj d t mt ti tj
    simpa using (one i mi j mj d t mt ti tj).symm
  exact realize_pair real ne nd cover (by rw [blockKey_flip];exact key) order.reverse rev act

private theorem clean_pair (nd : (row.map Int.natAbs).Nodup)
    (mu : u ∈ row) (mv : v ∈ row) (d : u ≠ v) : u.natAbs ≠ v.natAbs := by
  have h := List.pairwise_map.mp nd
  exact fun eq => d (List.Pairwise.forall_of_forall_of_flip
    (R := fun i j : Int => i.natAbs = j.natAbs → i = j)
    (fun _ _ _ => rfl) (h.imp (fun ne e => (ne e).elim))
    (h.imp (fun ne e => (ne e.symm).elim)) mu mv eq)

def Recognizes (out : Int → Int) (row : Word) (ps : Chain) (R : Int → Int → Prop) : Prop :=
  ∀ i ∈ row, ∀ j ∈ row, i.natAbs ≠ j.natAbs → ∀ w ∈ ps, OnCut out w i → OnCut out w j →
    ∃ p q : Int, p.natAbs = i.natAbs ∧ q.natAbs ∈ row.map Int.natAbs ∧ p.natAbs ≠ q.natAbs ∧
      R p q ∧ (PairOn out w p q ∨ PairOn out (flip w) p q)

theorem LinkTest.shows (ok : LinkTest row R) (real : Scan.Pieces ps) (ne : row ≠ [])
    (nd : (row.map Int.natAbs).Nodup) (cover : openings out row ⊆ ps.flatMap bonds)
    (read : Recognizes out row ps R) : ∃ bs, Shows out row ps bs := by
  obtain ⟨x,y,test⟩ := ok
  have restrict {i j : Int} {w : Word} (mi : i ∈ row) (mj : j ∈ row) (d : i ≠ j)
      (mw : w ∈ ps) (ci : OnCut out w i) (cj : OnCut out w j) :
      i.natAbs = x ∨ i.natAbs = y := by
    obtain ⟨p,q,hp,hq,diff,r,_⟩ := read i mi j mj (clean_pair nd mi mj d) w mw ci cj
    rw [← hp]
    exact (test p q (hp.symm ▸ List.mem_map_of_mem mi) hq diff r).1
  by_cases pair : ∃ i ∈ row, ∃ j ∈ row, i ≠ j ∧ ∃ w ∈ ps, OnCut out w i ∧ OnCut out w j
  · obtain ⟨i,mi,j,mj,d,w,mw,ci,cj⟩ := pair
    obtain ⟨p,q,hp,hq,diff,r,order⟩ := read i mi j mj (clean_pair nd mi mj d) w mw ci cj
    obtain ⟨a,b,fit⟩ := test p q (hp.symm ▸ List.mem_map_of_mem mi) hq diff r
    have one : Lone out row ps p q := by
      intro i mi j mj d v mv vi vj
      have t := restrict mi mj d mv vi vj
      have u := restrict mj mi d.symm mv vj vi
      have h := clean_pair nd mi mj d
      omega
    rcases order with l|l
    · exact pair_working real ne nd cover (List.mem_map_of_mem mw) l one fit
    · exact pair_working real ne nd cover (by rw [blockKey_flip];exact List.mem_map_of_mem mw) l one fit
  apply solo_row real ne nd cover
  intro i mi j mj w mw wi wj
  exact Classical.byContradiction (fun d => pair ⟨i,mi,j,mj,d,w,mw,
    on_cut real cover mi mw wi,on_cut real cover mj mw wj⟩)

end Mounting
end BurntLimit.Rate
