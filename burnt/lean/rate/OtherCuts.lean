import rate.BlockPlay

/-!
For a display with two cuts sharing one piece, all remaining cuts
belong to distinct pieces. Membership is read by unsigned item label,
so the argument also applies when the display reverses a mark.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Batching Splices Incidences

def OnCut (out : Int → Int) (w : Word) (i : Int) :=
  (out i,-out (-i)) ∈ bonds w

def Lone (out : Int → Int) (row : Word) (ps : Chain) (p q : Int) :=
  ∀ i ∈ row, ∀ j ∈ row, i ≠ j → ∀ u ∈ ps, OnCut out u i → OnCut out u j →
    (i.natAbs = p.natAbs ∧ j.natAbs = q.natAbs) ∨
    (i.natAbs = q.natAbs ∧ j.natAbs = p.natAbs)

variable {out : Int → Int} {row w a b : Word} {i j p q : Int} {ps : Chain}

private theorem known_cut (real : Scan.Pieces ps)
    (present : (out i,-out (-i)) ∈ ps.flatMap bonds)
    (mw : w ∈ ps) (inside : (out i).natAbs ∈ w.map Int.natAbs) : OnCut out w i := by
  obtain ⟨u,mu,hit⟩ := List.mem_flatMap.mp present
  have eq := key_of_item real (List.mem_map_of_mem mu) (List.mem_map_of_mem mw)
    (Holders.ends hit).1 inside
  exact (same_key eq).2.subset hit

theorem on_cut (real : Scan.Pieces ps) (cover : openings out row ⊆ ps.flatMap bonds)
    (member : i ∈ row) (mw : w ∈ ps) (inside : (out i).natAbs ∈ w.map Int.natAbs) :
    OnCut out w i :=
  known_cut real (cover (List.mem_flatMap.mpr ⟨i,member,.head _⟩)) mw inside

theorem OnCut.sign (hit : OnCut out w i) (eq : j.natAbs = i.natAbs) : OnCut out w j := by
  rcases Int.natAbs_eq_natAbs_iff.mp eq with rfl|rfl
  · exact hit
  · simpa only [OnCut,Int.neg_neg] using Fragments.swap hit

private theorem read_cut (real : Scan.Pieces ps) (cover : openings out row ⊆ ps.flatMap bonds)
    (member : i.natAbs ∈ row.map Int.natAbs) (mw : w ∈ ps)
    (inside : (out i).natAbs ∈ w.map Int.natAbs) :
    ∃ k ∈ row, k.natAbs = i.natAbs ∧ OnCut out w k := by
  obtain ⟨k,mk,eq⟩ := List.mem_map.mp member
  refine ⟨k,mk,eq,?_⟩
  have present : (out i,-out (-i)) ∈ ps.flatMap bonds := by
    refine cover (List.mem_flatMap.mpr ⟨k,mk,?_⟩)
    rcases Int.natAbs_eq_natAbs_iff.mp eq with rfl|rfl <;> simp [bond]
  exact (known_cut real present mw inside).sign eq

theorem other_cuts (real : Scan.Pieces ps) (clean : (row.map Int.natAbs).Nodup)
    (cover : openings out row ⊆ ps.flatMap bonds) (has : blockKey w ∈ ps.map blockKey)
    (hit : OnCut out w p) (play : Plays row (a ++ [p,q] ++ b))
    (only : Lone out row ps p q) :
    (∀ i ∈ a ++ b, ∀ j ∈ a ++ b, ∀ u ∈ ps, (out i).natAbs ∈ u.map Int.natAbs →
      (out j).natAbs ∈ u.map Int.natAbs → i = j) ∧
    (∀ i ∈ a ++ b, (out i).natAbs ∉ w.map Int.natAbs) := by
  have pm : ((a ++ b) ++ [p,q]).Perm (a ++ [p,q] ++ b) := by
    rw [List.append_assoc,List.append_assoc]
    exact List.perm_append_comm.append_left _
  have names := (pm.map Int.natAbs).trans play.marks
  rw [List.map_append] at names
  obtain ⟨nd,_,away⟩ := List.nodup_append.mp (names.symm.nodup clean)
  have locate {i : Int} (m : i ∈ a ++ b) :
      i.natAbs ∈ row.map Int.natAbs :=
    names.subset (List.mem_append_left _ (List.mem_map_of_mem m))
  have force {i k l : Int} (m : i ∈ a ++ b) (mk : k ∈ row) (ml : l ∈ row)
      (eq : k.natAbs = i.natAbs) {u : Word} (mu : u ∈ ps)
      (a : OnCut out u k) (b : OnCut out u l) : k = l := by
    apply Classical.byContradiction
    intro ne
    rcases only _ mk _ ml ne u mu a b with h|h
    · exact away _ (List.mem_map_of_mem m) _ (.head _) (eq.symm.trans h.1)
    · exact away _ (List.mem_map_of_mem m) _ (.tail _ (.head _)) (eq.symm.trans h.1)
  constructor
  · intro i mi j mj u mu ui uj
    obtain ⟨k,mk,ki,cu⟩ := read_cut real cover (locate mi) mu ui
    obtain ⟨l,ml,lj,du⟩ := read_cut real cover (locate mj) mu uj
    obtain rfl := force mi mk ml ki mu cu du
    have d := List.pairwise_map.mp nd
    exact List.Pairwise.forall_of_forall_of_flip
      (R := fun x y : Int => x.natAbs = y.natAbs → x = y)
      (fun _ _ _ => rfl) (d.imp (fun ne eq => (ne eq).elim))
      (d.imp (fun ne eq => (ne eq.symm).elim)) mi mj (ki.symm.trans lj)
  · intro i mi wi
    obtain ⟨u,mu,key⟩ := List.mem_map.mp has
    obtain ⟨k,mk,ki,cu⟩ := read_cut real cover (locate mi) mu ((same_key key).1.symm.subset wi)
    have mp : p.natAbs ∈ row.map Int.natAbs := names.subset (List.mem_append_right _ (.head _))
    obtain ⟨l,ml,lp⟩ := List.mem_map.mp mp
    have du : OnCut out u l := OnCut.sign ((same_key key).2.symm.subset hit) lp
    obtain rfl := force mi mk ml ki mu cu du
    exact away _ (List.mem_map_of_mem mi) _ (.head _) (ki.symm.trans lp)

end BurntLimit.Rate.Mounting
