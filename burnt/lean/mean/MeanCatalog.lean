import mean.MeanEntries

/-!
# Candidate completeness under both operations

A catalog represents every ordinary window of length one through l+1
and every rooted window of length zero through l. At a setup, removing
the pivot from an old window uses precisely the extra ordinary cut.
-/

namespace BurntMean.Named

open Names Families Coins Gaps

variable {z : State} {i j k t a l s x : Nat} {u : Order} {ms ns : List Mark}
  {p w r : List Int} {b : Int} {F : Board}

structure Catalog (l : Nat) (w : List Int) (u : Order) (F : Board) : Prop where
  safe : NoShort w l
  ordinary : ∀ {k ms}, k ≤ l → Window w (k+1) ms → labels u ms ∈ F.ordinary (k+1)
  top : ∀ {k ms}, k ≤ l → Rooted w k ms → labels u ms ∈ F.top k

theorem initial_catalog (l : Nat) : Catalog l start.word start.order start.board := by
  refine ⟨seed_noShort 1 l,?_,?_⟩
  · intro k ms _ win
    cases ms with
    | nil => have := win.length; simp at this
    | cons m ms =>
      have := win.bounds m (.head _)
      simp [start] at this
      omega
  · intro k ms _ win
    cases ms with
    | nil => rw [←win.length]; exact .head _
    | cons m ms =>
      have := win.bounds m (.head _)
      simp [start] at this
      omega

private theorem born_labels (bound : p.length ≤ u.length) (t : Nat)
    (win : Window w k ((p.length+1,true) :: ms)) :
    labels (push t p.length u) ((p.length+1,true) :: ms) =
      t :: labels u (ms.map (unstep (p.length+1))) := by
  have miss : p.length+1 ∉ ms.map Prod.fst := (List.nodup_cons.mp (show
    (p.length+1) :: ms.map Prod.fst |>.Nodup from win.fresh)).1
  rw [labels_cons, read_fresh bound,birth_labels bound t (fun m h => (win.tail.bounds m h).1) miss]

private theorem oriented_labels (u : Order) (dir : ms = ns ∨ backwards ms = ns) :
    labels u ms = labels u ns ∨ labels u ms = (labels u ns).reverse := by
  rcases dir with rfl|rfl
  · exact .inl rfl
  · exact .inr (by rw [labels_reverse,List.reverse_reverse])

private theorem oriented_window (win : Window w k ms) (dir : ms = ns ∨ backwards ms = ns) :
    Window w k ns := by
  rcases dir with rfl|rfl
  · exact win
  · exact win.reverse

theorem Catalog.birth (h : Catalog l (p ++ b :: r) u F) (hv : p ++ b :: r ∈ sample t)
    (bound : p.length ≤ u.length) :
    Catalog l (splitStep p b r) (push t p.length u) (Families.insert t F) := by
  refine ⟨h.safe.step hv,?_,?_⟩
  · intro k ms le win
    rcases insertion_windows hv win with ⟨miss,old⟩|⟨tail,dir,root⟩
    · rw [birth_labels bound t (fun m hm => (win.bounds _ hm).1) miss]
      exact insert_old t (h.ordinary le old)
    · have start := oriented_window win dir
      have len : tail.length = k := Nat.succ.inj start.length
      rw [len] at root
      apply insert_new t (h.top le root)
      rw [← born_labels bound t start]
      exact oriented_labels _ dir
  · intro k ms le win
    cases k with
    | zero =>
      rw [List.length_eq_zero_iff.mp win.length]
      exact .head _
    | succ k =>
      obtain ⟨tail,rfl,old⟩ := win.after_step hv
      rw [born_labels bound t win.toWindow]
      exact insert_top t (h.top (by omega) old)


private theorem junction_labels {left right : List Mark}
    (eq : p.length = u.idxOf x+1) (nd : u.Nodup) (hx : x ∈ u)
    (win : Window w k (left ++ (p.length,true) :: right)) :
    labels (pivot x u) (left ++ (p.length,true) :: right) =
      ((labels u (right.map (setupMark p.length))).reverse ++
        x :: labels u ((backwards left).map (setupMark p.length))).reverse := by
  have rightRead := setup_labels (ms := right) eq (fun m h => (win.finish.tail.bounds m h).1)
  have leftRead := setup_labels (ms := backwards left) eq
    (fun m h => (win.start.reverse.bounds m h).1)
  rw [labels_append,labels_cons,pivot_label eq nd hx,←rightRead,←leftRead,labels_reverse]
  simp

theorem Catalog.setup (h : Catalog l (p ++ r) u F) (hp : p ≠ []) (hr : r ≠ [])
    (eq : p.length = u.idxOf x+1) (nd : u.Nodup) (hx : x ∈ u)
    (away : Away (p ++ r) l p.length) :
    Catalog l (BurntLimit.flip p ++ r) (pivot x u) (Families.setup x F) := by
  refine ⟨h.safe.setup hp hr away,?_,?_⟩
  · intro k ms le win
    rcases setup_windows hp hr win with ⟨_,old⟩|⟨left,right,dir,before,top⟩
    · rw [setup_labels eq (fun m hm => (win.bounds m hm).1)]
      exact setup_old x (h.ordinary le old)
    · have read := oriented_window win dir
      have len := read.length
      rw [List.length_append,List.length_cons] at len
      have path := h.ordinary (by omega) before
      rw [labels_cons,show nameAt u (p.length,false).1 = x by
        change nameAt u p.length = x
        rw [eq,label_index nd hx],
        show left.length = k-right.length by omega] at path
      apply setup_join (by omega) (h.top (by omega) top) path
      have orient := oriented_labels (pivot x u) dir
      rw [junction_labels eq nd hx read,List.reverse_reverse] at orient
      exact orient.symm
  · intro k ms le win
    cases k with
    | zero =>
      rw [List.length_eq_zero_iff.mp win.length]
      exact .head _
    | succ k =>
      obtain ⟨_,old⟩ := win.before_setup hp hr h.safe away le
      have path := h.ordinary le old
      rw [labels_cons,show nameAt u (p.length,true).1 = x by
        change nameAt u p.length = x
        rw [eq,label_index nd hx]] at path
      rw [setup_labels eq (fun m hm => (win.bounds m hm).1)]
      exact setup_tail path

theorem catalog_birth (h : Valid t z) (hi : i < t)
    (c : Catalog l z.word z.order z.board) :
    Catalog l (birth t i z).word (birth t i z).order (birth t i z).board := by
  obtain ⟨p,b,r,e,len,f⟩ := indexed_birth h hi
  have hv := h.stack
  rw [e] at c hv
  rw [f]
  change Catalog l _ (push t i z.order) (Families.insert t z.board)
  rw [←len]
  exact c.birth hv (by rw [len,h.order_length];omega)

theorem catalog_setup (h : Valid t z) (hx : x ∈ z.order)
    (c : Catalog l z.word z.order z.board)
    (away : Away z.word l (z.order.idxOf x+1)) (a s : Nat) :
    Catalog l (prepare a s l x z).word (prepare a s l x z).order (prepare a s l x z).board := by
  obtain ⟨p,r,e,hp,hr,eq,f⟩ := indexed_setup h hx a s l
  rw [e] at c
  rw [e,←eq] at away
  rw [f]
  exact c.setup hp hr eq (mem_draws.mp h.names).2.1 hx away


/-- A name that was available at the start of the block is absent
from the rooted part introduced during the block. -/
def Remote (w : List Int) (u : Order) (k x : Nat) : Prop :=
  ∀ j ms, j ≤ k → Rooted w j ms → x ∉ labels u ms

theorem Remote.away (h : Remote w u k x) (nd : u.Nodup) (hx : x ∈ u) :
    Away w k (u.idxOf x + 1) := by
  intro j ms le win mem
  apply h j ms le win
  exact List.mem_map.mpr ⟨_,mem,label_index nd hx⟩

theorem remote_birth (h : Valid t z) (hi : i < t) (lt : x < t)
    (old : Remote z.word z.order k x) :
    Remote (birth t i z).word (birth t i z).order (k+1) x := by
  obtain ⟨p,b,r,e,len,f⟩ := indexed_birth h hi
  have hv := h.stack
  rw [e] at hv old
  have bound : p.length ≤ z.order.length := by rw [len,h.order_length];omega
  rw [f]
  change Remote _ (push t i z.order) _ _
  rw [←len]
  intro j ms le win
  cases j with
  | zero =>
    rw [List.length_eq_zero_iff.mp win.length]
    simp [labels]
  | succ j =>
    obtain ⟨tail,rfl,root⟩ := win.after_step hv
    rw [born_labels bound t win.toWindow,List.mem_cons,not_or]
    exact ⟨by omega,old j _ (by omega) root⟩

end BurntMean.Named
