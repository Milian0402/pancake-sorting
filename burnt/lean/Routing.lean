import Rosters
import Circuits

/-!
Directed partial matchings on the row indices. Insert the joins one by
one. Each join either concatenates two open strings or closes one
string. A path in the base graph is supplied only for individual rows.
The cycle lower bound follows from the distance test on accepted joins.
-/
namespace BurntLimit.Payment.Trim
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing

variable {free goal links : Edges} {h G : Nat} {p : Roster free goal h}
  {t : Trim p} {frame : Frame} {hist : History}

/-- Local certificates for the selected joins on one side. Each row
has its original visit word, endpoint vertices and route using only
base edges. The tags retain the original orientation of the accepted
pairs even on sides that traverse them in the reverse direction. -/
structure Matching (t : Trim p) (links : Edges) (frame : Frame) (hist : History) where
  ids : List Nat
  row : Nat → Word
  table : (ids.map row).Perm t.live
  unique : ids.Nodup
  arcs : History
  outgoing : (arcs.map Prod.fst).Nodup
  incoming : (arcs.map Prod.snd).Nodup
  sends : arcs.map Prod.fst ⊆ ids
  receives : arcs.map Prod.snd ⊆ ids
  seams : (arcs.flatMap (fun e => seam p.out (row e.1) (row e.2))).Perm (both links)
  source : Nat → Nat
  target : Nat → Nat
  trace : ∀ i ∈ ids, Route frame (source i) (target i) (2*(row i).length-1) []
  tag : Nat × Nat → Nat × Nat
  names : (arcs.map tag).Perm hist
  travel : ∀ e ∈ arcs, Route frame (target e.1) (source e.2) 1 [tag e]

namespace Strings

structure Line where
  start : Nat
  tail : List Nat

def verts (s : Line) := s.start :: s.tail

def last : Nat → List Nat → Nat
  | i, [] => i
  | _, j::js => last j js

def edges : Nat → List Nat → History
  | _, [] => []
  | i, j::js => (i,j)::edges j js

def terminal (s : Line) := last s.start s.tail

def linksOf (s : Line) := edges s.start s.tail

def circuitOf (s : Line) := linksOf s ++ [(terminal s,s.start)]

def fuse (s t : Line) : Line := ⟨s.start, s.tail ++ verts t⟩

theorem fused (s t : Line) : linksOf (fuse s t) =
    linksOf s ++ (terminal s,t.start) :: linksOf t := by
  obtain ⟨i,is⟩ := s
  change edges i (is ++ verts t) = edges i is ++ (last i is,t.start) :: linksOf t
  induction is generalizing i with
  | nil => rfl
  | cons j js ih =>
    rw [List.cons_append,edges,ih,edges,List.cons_append,last]

private theorem incidence {i : Nat} {s : Line} (hit : i ∈ verts s) :
    (i = terminal s ∨ i ∈ (linksOf s).map Prod.fst) ∧
    (i = s.start ∨ i ∈ (linksOf s).map Prod.snd) := by
  obtain ⟨j,js⟩ := s
  change i ∈ j :: js at hit
  change (i = last j js ∨ i ∈ (edges j js).map Prod.fst) ∧
    (i = j ∨ i ∈ (edges j js).map Prod.snd)
  induction js generalizing j with
  | nil => simpa [edges,last] using hit
  | cons a t ih =>
    rw [last,edges,List.map_cons,List.map_cons]
    rcases List.mem_cons.mp hit with rfl|u
    · exact ⟨.inr (.head _),.inl rfl⟩
    obtain ⟨l,r⟩ := ih a u
    exact ⟨l.imp_right (fun h => .tail _ h),.inr (List.mem_cons.mpr r)⟩

def Names (ps cs : List Line) := ps.flatMap verts ++ cs.flatMap verts

def Arcs (ps cs : List Line) := ps.flatMap linksOf ++ cs.flatMap circuitOf

variable {ids : List Nat} {arcs : History} {ps cs : List Line} {x y : Nat}

structure Split (ids : List Nat) (arcs : History) (ps cs : List Line) : Prop where
  rows : (Names ps cs).Perm ids
  links : (Arcs ps cs).Perm arcs

theorem Split.ends_available (s : Split ids arcs ps cs) (i : Nat) (m : i ∈ ids) :
    (i ∈ ps.map terminal ∨ i ∈ arcs.map Prod.fst) ∧
    (i ∈ ps.map Line.start ∨ i ∈ arcs.map Prod.snd) := by
  have hit := s.rows.mem_iff.mpr m
  rw [← (s.links.map Prod.fst).mem_iff,← (s.links.map Prod.snd).mem_iff]
  rcases List.mem_append.mp hit with l|r
  · obtain ⟨p,hp,mi⟩ := List.mem_flatMap.mp l
    obtain ⟨a,b⟩ := incidence mi
    have sub : linksOf p ⊆ Arcs ps cs :=
      fun z mz => List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨p,hp,mz⟩))
    exact ⟨a.imp (fun e => List.mem_map.mpr ⟨_,hp,e.symm⟩) (fun h => List.map_subset Prod.fst sub h),
      b.imp (fun e => List.mem_map.mpr ⟨_,hp,e.symm⟩) (fun h => List.map_subset Prod.snd sub h)⟩
  · obtain ⟨p,hp,mi⟩ := List.mem_flatMap.mp r
    obtain ⟨a,b⟩ := incidence mi
    have sub : circuitOf p ⊆ Arcs ps cs :=
      fun z mz => List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨p,hp,mz⟩))
    have endHit : (terminal p,p.start) ∈ Arcs ps cs :=
      sub (List.mem_append.mpr (.inr (.head _)))
    have inside : linksOf p ⊆ Arcs ps cs := (List.subset_append_left _ _).trans sub
    exact ⟨.inr (a.elim (fun e => e.symm ▸ List.mem_map_of_mem endHit) (fun h => List.map_subset Prod.fst inside h)),
      .inr (b.elim (fun e => e.symm ▸ List.mem_map_of_mem endHit) (fun h => List.map_subset Prod.snd inside h))⟩

theorem Split.reorder (s : Split ids arcs ps cs) {qs} (perm : qs.Perm ps) :
    Split ids arcs qs cs :=
  ⟨((perm.flatMap_right _).append_right _).trans s.rows,
    ((perm.flatMap_right _).append_right _).trans s.links⟩

theorem front {a : Line} (m : a ∈ ps) : ∃ rest, (a::rest).Perm ps := by
  obtain ⟨xs,ys,e⟩ := List.mem_iff_append.mp m
  rw [e]
  exact ⟨_,List.perm_middle.symm⟩

private theorem close {p : Line} (s : Split ids arcs (p::ps) cs) :
    Split ids ((terminal p,p.start)::arcs) ps (p::cs) := by
  constructor
  · refine List.Perm.trans ?_ s.rows
    apply List.perm_iff_count.mpr
    intro z
    simp only [Names,List.flatMap_cons,List.count_append]
    omega
  · refine List.Perm.trans ?_ (s.links.cons _)
    apply List.perm_iff_count.mpr
    intro z
    simp only [Arcs,circuitOf,List.flatMap_cons,List.count_append,List.count_cons,List.count_nil]
    omega

private theorem splice {p q : Line} (s : Split ids arcs (p::q::ps) cs) :
    Split ids ((terminal p,q.start)::arcs) (fuse p q::ps) cs := by
  constructor
  · refine List.Perm.trans ?_ s.rows
    have eq : verts (fuse p q) = verts p ++ verts q := rfl
    simp [Names,eq]
  · refine List.Perm.trans ?_ (s.links.cons _)
    apply List.perm_iff_count.mpr
    intro z
    simp only [Arcs,List.flatMap_cons,fused,List.count_append,List.count_cons]
    omega

/-- Paths and cycles partition the rows and exhaust the selected
directed links, including singleton cycles when the graph has loops. -/
theorem decompose (ids : List Nat) (arcs : History)
    (outgoing : (arcs.map Prod.fst).Nodup) (incoming : (arcs.map Prod.snd).Nodup)
    (sends : arcs.map Prod.fst ⊆ ids) (receives : arcs.map Prod.snd ⊆ ids) :
    ∃ ps cs, Split ids arcs ps cs := by
  induction arcs with
  | nil =>
    let points := ids.map (fun x => Line.mk x [])
    refine ⟨points,[],?_,?_⟩
    · simp [Names,points,List.flatMap_map,verts]
    · simp [Arcs,points,List.flatMap_map,linksOf,edges]
  | cons e arcs ih =>
    obtain ⟨x,y⟩ := e
    rw [List.map_cons,List.nodup_cons] at outgoing incoming
    obtain ⟨qs,cs,s⟩ := ih outgoing.2 incoming.2
      (fun z hz => sends (.tail _ hz)) (fun z hz => receives (.tail _ hz))
    have endX := (s.ends_available x (sends (.head _))).1.resolve_right outgoing.1
    have startY := (s.ends_available y (receives (.head _))).2.resolve_right incoming.1
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp endX
    obtain ⟨rest,eq⟩ := front hp
    have next := s.reorder eq
    rw [← (eq.map Line.start).mem_iff,List.map_cons,List.mem_cons] at startY
    rcases startY with rfl|u
    · exact ⟨_,_,close next⟩
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp u
      obtain ⟨_,eq'⟩ := front hq
      exact ⟨_,_,splice (next.reorder (eq'.cons _))⟩

def strand (row : Nat → Word) (s : Line) := (verts s).map row

def arc (out : Int → Int) (row : Nat → Word) (e : Nat × Nat) :=
  seam out (row e.1) (row e.2)

private theorem front_word {row : Nat → Word} {i : Nat} {xs : List Nat} (ne : row i ≠ []) :
    ((row i :: xs.map row).flatten).head? = (row i).head? := by
  rw [List.flatten_cons,List.head?_append,List.head?_eq_some_head ne]
  rfl

private theorem back_word {row : Nat → Word} {i : Nat} {xs : List Nat}
    (ne : ∀ j ∈ i::xs, row j ≠ []) :
    ((row i :: xs.map row).flatten).getLast? = (row (last i xs)).getLast? := by
  induction xs generalizing i with
  | nil => simp [last]
  | cons j js ih =>
    rw [List.map_cons,last,List.flatten_cons,List.getLast?_append,
      ih (fun z hz => ne _ (.tail _ hz))]
    have m (a) (as : List Nat) : last a as ∈ a :: as := by
      induction as generalizing a with
      | nil => exact .head _
      | cons b bs ih => exact .tail _ (ih b)
    rw [List.getLast?_eq_some_getLast (ne (last j js) (.tail _ (m j js)))]
    rfl

theorem strand_ne {row : Nat → Word} {s : Line} (ne : ∀ j ∈ verts s, row j ≠ []) :
    (strand row s).flatten ≠ [] := by
  intro e
  have a := front_word (row := row) (i := s.start) (xs := s.tail) (ne _ (.head _))
  change (row s.start :: s.tail.map row).flatten = [] at e
  rw [e,List.head?_eq_some_head (ne _ (.head _))] at a
  contradiction

theorem along (out : Int → Int) {row : Nat → Word} {s : Line}
    (ne : ∀ j ∈ verts s, row j ≠ []) :
    bridges out (strand row s) = (linksOf s).flatMap (arc out row) := by
  obtain ⟨i,is⟩ := s
  change bridges out (row i :: is.map row) = (edges i is).flatMap (arc out row)
  change ∀ j ∈ i :: is, row j ≠ [] at ne
  induction is generalizing i with
  | nil =>
    simp [bridges,seam,edges]
  | cons j js ih =>
    rw [List.map_cons,bridges,ih j (fun z m => ne z (.tail _ m)),edges,List.flatMap_cons]
    unfold arc seam
    rw [front_word (ne j (.tail _ (.head _)))]

theorem closing (out : Int → Int) {row : Nat → Word} {s : Line}
    (ne : ∀ j ∈ verts s, row j ≠ []) :
    wrap out (strand row s) = arc out row (terminal s,s.start) := by
  obtain ⟨i,is⟩ := s
  change seam out (row i :: is.map row).flatten (row i :: is.map row).flatten =
    seam out (row (last i is)) (row i)
  unfold seam
  rw [front_word (ne _ (.head _)),back_word (fun _ m => ne _ m)]

private theorem connect (out : Int → Int) {row : Nat → Word} (cs : List Line)
    (ne : ∀ s ∈ cs, ∀ j ∈ verts s, row j ≠ []) :
    ((cs.map (strand row)).flatMap (bridges out) ++
      (cs.map (strand row)).flatMap (wrap out)).Perm
      ((cs.flatMap circuitOf).flatMap (arc out row)) := by
  induction cs with
  | nil => exact .nil
  | cons s cs ih =>
    specialize ih (fun z m => ne z (.tail _ m))
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,along out (ne s (.head _)),
      closing out (ne s (.head _)),List.flatMap_cons,circuitOf,List.flatMap_append,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    apply List.perm_iff_count.mpr
    intro x
    have := List.perm_iff_count.mp ih x
    simp only [List.count_append] at this ⊢
    omega

theorem wiring (out : Int → Int) {row : Nat → Word} (ps cs : List Line)
    (ne : ∀ s ∈ ps ++ cs, ∀ j ∈ verts s, row j ≠ []) :
    (wires out (ps.map (strand row)) (cs.map (strand row))).Perm
      ((Arcs ps cs).flatMap (arc out row)) := by
  have eq : (ps.map (strand row)).flatMap (bridges out) =
      (ps.flatMap linksOf).flatMap (arc out row) := by
    rw [List.flatMap_map,List.flatMap_assoc]
    simp only [List.flatMap_def]
    exact congrArg List.flatten (List.map_inj_left.mpr
      (fun s m => along out (ne s (List.mem_append_left _ m))))
  rw [wires,List.flatMap_append,List.append_assoc,eq,Arcs,List.flatMap_append]
  exact (connect out cs (fun s m => ne s (List.mem_append_right _ m))).append_left _

theorem cycle_sub {s : Line} (m : s ∈ cs) : (circuitOf s).Sublist (Arcs ps cs) := by
  obtain ⟨before,after,e⟩ := List.mem_iff_append.mp m
  rw [Arcs,e,List.flatMap_append,List.flatMap_cons]
  exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
    (List.sublist_append_right _ _)

private theorem starts_sub (js : History) : (js.map Prod.fst).Sublist (ends js) := by
  induction js with
  | nil => exact .slnil
  | cons e js ih =>
    obtain ⟨x,y⟩ := e
    exact .cons_cons x (ih.cons y)

theorem clean {js : History} (d : (ends js).Nodup) : js.Nodup :=
  (List.pairwise_map.mp ((starts_sub js).nodup d)).imp (fun ne eq => ne (congrArg _ eq))

end Strings

namespace Matching
open Strings

variable (a : t.Matching links frame hist)

theorem rowOK (i : Nat) (m : i ∈ a.ids) : a.row i ≠ [] ∧ (a.row i).length ≤ h :=
  t.short _ (a.table.mem_iff.mp (List.mem_map.mpr ⟨_,m,rfl⟩))

theorem segment (s : Line) (live : verts s ⊆ a.ids) (inside : linksOf s ⊆ a.arcs) :
    Route frame (a.source s.start) (a.target (terminal s))
      (2*(strand a.row s).flatten.length-1) ((linksOf s).map a.tag) := by
  obtain ⟨i,is⟩ := s
  change i::is ⊆ a.ids at live
  change Strings.edges i is ⊆ a.arcs at inside
  change Route frame (a.source i) (a.target (last i is))
    (2*(a.row i :: is.map a.row).flatten.length-1) ((Strings.edges i is).map a.tag)
  induction is generalizing i with
  | nil =>
    simp [last,Strings.edges]
    exact a.trace i (live (.head _))
  | cons j js ih =>
    have tail := ih j (fun _ m => live (.tail _ m)) (fun _ m => inside (.tail _ m))
    have step := a.travel (i,j) (inside (.head _))
    have first := a.trace i (live (.head _))
    have hi := List.length_pos_iff.mpr (a.rowOK i (live (.head _))).1
    have hj := List.length_pos_iff.mpr (a.rowOK j (live (.tail _ (.head _)))).1
    have pos : 0 < (a.row j :: js.map a.row).flatten.length := by
      rw [List.flatten_cons,List.length_append]
      omega
    rw [last,List.map_cons,List.flatten_cons,List.length_append,Strings.edges,List.map_cons,
      show 2*((a.row i).length + (a.row j :: js.map a.row).flatten.length)-1 =
        (2*(a.row i).length-1) + (1 + (2*(a.row j :: js.map a.row).flatten.length-1)) by omega]
    exact .seq first (.seq step tail)

theorem cycle {ps cs : List Line} (data : Split a.ids a.arcs ps cs)
    {s : Line} (m : s ∈ cs) (live : verts s ⊆ a.ids) (safe : Sparse frame G hist) :
    Circuit frame hist (strand a.row s) := by
  have sub := cycle_sub (ps := ps) m
  have all : circuitOf s ⊆ a.arcs := fun _ h => data.links.mem_iff.mp (sub.subset h)
  have inside : linksOf s ⊆ a.arcs := (List.subset_append_left _ _).trans all
  have last : (terminal s,s.start) ∈ a.arcs := all (List.mem_append.mpr (.inr (.head _)))
  have nd := ((data.links.map a.tag).trans a.names).symm.nodup (Strings.clean safe.clean)
  have distinct := (sub.map a.tag).nodup nd
  have incl : (circuitOf s).map a.tag ⊆ hist :=
    fun e me => a.names.mem_iff.mp (List.map_subset _ all me)
  have seg := a.segment s live inside
  have next := a.travel (terminal s,s.start) last
  have ne := strand_ne (s := s) (row := a.row) (fun j hj => (a.rowOK j (live hj)).1)
  have len := List.length_pos_iff.mpr ne
  refine ⟨a.source s.start,_,?_,?_,distinct,incl⟩
  · rw [circuitOf,List.map_append,show 2*(strand a.row s).flatten.length =
      (2*(strand a.row s).flatten.length-1)+1 by omega]
    exact .seq seg next
  · simp [circuitOf]

theorem assemble (safe : Sparse frame G hist) (room : 2*(h*h) ≤ G+1)
    {ps cs : List Line} (data : Split a.ids a.arcs ps cs) :
    Nonempty (t.Routing links) := by
  have flat : (Names ps cs).Perm a.ids := data.rows
  have cover : ((ps.map (strand a.row) ++ cs.map (strand a.row)).flatten).Perm t.live := by
    have e := (flat.map a.row).trans a.table
    rw [Names,List.map_append,List.map_flatMap,List.map_flatMap] at e
    rw [List.flatten_append]
    exact e
  have live (s) (m : s ∈ ps ++ cs) : verts s ⊆ a.ids := by
    intro i hi
    apply flat.mem_iff.mp
    rw [Names,← List.flatMap_append]
    exact List.mem_flatMap.mpr ⟨_,m,hi⟩
  have ne (s) (m : s ∈ ps ++ cs) (i) (hi : i ∈ verts s) :=
    (a.rowOK i (live s m hi)).1
  refine ⟨ps.map (strand a.row),cs.map (strand a.row),cover,?_,?_,?_⟩
  · rw [← List.map_append]
    intro b hb
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp hb
    exact strand_ne (ne s m)
  · intro b hb
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp hb
    have sub := live s (List.mem_append_right _ m)
    have rows : ∀ x ∈ strand a.row s, x ≠ [] ∧ x.length ≤ h := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact a.rowOK i (sub hi)
    obtain ⟨_,_,walk,pos,nd,incl⟩ := a.cycle data m sub safe
    exact safe.long room rows walk pos nd incl
  · exact (wiring p.out ps cs ne).trans ((data.links.flatMap_right _).trans a.seams)

theorem exists_routing (a : t.Matching links frame hist) (safe : Sparse frame G hist)
    (room : 2*(h*h) ≤ G+1) : Nonempty (t.Routing links) := by
  obtain ⟨ps,cs,data⟩ := Strings.decompose a.ids a.arcs a.outgoing a.incoming a.sends a.receives
  exact a.assemble safe room data

noncomputable def routing (a : t.Matching links frame hist) (safe : Sparse frame G hist)
    (room : 2*(h*h) ≤ G+1) : t.Routing links :=
  Classical.choice (a.exists_routing safe room)

end BurntLimit.Payment.Trim.Matching
