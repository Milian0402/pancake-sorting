import rate.Dials
import rate.Fixed
import rate.Grouping

/-!
For a fixed packing, use the canonical placements and the signed
order protocol. The bound on the number of initial pieces and all
threshold and packet estimates follow from these data.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Supports
variable {xs ys : Word} {h i N A W : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {cols : Columns} {fired : List Nat}

variable {t : Trim a} {ls ds : Word} {more kept : Edges}

variable {bs : Group} {out : Int → Int} {n : Nat}
    {hs : History} {d : t.Routing (connections (label ds) hs)}
    {gs : List Group}

private theorem before_count {splits : Edges} (l : Layout xs out splits bs) :
    l.before.length ≤ xs.length := by
  have bound (ps : Chain) (ne : ∀ w ∈ ps, w ≠ []) : ps.length ≤ ps.flatten.length := by
    induction ps with
    | nil => exact Nat.le_refl _
    | cons w ps ih =>
      have := List.length_pos_iff.mpr (ne w (.head _))
      have := ih (fun _ m => ne _ (.tail _ m))
      rw [List.length_cons,List.flatten_cons,List.length_append]
      omega
  exact Nat.le_trans (bound _ l.live) (Nat.le_of_eq (congrArg List.length l.source))

noncomputable def WorkOrder (display : Displayed xs t more base kept) (g : Graph t (boundary display.pieces) ds)
    (bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length)
    (d : t.Routing (connections (label ds) hs)) (target : List (Chain × Nat) → (Nat → Nat) → Chain → Prop) : Prop :=
  ∀ (gs : List Group) (split : gs.map List.flatten = d.paths ++ d.cycles)
      (short : ∀ b ∈ gs.flatten, b ≠ [] ∧ b.length ≤ 2*h ∧ b.flatten.length ≤ 2*h),
    let pack := packed display split short
    let pos := place g pack bounds (opening split).subset (included split short)
    ∃ cls : Nat → Nat, (∀ j < gs.flatten.length, cls j < numClasses h) ∧
      ∀ color skip, Scene.Refines cls color gs.flatten.length →
        (∀ j < gs.flatten.length, color j < refinedClasses h) →
        Separated pack.model pos color skip →
        (dropped gs.flatten skip).flatten.flatten.length ≤ xs.length/h →
        let k := Blocks.kept gs.flatten skip
        ∀ l : Layout xs a.out (t.separated more) (dropped gs.flatten skip), l.after = l.before →
          (l.before.flatMap bonds).Perm (base ++ both kept ++ openings a.out k.flatten.flatten) →
          target (gs.flatten.zipIdx.filter (fun z => !skip z.2)) color l.before

/-- Local geometry for the protocol at the chosen refinement.
The type list records one signed band order per retained block. -/
def Stages (out : Int → Int) (n h : Nat) (bs : List (Chain × Nat))
    (color : Nat → Nat) (before : Chain) : Prop :=
  ∀ fixed : Permanent.Plan before out (bs.map Prod.fst),
  ∃ (tag : Chain × Nat → BandType) (ok : Runs.Point → Nat → List Nat → Prop),
    (∀ p ∈ bs, ValidType h (tag p) ∧ (tag p).cls = color p.2 ∧
      (tag p).entries.length = p.1.flatten.length) ∧
    Protocol n h (groupLimit h) ok ∧
    let layer := firstLayer before out (bs.map Prod.fst)
    let graph := Permanent.graph fixed
    ∀ x ∈ layer.states, ∀ good : Scan.Links,
      let joins := Scan.seams (Runs.arrange before x).reverse
      good.Sublist joins → joins.length < good.length + n/h →
      (Scan.ports good).Nodup → graph.Safe (girth h (groupLimit h)) good →
      ok (layer.atState x) (n/h) (groupCounts (bs.map tag))

theorem Stages.execute {bs : List (Chain × Nat)} {color : Nat → Nat} {before : Chain}
    (hh : 4 ≤ h) (room : 20000*h^3*(h.log2+1) ≤ n.log2.log2)
    (size : before.length ≤ n) (fixed : Permanent.Plan before out (bs.map Prod.fst))
    (stage : Stages out n h bs color before) :
    Batched before out (bs.map Prod.fst) n h packetFactor := by
  obtain ⟨tag,ok,typed,run,safe⟩ := stage fixed
  have first : Exposes h (groupLimit h) (n/h) (firstLayer before out (bs.map Prod.fst))
      (fun p => ok p (n/h) (groupCounts (bs.map tag))) :=
    Protected.initial (Permanent.graph fixed) fixed.start safe
  have valid : ∀ t ∈ bs.map tag, ValidType h t := by
    intro t mt
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp mt
    exact (typed z m).1
  obtain ⟨groups,count⟩ := groupCounts_size hh valid
  rw [List.length_map] at count
  exact Scheme.batched ⟨groupLimit h,hh,groupLimit_pos hh,groupLimit_fits hh room,
    size,_,ok,groups,count.trans (List.length_map _).symm,run,first⟩ (by omega)

theorem present_of_order {display : Displayed xs t more base kept}
    {g : Graph t (boundary display.pieces) ds}
    {bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length}
    (hh : 4 ≤ h) (room : 20000*h^3*(h.log2+1) ≤ xs.length.log2.log2)
    (valid : Valid xs) (p : WorkOrder display g bounds d (Stages a.out xs.length h)) :
    Rate.Present xs (t.lane more d) base kept g.frame hs xs.length packetFactor := by
  intro gs split short
  obtain ⟨cls,cap,work⟩ := p gs split short
  let pack := packed display (d := d) split short
  let pos := place g pack bounds (opening (d := d) split).subset (included (d := d) split short)
  refine ⟨pack.model,pos,cls,numClasses h,cap,?_⟩
  intro color skip ref few sep cost k l eq inv
  have start : Scan.Pieces l.before := ⟨by rw [l.source];exact valid,l.live⟩
  have fixed := Permanent.plan start (Permanent.surviving pack.clean skip)
  exact Stages.execute hh room (before_count l) fixed (work color skip ref few sep cost l eq inv)

variable {x : Trim a} {y : Trim b} {ds la lb : Word}
    {J K : Nat} {keys : List Balance.Key} {es : List Clocks.End} {ws : List Clocks.Wheel}

def Directions (data : Records x y ds J K keys ws es i) (unique : keys.Nodup)
    (xs ys : Word) (base : Edges) (N : Nat) : Prop :=
  ∀ (l : Displayed xs x y.lost base y.saved) (r : Displayed ys y x.lost base x.saved)
    (gear : Hardware xs ys x y N (boundary l.pieces) (boundary r.pieces) ds),
    let tab := data.table gear unique
    let ix := data.input gear unique
    let iy := data.goal gear unique
    let bounds := data.joined gear unique
    WorkOrder l gear.redGraph bounds
      (ix.routing (both_safe tab).1 (Rate.reach h)) (Stages a.out xs.length h) ∧
    WorkOrder r gear.blueGraph bounds
      (iy.routing (both_safe tab).2 (Rate.reach h)) (Stages b.out ys.length h)

theorem realize {x : Trim a} {y : Trim b} (vx : Valid xs) (vy : Valid ys)
    (ne : xs ≠ []) (ny : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (p : (bonds xs).Perm (base ++ both F ++ both red))
    (q : (bonds ys).Perm (base ++ both E ++ both blue))
    (len : base.length + 2*N = 2*xs.length)
    (hh : 4 ≤ h) (room : 20000*h^3*(h.log2+1) ≤ xs.length.log2.log2)
    (ox : Owners x fired) (oy : Owners y fired)
    (data : Records x y (exposedEnds xs x y.lost) J K keys ws es i)
    (unique : keys.Nodup) (directions : Directions data unique xs ys base N) :
    Nonempty (Joint xs ys a b base N (columns J K keys ws es) i packetFactor fired) := by
  obtain ⟨l,r,gear⟩ := setup x y vx vy ne ny labels p q len
  obtain ⟨left,right⟩ := directions l r gear
  have eq := labels.length_eq
  rw [List.length_map,List.length_map] at eq
  have room' := room
  rw [eq] at room'
  exact ⟨x,y,ox,oy,data.table gear unique,label _,data.input gear unique,data.goal gear unique,
    present_of_order hh room vx left,by rw [eq]; exact present_of_order hh room' vy right⟩

end BurntLimit.Rate
