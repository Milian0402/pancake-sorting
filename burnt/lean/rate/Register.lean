import rate.Subrounds
import rate.Vertices

/-!
Physical registration of a packet play. During preparation a signed
marker selects an exposed slot of a whole piece. We erase the sign only
when writing the inverse record. This distinction prevents a reversal
before the last letter of a multi-item marked piece from severing it.
-/
namespace BurntLimit.Rate.Register
open Centers.Projection Batching Tally Ledger Incidences Splices Payment Runs Runs.Receipt

variable {src dst prep : Word} {us vs : List Chain} {bands ps rows : Chain}
    {out : Int → Int} {is : List Nat} {mark : Int → Bool} {fixed : Edges}

/-- Either orientation of one of the selected whole pieces. -/
def face (bands : Chain) (z : Int) := decide (z ∈ boundary bands)

theorem outside_flip (w : Word) (x : Int) (m : x ∈ outside (flip w)) : x ∈ outside w := by
  have inv (w : Word) : outside w = (w.head?).toList ++ ((flip w).head?).toList := by
    cases w with
    | nil => rfl
    | cons a w =>
      simp only [outside,flip,List.head?_map,List.head?_reverse,List.getLast?_eq_some_getLast
        (List.cons_ne_nil a w)]
      rfl
  rw [inv,flip_flip] at m
  rw [inv]
  exact List.perm_append_comm.subset m

private theorem stops {w : Word} (h : blockKey w ∈ bands.map blockKey) :
    Boundary (face bands) w := by
  obtain ⟨b,mb,e⟩ := List.mem_map.mp h
  cases w with
  | nil => exact .inl rfl
  | cons a w =>
    refine .inr ⟨_,_,rfl,decide_eq_true (List.mem_flatMap.mpr ⟨b,mb,?_⟩)⟩
    rcases blockKey_eq.mp e.symm with rfl|e
    · exact .head _
    · exact outside_flip _ _ (by rw [← e];exact .head _)

private def packet (xs : List Chain) : Int → Chain
  | .ofNat 0 => []
  | .ofNat (i+1) => xs[i]?.getD []
  | .negSucc i => reflect (xs[i]?.getD [])

private theorem turn (xs : List Chain) (i : Int) :
    packet xs (-i) = reflect (packet xs i) := by
  cases i with
  | ofNat i => cases i <;> rfl
  | negSucc i => exact (reflect_reflect _).symm

private def label (xs : List Chain) (p : Chain) : Int :=
  let n := Int.ofNat (xs.idxOf (key p)+1)
  if p = key p then n else -n

private theorem idx {xs : List Chain} {a : Chain} (m : a ∈ xs) :
    xs[xs.idxOf a]? = some a := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    by_cases h : b = a
    · simp [h]
    · simp [List.idxOf_cons,show (b == a) = false by simpa using h,
        ih ((List.mem_cons.mp m).resolve_left (Ne.symm h))]

private theorem decoded (xs ys : List Chain) (h : ys.map key ⊆ xs) :
    (ys.map (label xs)).flatMap (packet xs) = ys.flatten := by
  rw [List.flatMap_map,List.flatMap_def]
  apply congrArg List.flatten
  conv => rhs; rw [← List.map_id ys]
  apply List.map_inj_left.mpr
  intro p m
  have read : packet xs (.ofNat (xs.idxOf (key p)+1)) = key p := by
    rw [packet,idx (h (List.mem_map_of_mem m))]
    rfl
  simp only [label,id]
  split
  · exact read.trans (by symm; assumption)
  · rw [turn,read]
    have eq : key p = reflect p := by unfold key at *; split <;> simp_all
    rw [eq,reflect_reflect]

private theorem order (p : (us.map key).Perm (vs.map key)) (xs : List Chain) :
    ∃ d, Path (us.map (label xs)) (vs.map (label xs)) d ∧ d ≤ 2*vs.length := by
  let k := fun q => blockKey [Int.ofNat (xs.idxOf q + 1)]
  have norm (ys : List Chain) :
      ((ys.map (label xs)).map (fun i => [i])).map blockKey = (ys.map key).map k := by
    simp only [List.map_map,Function.comp_def]
    apply List.map_inj_left.mpr
    intro q _
    unfold label
    dsimp only
    split
    · rfl
    · exact blockKey_flip [_]
  have perm := p.map k
  rw [← norm,← norm] at perm
  obtain ⟨d,path,cost⟩ := two_per_block perm
  have singles (w : Word) : (w.map (fun x => [x])).flatten = w := by
    induction w <;> simp_all
  rw [singles,singles] at path
  exact ⟨d,path,by simpa using cost⟩

private theorem choices (w : Word) (q : Chain) (m : w ∈ reflect q) :
    blockKey w ∈ q.map blockKey := by
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  rw [blockKey_flip]
  exact List.mem_map_of_mem (List.mem_reverse.mp mx)

private theorem legal (inv : (vs.flatten.map blockKey).Perm (bands.map blockKey))
    (i : Int) (w : Word) (m : w ∈ packet (vs.map key) i) : Boundary (face bands) w := by
  have item (j : Nat) (k : Word) (hk : k ∈ ((vs.map key)[j]?).getD []) :
      blockKey k ∈ vs.flatten.map blockKey := by
    cases e : (vs.map key)[j]? with
    | none => rw [e] at hk; contradiction
    | some p =>
      rw [e] at hk
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? e)
      change k ∈ key q at hk
      have inside : blockKey k ∈ q.map blockKey := by
        unfold key at hk
        split at hk
        · exact List.mem_map_of_mem hk
        · exact choices _ _ hk
      obtain ⟨u,mu,h⟩ := List.mem_map.mp inside
      exact List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨_,mq,mu⟩,h⟩
  apply stops
  apply inv.mem_iff.mp
  cases i with
  | ofNat i =>
    cases i with
    | zero => contradiction
    | succ i => exact item i w m
  | negSucc i =>
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    rw [blockKey_flip]
    exact item _ _ (List.mem_reverse.mp mx)

theorem prepare (vis : Visible us.flatten src) (perm : (us.map key).Perm (vs.map key))
    (inv : (vs.flatten.map blockKey).Perm (bands.map blockKey)) :
    ∃ is t, Setup (face bands) src is t ∧ is.length ≤ 2*vs.length ∧ Visible vs.flatten t := by
  obtain ⟨d,path,cost⟩ := order perm (vs.map key)
  obtain ⟨is,t,q,l,g⟩ := Receipt.lift path _ (turn _) (legal inv)
    (by rw [decoded _ _ perm.subset]; exact vis)
  rw [decoded _ _ (fun _ m => m)] at g
  exact ⟨is,t,q,Nat.le_trans l cost,g⟩

private theorem remark (s : Setup (face bands) src is prep) :
    ∃ js, Setup (tagged (Receipt.anchors bands)) src js prep ∧ js.length = is.length := by
  induction s with
  | start => exact ⟨[],.start _,rfl⟩
  | push _ ne b ih =>
    obtain ⟨js,h,l⟩ := ih
    refine ⟨_,.push h ne ?_,by simp [l]⟩
    rcases b with e|⟨a,u,rfl,hit⟩
    · exact .inl e
    refine .inr ⟨_,_,rfl,decide_eq_true ?_⟩
    obtain ⟨w,mw,e⟩ := List.mem_flatMap.mp (of_decide_eq_true hit : a ∈ boundary bands)
    refine List.mem_flatMap.mpr ⟨_,mw,?_⟩
    change a.natAbs ∈ [(w.head?.getD 0).natAbs,((flip w).head?.getD 0).natAbs]
    cases w with
    | nil => contradiction
    | cons x xs =>
      simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with rfl|rfl
      · exact .head _
      · simp only [flip,List.head?_map,List.head?_reverse,List.getLast?_eq_some_getLast
          (List.cons_ne_nil x xs)]
        exact .tail _ (.head _)

def Contains (src : Word) (fixed : Edges) :=
  ∀ e, fixed.count e ≤ (bonds src).count e

private theorem join (a b : Word) (x y : Int) :
    (bonds ((a ++ [x]) ++ y::b)).Perm (bonds (a ++ [x]) ++ bonds (y::b) ++ bond x y) := by
  have move : Orientation.Motion [] [a ++ [x],y::b] [] [(x,y)] [a ++ x::y::b] := .join (.inl rfl)
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,PhaseRows.both] using PhaseRows.conservation move

private theorem larger (x y : Word) (e : Cut) :
    (bonds x).count e + (bonds y).count e ≤ (bonds (x++y)).count e := by
  cases y with
  | nil => simp [bonds,directed,flip]
  | cons u y =>
    by_cases empty : x = []
    · simp [empty,bonds,directed,flip]
    · obtain ⟨a,b,rfl⟩ : ∃ a b, x = a ++ [b] := ⟨_,_,(List.dropLast_concat_getLast empty).symm⟩
      rw [List.perm_iff_count.mp (join a y b u),List.count_append,List.count_append]
      omega

theorem contains_pieces (ps : Chain) : Contains ps.flatten (ps.flatMap bonds) := by
  induction ps with
  | nil => intro e; simp
  | cons w ps ih =>
    intro e
    rw [List.flatten_cons,List.flatMap_cons,List.count_append]
    exact Nat.le_trans (Nat.add_le_add_left (ih e) _) (larger _ _ _)

def Clear (bands : Chain) (fixed : Edges) :=
  ∀ e ∈ fixed, -e.1 ∉ boundary bands ∧ e.2 ∉ boundary bands

private theorem ends (sub : bands.map blockKey ⊆ ps.map blockKey) :
    boundary bands ⊆ boundary ps := by
  intro x mx
  obtain ⟨w,mw,e⟩ := List.mem_flatMap.mp mx
  obtain ⟨y,my,H⟩ := List.mem_map.mp (sub (List.mem_map_of_mem mw))
  refine List.mem_flatMap.mpr ⟨_,my,?_⟩
  rcases blockKey_eq.mp H.symm with rfl|rfl
  · exact e
  · exact outside_flip _ _ e

theorem free_ends (v : Valid ps.flatten) (sub : bands.map blockKey ⊆ ps.map blockKey) :
    Clear bands (ps.flatMap bonds) := by
  have nd := (boundary_perm ps).nodup (distinct_faces v)
  have dis := (List.nodup_append.mp nd).2.2
  rintro ⟨x,y⟩ m
  have rev : (-y,-x) ∈ ps.flatMap bonds := by
    obtain ⟨w,mw,e⟩ := List.mem_flatMap.mp m
    exact List.mem_flatMap.mpr ⟨_,mw,Fragments.swap e⟩
  exact ⟨fun hit => dis _ (List.mem_map_of_mem m) _ (ends sub hit) rfl,
    fun hit => dis _ (List.mem_map_of_mem rev) _ (ends sub hit) (Int.neg_neg _)⟩

theorem preserve (s : Setup (face bands) src is prep) (free : Clear bands fixed)
    (inv : Contains src fixed) : Contains prep fixed := by
  induction s with
  | start => exact inv
  | @push l r _ _ ne bound ih =>
    intro e
    have same : (bonds (flip l)).Perm (bonds l) := by
      simp only [bonds,flip_flip]; exact List.perm_append_comm
    apply Nat.le_trans _ (larger _ _ _)
    rw [List.perm_iff_count.mp same]
    rcases bound with rfl|⟨y,b,eq,h⟩
    · simpa [bonds,directed,flip] using ih e
    subst r
    by_cases mem : e ∈ fixed
    · have blocked := free _ mem
      have m : y ∈ boundary bands := of_decide_eq_true h
      obtain ⟨a,x,rfl⟩ : ∃ a x, l = a ++ [x] := ⟨_,_,(List.dropLast_concat_getLast ne).symm⟩
      · have lost : e ∉ bond x y := by
          intro d
          rcases List.mem_cons.mp d with rfl|d
          · exact blocked.2 m
          obtain rfl := List.mem_singleton.mp d
          exact blocked.1 (by simpa using m)
        have hi := ih e
        rw [List.perm_iff_count.mp (join a b x y),List.count_append,List.count_append,
          List.count_eq_zero_of_not_mem lost,Nat.add_zero] at hi
        exact hi
    · rw [List.count_eq_zero_of_not_mem mem]; omega

def Paired (es : Edges) := (es.map Orientation.turn).Perm es

private theorem pair (a b : Int) : Paired (bond a b) := by
  simp only [Paired,bond,List.map_cons,List.map_nil,Orientation.turn,Int.neg_neg]
  exact .swap _ _ _

private theorem together {es fs : Edges} (x : Paired es) (y : Paired fs) : Paired (es ++ fs) := by
  rw [Paired,List.map_append]
  exact x.append y

private theorem collect {α : Type} (f : α → Edges) (ok : ∀ a, Paired (f a)) (xs : List α) :
    Paired (xs.flatMap f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact together (ok x) ih

theorem paired_bonds (w : Word) : Paired (bonds w) := by
  have p := bonds_both w
  exact (p.map Orientation.turn).trans
    ((collect PhaseRows.both (fun _ => pair _ _) _).trans p.symm)

theorem remaining (stock : (ps.flatMap bonds).Perm (fixed ++ rows.flatMap (openings out))) :
    Paired (fixed ++ rows.flatMap (internal out)) := by
  have cuts := collect (openings out) (fun _ => collect _ (fun _ => pair _ _) _) rows
  have base := (stock.symm.map Orientation.turn).trans
    ((collect bonds paired_bonds _).trans stock)
  rw [List.map_append] at base
  have rem : Paired fixed := (List.perm_append_right_iff _).mp
    (base.trans ((List.Perm.refl _).append cuts.symm))
  have links (x : Int) (w : Word) : Paired (joins out x w) := by
    induction w generalizing x with
    | nil => exact .nil
    | cons i w ih => exact together (pair _ _) (ih _)
  apply together rem
  apply collect
  intro w
  cases w with
  | nil => exact .nil
  | cons i w => exact links _ _

/-- Cut only the free seams in the physical destination. The multiset of
bonds on the inside of its new pieces is exactly the prescribed one. -/
theorem split (v : Valid dst) (inv : Contains dst fixed) (ok : Paired fixed) :
    ∃ qs : Chain, qs.flatten = dst ∧ (∀ w ∈ qs, w ≠ []) ∧ (qs.flatMap bonds).Perm fixed := by
  let take := fun e => decide (e ∈ fixed)
  let live := (directed dst).filter take
  let spare := (directed dst).filter (fun e => !take e)
  have cut : (bonds dst).Perm (both live ++ both spare) := by
    have q := (List.filter_append_perm take (directed dst)).symm.flatMap_right PhaseRows.both
    rw [List.flatMap_append] at q
    exact (bonds_both dst).trans q
  have mem (e : Cut) (m : e ∈ fixed) : Orientation.turn e ∈ fixed :=
    ok.subset (List.mem_map_of_mem m)
  have fields (e : Cut) (ds : Edges) (m : e ∈ both ds) :
      ∃ x ∈ ds, e = x ∨ e = Orientation.turn x := by
    obtain ⟨x,mx,h⟩ := List.mem_flatMap.mp m
    exact ⟨x,mx,by simpa [PhaseRows.both,bond,Orientation.turn] using h⟩
  have nd : (bonds dst).Nodup :=
    (List.nodup_append.mp ((face_inventory dst).symm.nodup (distinct_faces v))).2.1.of_map _
      (fun a b ne eq => ne (by rw [eq]))
  have keep : (both live).Perm fixed := by
    apply List.perm_iff_count.mpr
    intro e
    have count := List.perm_iff_count.mp cut e
    rw [List.count_append] at count
    by_cases m : e ∈ fixed
    · have h := List.count_pos_iff.mpr m
      have := inv e
      have := List.nodup_iff_count.mp nd e
      have nope : e ∉ both spare := by
        intro hit
        obtain ⟨x,mx,eq⟩ := fields _ _ hit
        have blocked : x ∉ fixed := by simpa [take] using (List.mem_filter.mp mx).2
        rcases eq with rfl|rfl
        · exact blocked m
        · exact blocked (by simpa using mem _ m)
      have := List.count_eq_zero_of_not_mem nope
      omega
    · have nope : e ∉ both live := by
        intro hit
        obtain ⟨x,mx,eq⟩ := fields _ _ hit
        have yes : x ∈ fixed := of_decide_eq_true (List.mem_filter.mp mx).2
        rcases eq with rfl|rfl
        · exact m yes
        · exact m (mem _ yes)
      rw [List.count_eq_zero_of_not_mem nope,List.count_eq_zero_of_not_mem m]
  exact start_pieces (cut.trans (List.perm_append_comm.trans (keep.append_left _)))

private theorem before_unique {p r s t : Word} {i : Int} (ok : Valid (p ++ r))
    (end₁ : r.head? = some i) (end₂ : t.head? = some i) (eq : p ++ r = s ++ t) :
    p = s := by
  have one {a b c : Word} (h : Valid (a ++ c ++ b)) (h₁ : b.head? = some i)
      (h₂ : (c ++ b).head? = some i) : c = [] := by
    cases c with
    | nil => rfl
    | cons l c =>
      simp at h₂
      obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h₁
      subst l
      have nd := h.1
      rw [List.map_append,List.map_append,List.nodup_append] at nd
      exact False.elim (nd.2.2 _ (List.mem_append_right _ (.head _)) _ (.head _) rfl)
  rcases List.append_eq_append_iff.mp eq with ⟨c,rfl,rfl⟩|⟨c,rfl,rfl⟩
  · rw [← List.append_assoc] at ok
    simp [one ok end₂ end₁]
  · simp [one ok end₁ end₂]

theorem determined {w y : Word} (v : Valid src) (a : Log out src w dst)
    (b : Log out src w y) : dst = y := by
  induction a generalizing y with
  | start => cases b; rfl
  | @push z dest _ i hist step ih =>
    cases b with
    | push p q =>
      obtain rfl := ih p
      have ok := hist.path.keeps_valid v
      cases step with
      | @step l r _ _ e =>
        have split' : ∃ s t, l ++ r = s ++ t ∧ y = flip s ++ t ∧ t.head? = some (-out (-i)) := by
          generalize l ++ r = z at q ⊢
          cases q with
          | step _ back => exact ⟨_,_,rfl,rfl,back⟩
        obtain ⟨s,t,eq,rfl,back⟩ := split'
        obtain rfl := before_unique ok e back eq
        rw [List.append_cancel_left eq]

private theorem items (ps : Chain) (ne : ∀ w ∈ ps, w ≠ []) :
    (ps.flatMap bonds).length + 2*ps.length = 2*ps.flatten.length := by
  induction ps with
  | nil => rfl
  | cons w ps ih =>
    have := ih (fun _ m => ne _ (.tail _ m))
    have := List.length_pos_iff.mpr (ne w (.head _))
    rw [List.flatMap_cons,List.length_append,bond_length,List.length_cons,
      List.flatten_cons,List.length_append]
    omega

private theorem gain {u : Chain} (batch : Batch out u rows) :
    (rows.flatMap (internal out)).length + 2*rows.length =
      (rows.flatMap (openings out)).length := by
  induction batch with
  | done => rfl
  | @next _ _ w _ _ ne _ _ ih =>
    have := List.length_pos_iff.mpr ne
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,
      inside_size,opened_size,List.length_cons]
    omega

/-- The selected pieces are whole current pieces. The unchanged interior
inventory can contain arbitrary frozen seams. A successful preparation
works for every log of the same visits. The new physical decomposition
depends on the ordered display, but its interior inventory and cardinality
are independent of both the packing and the preparation. -/
theorem register (valid : Valid ps.flatten) (ne : ∀ w ∈ ps, w ≠ [])
    (whole : bands.map blockKey ⊆ ps.map blockKey)
    (stock : (ps.flatMap bonds).Perm (fixed ++ rows.flatMap (openings out)))
    (vis : Visible us.flatten ps.flatten) (perm : (us.map key).Perm (vs.map key))
    (batch : Batch out vs.flatten rows)
    (inv : (vs.flatten.map blockKey).Perm (bands.map blockKey)) :
    ∃ is prep, PreparedBands bands vs.flatten ps.flatten vs.length is prep ∧
      Contains prep (ps.flatMap bonds) ∧
      ∀ dst, Log out prep rows.flatten.reverse dst →
        ∃ qs : Chain, qs.flatten = dst ∧ Valid qs.flatten ∧ (∀ w ∈ qs, w ≠ []) ∧
          qs.length = ps.length + rows.length ∧
          (qs.flatMap bonds).Perm (fixed ++ rows.flatMap (internal out)) := by
  obtain ⟨is,t,setup,len,showing⟩ := prepare vis perm inv
  obtain ⟨js,move,num⟩ := remark setup
  have inside := preserve setup (free_ends valid whole) (contains_pieces ps)
  refine ⟨js,t,⟨move,num ▸ len,showing⟩,inside,?_⟩
  intro dst log
  have v := setup.path.keeps_valid valid
  have ok := log.path.keeps_valid v
  obtain ⟨y,hist,extra,ledger⟩ := log_batch batch showing
  obtain rfl := determined v log hist
  have covered : Contains dst (fixed ++ rows.flatMap (internal out)) := by
    intro e
    have a := inside e
    have b := List.perm_iff_count.mp stock e
    have c := List.perm_iff_count.mp ledger e
    simp only [List.count_append] at a b c ⊢
    omega
  obtain ⟨qs,flat,live,after⟩ := split ok covered (remaining stock)
  refine ⟨qs,flat,by rwa [flat],live,?_,after⟩
  have size := ((setup.path.trans log.path).keeps_labels).length_eq
  rw [List.length_map,List.length_map,← flat] at size
  have := items ps ne
  have := items qs live
  have count := stock.length_eq
  have endCount := after.length_eq
  rw [List.length_append] at count endCount
  have := gain batch
  omega

end BurntLimit.Rate.Register
