import rate.Packets

/-!
Expose the first entrance to each new row in a fixed departure direction.
The route table depends only on the previously encountered rows and
their subrounds. A trial stops at the first marked entrance or first
matching subround. The program itself checks freshness.
-/
namespace BurntLimit.Rate.Freezing
open Clocks Sampling Scan
open scoped Classical

variable {n h k b i j T : Nat} {ws : List Wheel} {A H : Sampling.Test} {read : List Nat}

def ids (k b : Nat) := List.range' k b

def wheels (h k b : Nat) : List Wheel :=
  (List.range (k+b)).map (fun j => (j,if j < k then rounds h else h))

theorem positive (hh : 0 < h) : ∀ w ∈ wheels h k b, 0 < w.2 := by
  intro w m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  dsimp
  split
  · exact Nat.mul_pos hh hh
  · exact hh

private theorem lookup_face (f : Nat → Nat) (js : List Nat) (m : i ∈ js) :
    (js.map (fun j => (j,f j))).lookup i = some (f i) := by
  induction js with
  | nil => contradiction
  | cons j js ih =>
    by_cases eq : i = j
    · simp [eq]
    · rw [List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr eq]
      exact ih ((List.mem_cons.mp m).resolve_left eq)

theorem coin (m : i ∈ ids k b) : (wheels h k b).lookup i = some h := by
  obtain ⟨l,r⟩ := List.mem_range'_1.mp m
  simpa only [if_neg (Nat.not_lt.mpr l)] using
    lookup_face (fun j => if j < k then rounds h else h) _ (List.mem_range.mpr r)

theorem number (m : i < k) : (wheels h k b).lookup i = some (rounds h) := by
  simpa only [if_pos m] using lookup_face (fun j => if j < k then rounds h else h) _
    (List.mem_range.mpr (show i < k+b by omega))

theorem below {v : State} (m : v ∈ draw ws) (f : ws.lookup j = some T) : v j < T := by
  induction ws generalizing v with
  | nil => contradiction
  | cons a ws ih =>
    obtain ⟨k,d⟩ := a
    obtain ⟨x,hx,t⟩ := List.mem_flatMap.mp m
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp t
    by_cases e : j = k
    · subst k
      simp at f
      simpa [Clocks.put,f] using List.mem_range.mp hx
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr e] at f
      simpa [Clocks.put,e] using ih hu f

private theorem observe (seen : Uses A read) (f : Nat → Bool) (j : Nat) :
    Uses (fun v => A v && f (v j)) (j::read) := by
  intro v w same
  have cmp := seen v w (fun x mx => same x (.tail _ mx))
  have eq : A v = A w := by
    unfold flag at cmp
    split at cmp <;> split at cmp <;> simp_all
  simp [flag,eq,same j (.head _)]

/-- Condition on one coordinate without assuming any independence
of the routes taken after different answers. -/
private theorem reveal (seen : Uses A read) (value : ws.lookup j = some T)
    (each : ∀ u < T, ∀ B : Sampling.Test, Uses B (j::read) →
      (∀ v, B v = true → A v = true ∧ v j = u) → Search ws h T H B) :
    Search ws h T H A := by
  suffices split : ∀ xs : List Nat, ∀ C : Sampling.Test, Uses C (j::read) →
      (∀ v ∈ draw ws, C v = true → v j ∈ xs) →
      (∀ v, C v = true → A v = true) → Search ws h T H C by
    exact split (List.range T) A (fun v w e => seen v w (fun x m => e _ (.tail _ m)))
      (fun _ m _ => List.mem_range.mpr (below m value)) (fun _ e => e)
  intro xs
  induction xs with
  | nil =>
    intro C _ cap _
    exact .miss (fun v m a => False.elim (List.not_mem_nil (cap v m a)))
  | cons u xs ih =>
    intro C know cap sub
    apply Search.split (fun v => v j == u)
    · by_cases ok : u < T
      · apply each u ok
        · intro v w e
          exact observe know (fun x => x == u) j v w
            (fun x m => e _ (by simpa using m))
        · intro v e
          obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
          exact ⟨sub _ a,eq_of_beq b⟩
      · apply Search.miss
        intro v m e
        have := below m value
        have := eq_of_beq (Bool.and_eq_true_iff.mp e).2
        omega
    · apply ih
      · intro v w e
        exact observe know (fun x => !(x == u)) j v w (fun x m => e _ (by simpa using m))
      · intro v m e
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
        exact (List.mem_cons.mp (cap v m a)).resolve_left (by simpa using b)
      · exact fun _ e => sub _ (Bool.and_eq_true_iff.mp e).1

/-- Each observation names a row and its revealed subround.
An instruction gives the entry boundary's coin and the new row. -/
abbrev Seen := List (Nat × Nat)
abbrev Table := Seen → Option (Nat × Nat)

def trial (k b u : Nat) (nextRow : Table) :
    Nat → List Nat → Seen → State → Bool
  | 0, _, _, _ => false
  | depth+1, read, hist, v =>
    match nextRow hist with
    | none => false
    | some (i,j) =>
      if i ∈ ids k b ∧ j < k ∧ i ∉ read ∧ j ∉ i::read then
        if v i = 0 then false else
        if v j = u then true else
          trial k b u nextRow depth (j::i::read) ((j,v j)::hist) v
      else false

variable {hist : Seen} {u : Nat} {nextRow : Table}

private theorem run (depth : Nat) (tag : u < rounds h)
    (known : Uses A read)
    (succeeds : ∀ v ∈ draw (wheels h k b), A v = true → H v = true →
      trial k b u nextRow depth read hist v = true) :
    Search (wheels h k b) h (rounds h) H A := by
  induction depth generalizing A read hist with
  | zero =>
    apply Search.miss
    intro v m a
    cases t : H v with
    | false => rfl
    | true => exact Bool.false_ne_true (succeeds v m a t) |>.elim
  | succ depth ih =>
    cases e : nextRow hist with
    | none =>
      apply Search.miss
      intro v m a
      cases t : H v with
      | false => rfl
      | true => simpa [trial,e] using succeeds v m a t
    | some z =>
      obtain ⟨i,j⟩ := z
      by_cases good : i ∈ ids k b ∧ j < k ∧ i ∉ read ∧ j ∉ i::read
      · apply Search.enter i j u known good.2.2.1 good.2.2.2 (coin good.1)
          (number good.2.1) tag
        · intro v m a t eq
          simpa [trial,e,good,eq] using succeeds v m a t
        · have used : Uses (Sampling.next A i j u) (j::i::read) :=
            observe (observe known (fun x => !(x == 0)) i) (fun x => !(x == u)) j
          apply reveal used (number good.2.1)
          intro x _ C see sub
          apply ih (hist := (j,x)::hist) (read := j::i::read)
          · exact fun v w f => see v w (fun z hz => f _ (by simpa using hz))
          intro v m a t
          obtain ⟨d,rfl⟩ := sub v a
          simp [Sampling.next,pass] at d
          simpa [trial,e,good,d.1.2,d.2] using succeeds v m d.1.1 t
      · apply Search.miss
        intro v m a
        cases t : H v with
        | false => rfl
        | true => simpa only [trial,e,if_neg good,Bool.false_eq_true] using succeeds v m a t

def hits (k b start : Nat) (nextRow : Table) : Sampling.Test :=
  fun v => trial k b (v start) nextRow k [start] [(start,v start)] v

theorem search (start : Nat) (ok : start < k) (nextRow : Table) :
    Search (wheels h k b) h (rounds h) (hits k b start nextRow) (fun _ => true) := by
  have fixed : Uses (fun _ => true) [] := fun _ _ _ => rfl
  apply reveal fixed (number ok)
  intro u lt B seen same
  apply run (hist := [(start,u)]) (nextRow := nextRow) k lt seen
  intro v _ a yes
  simpa only [hits,(same v a).2] using yes

/-- Identify the physical boundary carrying a coin. -/
def edge (k : Nat) (eligible : Links) (i : Nat) := eligible.getD (i-k) (0,0)

def marked (k : Nat) (eligible : Links) (v : State) :=
  ((ids k eligible.length).filter (fun i => v i == 0)).map (edge k eligible)

theorem marked_count (k : Nat) (eligible : Links) (v : State) :
    (marked k eligible v).length = counts (marks (ids k eligible.length)) v := by
  simp [marked,counts,marks,List.countP_eq_length_filter,List.filter_map,Function.comp_def]

theorem marked_sub (k : Nat) (eligible : Links) (v : State) : marked k eligible v ⊆ eligible := by
  intro x mx
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mx
  obtain ⟨_,cap⟩ := List.mem_range'_1.mp (List.mem_filter.mp mi).1
  have lt : i-k < eligible.length := by omega
  rw [edge,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
  exact List.getElem_mem lt

/-- A physical first-entry itinerary. It records only the boundary
crossings into new rows. Later decisions may depend on every previously
revealed row number, including the departure row. -/
inductive Follows (nextRow : Table) (v : State) : Seen → List (Nat × Nat) → Prop
  | endAt {hist : Seen} : Follows nextRow v hist []
  | step {hist : Seen} {i j : Nat} {path : List (Nat × Nat)} (e : nextRow hist = some (i,j))
      (rest : Follows nextRow v ((j,v j)::hist) path) :
      Follows nextRow v hist ((i,j)::path)

def keys (path : List (Nat × Nat)) := path.flatMap (fun x => [x.1,x.2])

variable {path : List (Nat × Nat)} {v : State} {eligible : Links} {target : Nat}

private theorem traced (steps : Follows nextRow v hist path)
    (bounds : ∀ z ∈ path, z.1 ∈ ids k eligible.length ∧ z.2 < k)
    (uniq : (keys path ++ read).Nodup)
    (openPath : ∀ z ∈ path, edge k eligible z.1 ∉ marked k eligible v)
    (found : target ∈ path.map Prod.snd) (tie : v target = u)
    (fuel : path.length ≤ n) :
    trial k eligible.length u nextRow n read hist v = true := by
  induction steps generalizing n read with
  | endAt => contradiction
  | @step hist i j path e _ ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      have bound := bounds (i,j) (.head _)
      change (i::j::(keys path ++ read)).Nodup at uniq
      obtain ⟨left,right⟩ := List.nodup_cons.mp uniq
      have clean : i ∉ read := fun m => left (.tail _ (List.mem_append_right _ m))
      have sep : j ∉ i::read := by
        intro m
        rcases List.mem_cons.mp m with rfl|m
        · exact left (.head _)
        · exact (List.nodup_cons.mp right).1 (List.mem_append_right _ m)
      have good : i ∈ ids k eligible.length ∧ j < k ∧ i ∉ read ∧ j ∉ i::read :=
        ⟨bound.1,bound.2,clean,sep⟩
      have clear : v i ≠ 0 := by
        intro eq
        exact openPath _ (.head _) (List.mem_map.mpr ⟨i,List.mem_filter.mpr
          ⟨bound.1,by simp [eq]⟩,rfl⟩)
      simp only [trial,e,if_pos good,if_neg clear]
      split
      · rfl
      rename_i miss
      have reorder : (i::j::(keys path ++ read)).Perm (keys path ++ j::i::read) :=
        (List.Perm.swap _ _ _).trans ((List.perm_append_comm_assoc
          (l₁ := [j,i]) (l₂ := keys path) (l₃ := read)))
      apply ih (fun z m => bounds z (.tail _ m)) (reorder.nodup uniq)
        (fun z m => openPath z (.tail _ m)) _ (Nat.le_of_succ_le_succ fuel)
      exact (List.mem_cons.mp found).resolve_left (fun eq => miss ((congrArg v eq.symm).trans tie))

/-- The projections from a physical route. Freshness concerns the
sequence of first entries. The entry edges must occur on the route. -/
def Enters (nextRow : Table) (k : Nat) (eligible : Links) (v : State)
    (start target : Nat) (es : Links) : Prop :=
  ∃ path : List (Nat × Nat),
    Follows nextRow v [(start,v start)] path ∧
    (∀ z ∈ path, z.1 ∈ ids k eligible.length ∧ z.2 < k) ∧
    (keys path ++ [start]).Nodup ∧
    (∀ z ∈ path, edge k eligible z.1 ∈ es) ∧ target ∈ path.map Prod.snd

theorem Enters.hits {es : Links} {start : Nat}
    (path : Enters nextRow k eligible v start target es)
    (unmarked : ∀ e ∈ es, e ∉ marked k eligible v) (tie : v target = v start) :
    Freezing.hits k eligible.length start nextRow v = true := by
  obtain ⟨xs,rule,valid,nd,edge,hit⟩ := path
  have sub (ls : List (Nat × Nat)) : (ls.map Prod.snd).Sublist (keys ls) := by
    induction ls with
    | nil => exact .slnil
    | cons x ls ih => exact List.Sublist.cons _ (.cons_cons _ ih)
  have short := (sub xs).nodup (List.nodup_append.mp nd).1
  have fit : xs.map Prod.snd ⊆ List.range k := by
    intro x m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (valid z mz).2
  have cap := Tiles.Branches.length_le short fit
  rw [List.length_map,List.length_range] at cap
  exact traced rule valid nd (fun z m => unmarked _ (edge z m)) hit tie cap

end BurntLimit.Rate.Freezing
