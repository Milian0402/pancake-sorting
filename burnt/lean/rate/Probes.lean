import rate.DisjointWalks

/-!
Derive the adaptive first-entry queries from a local successor rule.
An item belongs to at most one row. The exit along a specified signed
slot depends only on the current subround and that row's own subround.
Absent edges need no rule. Consequently a deletion elsewhere cannot
disturb any query along a path that still survives.
-/
namespace BurntLimit.Rate.Freezing
open Clocks Scan
open scoped Classical

abbrev Slot := Nat × Bool

structure Signals where
  owner : Nat → Option Nat
  reply : Nat → Slot → Option Nat → Option (Slot × Nat)

variable {n h k r L t : Nat} {D : Data h L k r} {v : State} {S : Signals}
    {hist : Seen} {x y z : Nat} {xs : List Nat} {u w : Slot}

namespace Signals
variable (S : Signals)

def Known (hist : Seen) (a : Slot) := ∀ j, S.owner a.1 = some j → j ∈ hist.map Prod.fst

def follow (t : Nat) (hist : Seen) (u : Slot) :=
  S.reply t u ((S.owner u.1).bind (fun j => hist.lookup j))

/-- Skip as many known pieces as necessary before the first new row.
Only nonanticipating data occur here. There is no state argument. -/
inductive First (t : Nat) (hist : Seen) : Slot → Nat × Nat → Prop
  | enter {a b : Slot} {i j : Nat} (step : S.follow t hist a = some (b,i))
      (owns : S.owner b.1 = some j) (fresh : j ∉ hist.map Prod.fst) :
      First t hist a (i,j)
  | pass {a b : Slot} {i : Nat} {entry : Nat × Nat}
      (step : S.follow t hist a = some (b,i)) (known : S.Known hist b)
      (rest : First t hist b entry) : First t hist a entry

variable {S}

theorem First.determined {a b : Nat × Nat}
    (m : S.First t hist u a) (p : S.First t hist u b) : a = b := by
  induction m with
  | enter e seen fresh =>
    cases p with
    | enter q h _ =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans q))
      rw [Option.some.inj (seen.symm.trans h)]
    | pass q know _ =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans q))
      exact False.elim (fresh (know _ seen))
  | pass e know _ ih =>
    cases p with
    | enter q h fresh =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans q))
      exact False.elim (fresh (know _ h))
    | pass q _ rest =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans q))
      exact ih rest

def port (s : Departure) : Slot := (s.1.item,s.2)

noncomputable def query (S : Signals) (s : Departure) : Table := fun hist =>
  let t := (hist.lookup s.1.row).getD 0
  if e : ∃ p, S.First t hist (port s) p then some e.choose else none

structure Read (k : Nat) (v : State) (hist : Seen) : Prop where
  small : ∀ j ∈ hist.map Prod.fst, j < k
  agrees : ∀ j ∈ hist.map Prod.fst, hist.lookup j = some (v j)
  unique : (hist.map Prod.fst).Nodup

theorem Read.extend (a : Read k v hist) (small : x < k) (fresh : x ∉ hist.map Prod.fst) :
    Read k v ((x,v x)::hist) := by
  constructor
  · intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact small
    · exact a.small _ m
  · intro j m
    rcases List.mem_cons.mp m with rfl|m
    · simp
    · have off : j ≠ x := fun e => fresh (e ▸ m)
      rw [List.lookup_cons,beq_eq_false_iff_ne.mpr off]
      exact a.agrees _ m
  · exact List.nodup_cons.mpr ⟨fresh,a.unique⟩

theorem First.query_eq {s : Departure} {entry : Nat × Nat}
    (p : S.First (v s.1.row) hist (port s) entry)
    (a : Read k v hist) (seen : s.1.row ∈ hist.map Prod.fst) :
    S.query s hist = some entry := by
  have yes : ∃ e, S.First (v s.1.row) hist (port s) e := ⟨_,p⟩
  simp only [query,a.agrees _ seen,Option.getD_some,dif_pos yes]
  exact congrArg some (yes.choose_spec.determined p)

theorem measured (a : Read k v hist) (known : S.Known hist u) :
    S.follow t hist u = S.reply t u ((S.owner u.1).map v) := by
  unfold follow
  cases e : S.owner u.1 with
  | none => rfl
  | some j => rw [Option.bind_some,a.agrees j (known _ e)]; rfl

end Signals

/-- A directed presentation of the provisional graph. For a real
step the component number stays fixed and its position increases.
A good link, when traversed into a new row, carries its marking coin.
All other requirements concern one item or one step at a time. -/
structure Road (n : Nat) (D : Data h L k r) (S : Signals) (v : State) (t : Nat) where
  graph : Track
  side : Nat → Bool
  labels : Nat → Links
  piece : Nat → Nat
  rank : Nat → Nat
  position : ∀ i j, graph.step i j → i ∈ List.range' 1 n
  edge : ∀ i j, graph.step i j → D.ground.Route i j 1 (labels i)
  free : ∀ i, ∀ e ∈ labels i, D.unmarked v e
  single : ∀ i, (labels i).Nodup
  unique : ∀ i j, ∀ e ∈ labels i, e ∈ labels j → i = j
  real : ∀ i j, graph.step i j → labels i = [] → piece i = piece j ∧ rank i < rank j
  owner : ∀ a ∈ D.bands, S.owner a.item = some a.row
  bounded : ∀ i j, S.owner i = some j → j < k
  apart : ∀ a ∈ D.bands, ∀ b ∈ D.bands, v a.row = t → v b.row = t →
    piece a.item = piece b.item → a = b
  localStep : ∀ i j, graph.step i j → ∃ q,
    S.reply t (i,side i) ((S.owner i).map v) = some ((j,side j),q) ∧
    ∀ a, S.owner j = some a → S.owner i ≠ some a →
      q ∈ ids k D.eligible.length ∧ Freezing.edge k D.eligible q ∈ labels i

namespace Road
open Signals
variable (M : Road n D S v t) {s : Departure} {goal : Nat} {stop : Nat → Prop}

def atItem (i : Nat) : Slot := (i,M.side i)

theorem simple (nd : xs.Nodup) : (xs.flatMap M.labels).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons i xs ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨M.single _,ih tail,?_⟩
    rintro e m f h rfl
    obtain ⟨j,mj,mf⟩ := List.mem_flatMap.mp h
    exact no ((M.unique i j _ m mf).symm ▸ mj)

theorem real_path (path : M.graph.Walk stop x xs y) (empty : xs.flatMap M.labels = [])
    (ne : xs ≠ []) : M.piece x = M.piece y ∧ M.rank x < M.rank y := by
  induction path with
  | halt => contradiction
  | @next a b c l e rest _ ih =>
    obtain ⟨nil,more⟩ := List.append_eq_nil_iff.mp empty
    have link := M.real _ _ e nil
    by_cases q : l = []
    · subst l; cases rest; exact link
    obtain ⟨u,w⟩ := ih more q
    exact ⟨link.1.trans u,Nat.lt_trans link.2 w⟩

theorem walk (path : M.graph.Walk stop x xs y) :
    Trail D.ground x y xs (xs.flatMap M.labels) := by
  induction path with
  | halt => exact .stop _
  | next e _ _ ih => exact .next (M.edge _ _ e) ih

/-- The already traversed prefix can be replayed after observing more
rows. This invariant lets each new query start at the original mark. -/
def Prefix (s : Departure) (hist : Seen) (x : Nat) :=
  ∀ log : Seen, Read k v log → hist.map Prod.fst ⊆ log.map Prod.fst →
    ∀ entry, S.First t log (M.atItem x) entry → S.First t log (port s) entry

private theorem extend (p : M.Prefix s hist x) (known : S.Known hist (M.atItem x))
    {q : Nat}
    (ans : S.reply t (M.atItem x) ((S.owner x).map v) = some (M.atItem y,q))
    {next : Seen} (sub : hist.map Prod.fst ⊆ next.map Prod.fst)
    (live : S.Known next (M.atItem y)) : M.Prefix s next y := by
  intro log good longer e hit
  apply p _ good (sub.trans longer) _
  have seen : S.Known log (M.atItem x) := fun j h => longer (sub (known j h))
  exact .pass (by rw [measured good seen]; exact ans) (fun j h => longer (live j h)) hit

private theorem prepend_keys {a b : Nat} {tail : List (Nat × Nat)}
    (coin : a ∈ ids k D.eligible.length)
    (read : Read k v hist)
    (bounds : ∀ z ∈ tail, z.1 ∈ ids k D.eligible.length ∧ z.2 < k)
    (disjoint : ∀ z ∈ tail, z.1 ≠ a)
    (ok : (keys tail ++ b::hist.map Prod.fst).Nodup) (lt : b < k) :
    (keys ((a,b)::tail) ++ hist.map Prod.fst).Nodup := by
  have above := (List.mem_range'_1.mp coin).1
  have move : (b::(keys tail ++ hist.map Prod.fst)).Nodup :=
    List.perm_middle.nodup ok
  apply List.nodup_cons.mpr
  refine ⟨?_,move⟩
  intro m
  rcases List.mem_cons.mp m with e|m
  · omega
  rcases List.mem_append.mp m with u|u
  · obtain ⟨z,mz,h⟩ := List.mem_flatMap.mp u
    rcases List.mem_cons.mp h with e|e
    · exact disjoint _ mz e.symm
    · have eq := List.mem_singleton.mp e
      have := (bounds z mz).2
      omega
  · exact Nat.not_lt_of_ge above (read.small _ u)

private theorem replay (path : M.graph.Walk stop x xs y) (nd : xs.Nodup)
    (dest : S.owner y = some goal) (whenAt : v s.1.row = t)
    (log : Read k v hist) (start : s.1.row ∈ hist.map Prod.fst)
    (unknown : goal ∉ hist.map Prod.fst) (known : S.Known hist (M.atItem x))
    (prefixSeen : M.Prefix s hist x) :
    ∃ path : List (Nat × Nat),
      Follows (S.query s) v hist path ∧
      (∀ j ∈ path, j.1 ∈ ids k D.eligible.length ∧ j.2 < k) ∧
      (keys path ++ hist.map Prod.fst).Nodup ∧
      (∀ j ∈ path, Freezing.edge k D.eligible j.1 ∈ xs.flatMap M.labels) ∧
      goal ∈ path.map Prod.snd := by
  induction path generalizing hist with
  | halt => exact False.elim (unknown (known _ dest))
  | @next a b c l e _ _ ih =>
    obtain ⟨q,ans,arrive⟩ := M.localStep _ _ e
    have nd' := (List.nodup_cons.mp nd).2
    by_cases old : S.Known hist (M.atItem b)
    · obtain ⟨path,p,valid,clean,links,hit⟩ := ih nd' dest log start unknown old
        (M.extend prefixSeen known (q := q) ans (List.Subset.refl _) old)
      exact ⟨path,p,valid,clean,fun j m => List.mem_append_right _ (links j m),hit⟩
    obtain ⟨j,no⟩ := Classical.not_forall.mp old
    obtain ⟨own,new⟩ := Classical.not_imp.mp no
    have lt := M.bounded b j own
    have entering := arrive j own (fun eq => new (known _ eq))
    have step : S.follow t hist (M.atItem a) = some (M.atItem b,q) := by
      rw [measured log known]
      exact ans
    have next := prefixSeen hist log (List.Subset.refl _) (q,j) (.enter step own new)
    rw [← whenAt] at next
    have query := next.query_eq log start
    have head : (q,j).1 ∈ ids k D.eligible.length ∧ (q,j).2 < k := ⟨entering.1,lt⟩
    have fresh := log.extend lt new
    by_cases done : j = goal
    · refine ⟨[(q,j)],.step query .endAt,?_,
        prepend_keys (tail := []) entering.1 log (by simp) (by simp) fresh.unique lt,?_,?_⟩
      · intro z m
        rw [List.mem_singleton.mp m]
        exact head
      · intro z m
        rw [List.mem_singleton.mp m]
        exact List.mem_append_left _ entering.2
      · simp [done]
    have more : hist.map Prod.fst ⊆ ((j,v j)::hist).map Prod.fst :=
      fun _ m => .tail _ m
    have ready : S.Known ((j,v j)::hist) (M.atItem b) :=
      fun z eq => List.mem_cons.mpr (.inl (Option.some.inj (eq.symm.trans own)))
    have left : goal ∉ ((j,v j)::hist).map Prod.fst :=
      fun m => unknown ((List.mem_cons.mp m).resolve_left (Ne.symm done))
    obtain ⟨path,p,valid,clean,links,hit⟩ := ih nd' dest fresh (more start) left ready
      (M.extend prefixSeen known (q := q) ans more ready)
    have unique : ∀ z ∈ path, z.1 ≠ q := by
      intro z m eq
      have d := M.simple nd
      rw [List.flatMap_cons,List.nodup_append] at d
      exact d.2.2 _ entering.2 _ (links z m) (by rw [eq])
    refine ⟨(q,j)::path,.step query p,?_,
      prepend_keys entering.1 log valid unique clean lt,?_,.tail _ hit⟩
    · intro z m
      exact (List.mem_cons.mp m).elim (fun eq => eq.symm ▸ head) (valid z)
    · intro z m
      rcases List.mem_cons.mp m with rfl|u
      · exact List.mem_append_left _ entering.2
      · exact List.mem_append_right _ (links z u)

theorem entries {a b : Band} (left : a ∈ D.bands) (right : b ∈ D.bands)
    (time : v a.row = t) (diff : a.row ≠ b.row)
    (path : M.graph.Walk stop a.item xs b.item) (nd : xs.Nodup) :
    Enters (S.query (a,M.side a.item)) k D.eligible v a.row b.row (xs.flatMap M.labels) := by
  have start : Read k v [(a.row,v a.row)] := by
    refine ⟨?_,?_,by simp⟩
    · intro j m
      rw [List.mem_singleton.mp m]
      exact D.index _ left
    · intro j m
      rw [List.mem_singleton.mp m]
      simp
  exact M.replay (s := (a,M.side a.item)) path nd (M.owner _ right) time start (.head _)
    (by simpa using Ne.symm diff)
    (fun j e => List.mem_singleton.mpr (Option.some.inj (e.symm.trans (M.owner a left))))
    (fun _ _ _ _ e => e)

end Road
end BurntLimit.Rate.Freezing
