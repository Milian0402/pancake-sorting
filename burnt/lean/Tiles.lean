import Programs

/-!
Repeated executions with a fixed signed action on the gaps.
This is the tile-end step in Qin, Sun and Wang, Lemma 12.
A port has a column number and a reading direction. A bin stores
the copy numbers to be served from that port, in chronological order.
The proof loads bins backwards, without looking at any physical words.
-/
namespace BurntLimit.Tiles

open Centers.Projection Batching

abbrev Port := Nat × Bool
abbrev Bin := Port × List Nat
abbrev Rack := List Bin
abbrev Data := Nat → Nat → Band

def revPort (p : Port) : Port := (p.1, !p.2)
def revBin (b : Bin) : Bin := (revPort b.1, b.2)

def signed {α : Type} (inv : α → α) (f : Nat → List α) : Int → List α
  | .ofNat 0 => []
  | .ofNat (i+1) => f i
  | .negSucc i => (f i).reverse.map inv

def join {α : Type} (f : Nat → List α) : Nat → List α
  | 0 => f 0
  | i+1 => f (i+1) ++ join f i

def loads (r : Rack) := r.flatMap (fun b => b.2.map (fun i => (i,b.1.1)))

def plain (d : Data) (b : Bin) := b.2.map (fun i => (d i b.1.1).word)
def shown (d : Data) (b : Bin) :=
  if b.1.2 then plain d b else reflect (plain d b)
def view (d : Data) (r : Rack) := r.flatMap (shown d)

theorem view_append (d : Data) (r s : Rack) :
    view d (r ++ s) = view d r ++ view d s := List.flatMap_append

private theorem turn_view (d : Data) (r : Rack) :
    view d (r.reverse.map revBin) = reflect (view d r) := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    have e : shown d (revBin b) = reflect (shown d b) := by
      rcases b with ⟨⟨k,c⟩,js⟩
      cases c <;> simp [shown,revBin,revPort,plain,reflect_reflect]
    rw [List.reverse_cons,List.map_append,view_append,ih]
    simp [view, reflect,e]

private theorem view_after (d : Data) (g : Nat → Rack) (π : Word) :
    view d (π.flatMap (signed revBin g)) = π.flatMap (units (fun i => view d (g i))) := by
  induction π with
  | nil => rfl
  | cons x π ih =>
    rw [List.flatMap_cons,view_append,ih,List.flatMap_cons]
    congr 1
    cases x with
    | ofNat i => cases i <;> rfl
    | negSucc i => exact turn_view d (g i)

private theorem turn_twice (r : Rack) :
    (r.reverse.map revBin).reverse.map revBin = r := by
  have inv : revBin ∘ revBin = id := by
    funext b
    simp [revBin,revPort]
  rw [← List.map_reverse, List.reverse_reverse,List.map_map,inv,List.map_id]

/-- Pull a filled rack back through any signed gap permutation.
All unused indices are also given the requested shape. -/
theorem pull (f : Nat → List Port) (π : Word) (nd : (π.map Int.natAbs).Nodup)
    (nz : 0 ∉ π) (r : Rack)
    (eq : r.map Prod.fst = π.flatMap (signed revPort f)) :
    ∃ g : Nat → Rack, (∀ j, (g j).map Prod.fst = f j) ∧ π.flatMap (signed revBin g) = r := by
  induction π generalizing r with
  | nil =>
    have e : r = [] := by simpa using eq
    exact ⟨fun i => (f i).map (fun p => (p,[])),by simp [Function.comp_def],e.symm⟩
  | cons x π ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    simp only [List.mem_cons,not_or] at nz
    rw [List.flatMap_cons] at eq
    obtain ⟨u,v,rfl,hu,hv⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨g,good,tail⟩ := ih nd.2 nz.2 v hv
    let i := x.natAbs - 1
    let b := if x < 0 then u.reverse.map revBin else u
    let g' := fun j => if j = i then b else g j
    have old : π.flatMap (signed revBin g') = v := by
      rw [← tail,List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_inj_left.mpr
      intro y hy
      have neq : y.natAbs ≠ x.natAbs := by
        intro e
        exact nd.1 (List.mem_map.mpr ⟨y,hy,e⟩)
      have pos : x.natAbs > 0 := by omega
      cases y with
      | ofNat j =>
        cases j with
        | zero => rfl
        | succ j =>
          change j + 1 ≠ _ at neq
          simp [signed,g',show j ≠ i by unfold i; omega]
      | negSucc j =>
        change j + 1 ≠ _ at neq
        simp [signed,g',show j ≠ i by unfold i; omega]
    refine ⟨g',?_,?_⟩
    · intro j
      by_cases ji : j = i
      · subst j
        rw [show g' i = b from if_pos rfl]
        cases x with
        | ofNat j =>
          cases j with
          | zero => exact (nz.1 rfl).elim
          | succ j => simpa [i,b,signed] using hu
        | negSucc j =>
          have eq' : (u.reverse.map revBin).map Prod.fst =
              (u.map Prod.fst).reverse.map revPort := by
            simp [List.map_reverse,Function.comp_def,revBin]
          change u.map Prod.fst = (f j).reverse.map revPort at hu
          have inv : revPort ∘ revPort = id := by
            funext p
            simp [revPort]
          change (_ : List Port) = f j
          rw [show b = u.reverse.map revBin from if_pos (by omega),eq',hu,
            ← List.map_reverse,List.reverse_reverse,List.map_map,inv,List.map_id]
      · simp [g',ji,good]
    · rw [List.flatMap_cons,old]
      congr 1
      cases x with
      | ofNat j =>
        cases j with
        | zero => exact (nz.1 rfl).elim
        | succ j =>
          change g' j = u
          unfold g' b i
          rw [if_pos (show j = (Int.ofNat (j+1)).natAbs - 1 by rfl),
            if_neg (show ¬Int.ofNat (j+1) < 0 from Int.not_lt.mpr (Int.natCast_nonneg _))]
      | negSucc j =>
        change (g' j).reverse.map revBin = u
        rw [show g' j = u.reverse.map revBin by simp [g',i,b],turn_twice]

def labels (k : Nat) := (List.range' 1 (k+1)).reverse

theorem labels_succ (k : Nat) :
    labels (k+1) = (k+2) :: labels k := by
  unfold labels
  rw [List.range'_concat, List.reverse_append]
  simp; omega

/-- A fixed pattern of oriented ports, preserved when the gaps move.
Each boundary can serve its band from either incident port. -/
structure Pattern (k : Nat) (π : Word) where
  valid : (π.map Int.natAbs).Perm (labels k)
  slots : Nat → List Port
  stable : π.flatMap (signed revPort slots) = join slots k
  serves : ∀ i < k, (∃ pre, slots (i+1) = pre ++ [(i,true)]) ∨
    (∃ tail, join slots i = (i,true)::tail)

private theorem load_append (r s : Rack) :
    loads (r ++ s) = loads r ++ loads s := List.flatMap_append

private theorem load_turn (r : Rack) : (loads (r.reverse.map revBin)).Perm (loads r) := by
  unfold loads
  rw [List.flatMap_map]
  exact (List.reverse_perm r).flatMap_right _

private def copy (g : Nat → Rack) : Nat → Rack
  | 0 => []
  | i+1 => g i

private theorem load_gaps (g : Nat → Rack) (π : Word) :
    (loads (π.flatMap (signed revBin g))).Perm
      (loads ((π.map Int.natAbs).flatMap (copy g))) := by
  induction π with
  | nil => exact .nil
  | cons x π ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,load_append,load_append]
    apply List.Perm.append _ ih
    cases x with
    | ofNat i => cases i <;> exact .refl _
    | negSucc i => exact load_turn _

private theorem stock (g : Nat → Rack) (k : Nat) :
    (labels k).flatMap (copy g) = join g k := by
  induction k with
  | zero =>
    change g 0 ++ [] = g 0
    simp
  | succ k ih => rw [labels_succ,List.flatMap_cons,ih]; rfl

variable {k : Nat} {π : Word}

/-- Undo a gap move on all columns at once, with exact inventory. -/
theorem Pattern.restore (p : Pattern k π) (r : Rack)
    (shape : r.map Prod.fst = join p.slots k) :
    ∃ g : Nat → Rack, (∀ j, (g j).map Prod.fst = p.slots j) ∧
      (loads (join g k)).Perm (loads r) ∧
      ∀ d : Data, π.flatMap (units (fun i => view d (g i))) = view d r := by
  have nd := p.valid.symm.nodup ((List.reverse_perm _).symm.nodup (List.nodup_range' 1))
  have nz : 0 ∉ π := by
    intro m
    have mem := p.valid.mem_iff.mp (List.mem_map_of_mem m)
    simp [labels,List.mem_range'] at mem
    omega
  obtain ⟨g,good,move⟩ := pull p.slots π nd nz r (shape.trans p.stable.symm)
  refine ⟨g,good,?_,fun d => by rw [← view_after,move]⟩
  have perm := (p.valid.flatMap_right (copy g)).flatMap_right
    (fun b => b.2.map (fun i => (i,b.1.1)))
  rw [stock] at perm
  rw [← move]
  exact ((load_gaps g π).trans perm).symm

/-- Restock a band at the selected boundary. The bin identities stay
fixed, even when both neighbors have empty payloads. -/
private theorem serve (l r : Rack) (i j : Nat)
    (openPort : (∃ pre, l.map Prod.fst = pre ++ [(j,true)]) ∨
      (∃ tail, r.map Prod.fst = (j,true)::tail)) :
    ∃ full : Rack, full.map Prod.fst = l.map Prod.fst ++ r.map Prod.fst ∧
      (loads full).Perm ((i,j)::(loads l ++ loads r)) ∧
      ∀ d : Data, view d full = view d l ++ (d i j).word :: view d r := by
  rcases openPort with ⟨pre,h⟩ | ⟨tail,h⟩
  · obtain ⟨s,t,rfl,_,e⟩ := List.map_eq_append_iff.mp h
    obtain ⟨⟨a,is⟩,rfl,eq⟩ := List.map_eq_singleton_iff.mp e
    change a = _ at eq
    subst a
    refine ⟨s ++ [((j,true),is ++ [i])] ++ r,by simp,?_,?_⟩
    · simp only [load_append, List.append_assoc]
      have t := List.perm_middle (a := (i,j))
        (l₁ := loads s ++ is.map (fun x => (x,j))) (l₂ := loads r)
      simpa [loads] using t
    · intro d
      simp [view,shown,plain]
  · cases r with
    | nil => contradiction
    | cons b r =>
      rcases b with ⟨a,is⟩
      have eq : a = (j,true) := (List.cons.inj h).1
      subst a
      refine ⟨l ++ ((j,true),i::is) :: r,by simp,?_,?_⟩
      · rw [load_append]
        exact List.perm_middle
      · intro d
        simp [view,shown,plain]

def columns (k : Nat) := (List.range k).reverse

def order (d : Data) (i k : Nat) := (columns k).map (d i)
def demands (i k : Nat) := (columns k).map (fun j => (i,j))

private theorem step_columns (k : Nat) : columns (k+1) = k :: columns k := by
  simp [columns,List.range_succ]

private theorem shape_join (f : Nat → List Port) (g : Nat → Rack)
    (same : ∀ i, (g i).map Prod.fst = f i) (k : Nat) :
    (join g k).map Prod.fst = join f k := by
  induction k with
  | zero => exact same _
  | succ k ih => rw [join,List.map_append,ih,same,join]

/-- Insert all k working bands, preserving the ordered port pattern. -/
private theorem reload (f : Nat → List Port) (g : Nat → Rack)
    (same : ∀ i, (g i).map Prod.fst = f i)
    (i k : Nat) (ports : ∀ j < k, (∃ pre, f (j+1) = pre ++ [(j,true)]) ∨
      (∃ tail, join f j = (j,true)::tail)) :
    ∃ full : Rack, full.map Prod.fst = join f k ∧
      (loads full).Perm (demands i k ++ loads (join g k)) ∧
      ∀ d : Data, view d full = layout (fun j => view d (g j)) (order d i k) := by
  induction k with
  | zero => exact ⟨g 0,same _,.refl _,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨r,s,perm,lay⟩ := ih (fun j hj => ports j (by omega))
    obtain ⟨full,a,b,c⟩ := serve (g (k+1)) r i k (by rw [same,s]; exact ports k (by omega))
    refine ⟨full,by rw [a,same,s,join],?_,?_⟩
    · have h : demands i (k+1) = (i,k)::demands i k := by simp [demands,step_columns]
      rw [h,join,load_append,List.cons_append]
      exact b.trans (.cons _ (((List.Perm.refl _).append perm).trans
        (List.perm_append_comm_assoc _ _ _)))
    · intro d
      rw [c,lay,order,order,step_columns,List.map_cons,layout]
      have len : ((columns k).map (d i)).length = k := by simp [columns]
      rw [len]

/-- All copies have the same signed gap action. The words inside
their bands, and even the visit names, may vary from copy to copy. -/
def Compatible (k : Nat) (π : Word) (ids : List Nat) (d : Data)
    (out : Int → Int) (w : Nat → Word) : Prop :=
  ∀ i ∈ ids, w i ≠ [] ∧ ∃ q, Run out (w i) (display (order d i k)) q ∧ gaps q = π

private theorem load_empty (ps : List Port) :
    loads (ps.map (fun p => (p,[]))) = [] := by
  induction ps <;> simp_all [loads]

/-- Copy numbers and the port pattern determine the entire loading.
In particular, the prescription precedes the choice of actual bands. -/
theorem Pattern.fill (p : Pattern k π) (ids : List Nat) :
    ∃ r : Rack, r.map Prod.fst = join p.slots k ∧
      (loads r).Perm (ids.flatMap (fun i => demands i k)) ∧
      ∀ d out w, Compatible k π ids d out w → Batch out (view d r) (ids.map w) := by
  induction ids with
  | nil =>
    refine ⟨(join p.slots k).map (fun p => (p,[])),by simp [Function.comp_def],
      by rw [load_empty]; exact .nil,fun _ _ _ _ => .done⟩
  | cons i ids ih =>
    obtain ⟨r,shape,inventory,play⟩ := ih
    obtain ⟨g,same,perm,moved⟩ := p.restore r shape
    obtain ⟨s,a,b,c⟩ := reload p.slots g same i k p.serves
    refine ⟨s,a,b.trans ((perm.trans inventory).append_left _),?_⟩
    intro d out w compat
    obtain ⟨ne,q,run,pq⟩ := compat i (.head _)
    have rest := play d out w (fun j hj => compat j (.tail _ hj))
    rw [c,List.map_cons]
    apply Batch.next ne run
    rw [pq,moved]
    exact rest

private theorem plain_key (d : Data) (b : Bin) : key (plain d b) = key (shown d b) := by
  unfold shown
  split
  · rfl
  · unfold key
    rw [reflect_reflect]
    split <;> split
    · exact List.le_antisymm (by assumption) (by assumption)
    · rfl
    · rfl
    · rcases List.le_total (plain d b) (reflect (plain d b)) with h | h <;> contradiction

def contents (d : Data) (r : Rack) := r.map (plain d)

private theorem count_bands (d : Data) (s : Rack) :
    (view d s).length = (loads s).length := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [view,loads,List.flatMap_cons,List.flatMap_cons,List.length_append,
      List.length_append,← view,← loads,ih]
    simp [shown,plain,reflect]
    split <;> simp

private theorem count_demands (ids : List Nat) (k : Nat) :
    (ids.flatMap (fun i => demands i k)).length = ids.length*k := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp [demands,columns]

/-- Expose the prepared packets as well as their signed identities.
Each copy contributes precisely k bands to the preparation. -/
theorem Pattern.columns_packets (p : Pattern k π) (ids : List Nat) :
    ∃ r : Rack, r.length = (join p.slots k).length ∧
      r.Pairwise (fun a b => a.1.1 ≤ b.1.1) ∧
      (loads r).Perm (ids.flatMap (fun i => demands i k)) ∧
      ∀ d out w, Compatible k π ids d out w →
      ∃ vs : List (List Word), ((contents d r).map key).Perm (vs.map key) ∧
        vs.length = (join p.slots k).length ∧ vs.flatten.length = ids.length*k ∧
        Batch out vs.flatten (ids.map w) := by
  obtain ⟨s,shape,inventory,ready⟩ := p.fill ids
  let le := fun a b : Bin => decide (a.1.1 ≤ b.1.1)
  have grouped := List.pairwise_mergeSort (le := le)
    (by intro a b c; simp [le]; omega) (by intro a b; simp [le]; omega) s
  have perm := List.mergeSort_perm s le
  have len : s.length = (join p.slots k).length := by
    simpa using congrArg List.length shape
  refine ⟨s.mergeSort le,perm.length_eq.trans len,by simpa [le] using grouped,
    (perm.flatMap_right _).trans inventory,?_⟩
  intro d out w works
  have keys : ((contents d (s.mergeSort le)).map key).Perm ((s.map (shown d)).map key) := by
    unfold contents
    rw [List.map_map,List.map_map,show key ∘ plain d = key ∘ shown d from funext (plain_key d)]
    exact perm.map _
  refine ⟨s.map (shown d),keys,by rw [List.length_map,len],?_,ready d out w works⟩
  change (view d s).length = _
  rw [count_bands,inventory.length_eq,count_demands]

/-- From the column order (or any signed reorder of its packets), there
is a Program with a preparation budget independent of the copy count. -/
theorem Pattern.columns_plan (p : Pattern k π) (ids : List Nat) :
    ∃ r : Rack, r.length = (join p.slots k).length ∧
      r.Pairwise (fun a b => a.1.1 ≤ b.1.1) ∧
      (loads r).Perm (ids.flatMap (fun i => demands i k)) ∧
      ∀ d out w, Compatible k π ids d out w →
      ∀ us : List (List Word), (us.map key).Perm ((contents d r).map key) →
        Program us.flatten (ids.map w).flatten.length (join p.slots k).length
          ((ids.map w).flatMap (openings out)) ((ids.map w).flatMap (internal out)) := by
  obtain ⟨r,len,grouped,inventory,plan⟩ := p.columns_packets ids
  refine ⟨r,len,grouped,inventory,?_⟩
  intro d out w works us order
  obtain ⟨vs,keys,size,_,batch⟩ := plan d out w works
  have prog := Program.pack (order.trans keys) (Program.ofBatch batch)
  rw [Nat.add_zero,size] at prog
  exact prog

end BurntLimit.Tiles
