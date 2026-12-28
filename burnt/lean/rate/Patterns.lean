import rate.Ordered

/-!
Separated heavy bin patterns give many ordered batches with actual
packet witnesses. The prescribed order may reverse independently on
each coordinate. The pattern theorem controls each such orientation
using a grid whose side is the square of the density parameter.
-/
namespace BurntLimit.Rate
open Boxes Completions Centers.Projection Batching Tiles
open scoped Classical

variable {B a k τ : Nat}

theorem one_orientation {D κ : Nat} (rows : List Nat) (record : Nat → Tuple)
    (face : Nat → Direction) (many : 2^k*D < (support κ k τ rows record).length) :
    ∃ dir ∈ directions k, D <
      ((grid κ k).filter (hot k τ (rows.filter (agrees k face dir)) record)).length := by
  let pred := fun dir => hot k τ (rows.filter (agrees k face dir)) record
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt many
  rw [← direction_count]
  apply count_cases (fun dir t => pred dir t = true)
  · exact fun t mt => hot_direction rows record face t (List.mem_filter.mp mt).2
  intro dir m ys sub same
  have cap : ((grid κ k).filter (pred dir)).length ≤ D :=
    Nat.le_of_not_gt (fun h => no ⟨dir,m,h⟩)
  have ys' : ys.Sublist (grid κ k) := sub.trans List.filter_sublist
  have s := ys'.filter (pred dir)
  rw [List.filter_eq_self.mpr same] at s
  exact Nat.le_trans s.length_le cap

theorem arrangement {copies : Bins} {hot : Tuple → Bool} (hk : 0 < k)
    (ha : 2 ≤ a) (bp : 0 < B) (p : Ordered.Orders a (List.range k) copies)
    (many : (C k a + k*k)*B^(2*k-1) < ((grid (B^2) k).filter hot).length) :
    ∃ (js : List Nat) (v : Nat → Tuple), js.Perm (List.range k) ∧
      (∀ i < a, hot (v i) = true) ∧
      (cells js copies).Pairwise (fun c d => v c.1 c.2 < v d.1 d.2) := by
  have d : Ordered.Distinct (List.range k) ((grid (B^2) k).filter hot) := by
    refine List.Pairwise.imp_of_mem ?_ ((grid_nodup _ _).filter hot)
    intro x y mx my ne eq
    apply ne
    funext j
    by_cases h : j < k
    · exact eq j (List.mem_range.mpr h)
    · rw [(grid_coordinates (List.mem_filter.mp mx).1 j).2 (by omega),
          (grid_coordinates (List.mem_filter.mp my).1 j).2 (by omega)]
  have valid : Ordered.Inside (List.range k) ((grid (B^2) k).filter hot) (B^2) :=
    fun _ m j mj => (grid_coordinates (List.mem_filter.mp m).1 j).1 (List.mem_range.mp mj)
  obtain ⟨y,us,clean,inside,v,mem,sort⟩ := Ordered.separated ha hk bp List.nodup_range
    List.length_range p d valid many
  let le (j l : Nat) := decide (y j ≤ y l)
  have ordered := List.pairwise_mergeSort (le := le)
    (by intro i j l; simp [le]; omega) (by intro i j; simp [le]; omega) (List.range k)
  have perm := List.mergeSort_perm (List.range k) le
  refine ⟨_,v,perm,fun i hi => (List.mem_filter.mp (inside _ (mem _ hi)).1).2,?_⟩
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j mj
    exact List.pairwise_map.mpr (sort _ (perm.mem_iff.mp mj))
  · have nd := perm.symm.nodup List.nodup_range
    refine List.Pairwise.imp_of_mem ?_ (ordered.and nd)
    intro j l mj ml e c mc d md
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mc
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp md
    have q (j) (m : j ∈ (List.range k).mergeSort le) (i) (mi : i ∈ copies j) :
        v i j / B = y j := by
      have mj' := perm.mem_iff.mp m
      have hi := List.mem_range.mp ((p j mj').mem_iff.mp mi)
      exact (inside _ (mem i hi)).2 j mj'
    apply Nat.lt_of_div_lt_div (c := B)
    change v i j / B < v z l / B
    rw [q j mj i mi,q l ml z mz]
    exact Nat.lt_of_le_of_ne (of_decide_eq_true e.1) (fun u =>
      clean ⟨j,perm.mem_iff.mp mj,l,perm.mem_iff.mp ml,e.2,u⟩)

theorem ordered_choices {copies : Bins} (hk : 0 < k) (ha : 2 ≤ a) (bp : 0 < B)
    (p : Ordered.Orders a (List.range k) copies)
    (rows : List Nat) (record : Nat → Tuple) (nd : rows.Nodup)
    (many : (C k a + k*k)*B^(2*k-1) <
      ((grid (B^2) k).filter (hot k τ rows record)).length) :
    ∃ (js : List Nat) (bs : List (List Nat)), js.Perm (List.range k) ∧
      bs.Nodup ∧ bs.length = τ ^ a ∧
      ∀ ys ∈ bs, ∃ f : Nat → Nat, ys = (List.range a).map f ∧ ys.Nodup ∧
        (∀ i < a, f i ∈ rows) ∧
        ((cells js copies).map (fun c => record (f c.1) c.2)).Pairwise (· < ·) := by
  obtain ⟨js,v,perm,heavy,sorted⟩ := arrangement hk ha bp p many
  let opts i := (bucket k rows record (v i)).take τ
  have full (i) (mi : i ∈ List.range a) : (opts i).Nodup ∧ (opts i).length = τ :=
    ⟨(nd.filter _).take,List.length_take_of_le (of_decide_eq_true (heavy i (List.mem_range.mp mi)))⟩
  obtain ⟨bs,nb,lb,g⟩ := replicateChoices opts (List.range a) List.nodup_range full
  refine ⟨js,bs,perm,nb,by simpa using lb,?_⟩
  intro ys my
  obtain ⟨f,rfl,mf⟩ := g ys my
  have chosen (i) (hi : i < a) : f i ∈ bucket k rows record (v i) :=
    List.take_subset _ _ (mf i (List.mem_range.mpr hi))
  have read (c) (mc : c ∈ cells js copies) : record (f c.1) c.2 = v c.1 c.2 := by
    obtain ⟨j,mj,m⟩ := List.mem_flatMap.mp mc
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    have hj := perm.mem_iff.mp mj
    have hi := List.mem_range.mp ((p j hj).mem_iff.mp mi)
    exact eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp (chosen i hi)).2 j hj)
  have inc : (cells js copies).Pairwise
      (fun c d => record (f c.1) c.2 < record (f d.1) d.2) := by
    refine List.Pairwise.imp_of_mem ?_ sorted
    intro c d mc md lt
    rw [read c mc,read d md]
    exact lt
  refine ⟨f,rfl,?_,fun i hi => (List.mem_filter.mp (chosen _ hi)).1,List.pairwise_map.mpr inc⟩
  have m := List.mem_range.mpr hk
  have h := (List.pairwise_flatMap.mp inc).1 0 (perm.mem_iff.mpr m)
  apply ((p 0 m).map f).nodup
  refine List.pairwise_map.mpr (List.Pairwise.imp ?_ (List.pairwise_map.mp h))
  intro i j lt e
  change record (f i) 0 < record (f j) 0 at lt
  rw [e] at lt
  exact Nat.lt_irrefl _ lt

/-- The subround's quantitative support criterion. Every output list
is a list of distinct row IDs with a physical packet certificate. -/
theorem packets {π : Word}
    (hk : 0 < k) (ha : 2 ≤ a) (ht : 0 < τ)
    (out : Int → Int) (w : Nat → Word) (d : Data)
    (pieces : List Word) (src : Word) (seen : Visible pieces src)
    (rank : Nat → Nat → Nat) (face : Nat → Direction) (bin : Nat → Nat)
    (ordered : ∀ i j, bin i < bin j → i < j)
    (rows : List Nat) (nd : rows.Nodup)
    (ready : ∀ x ∈ rows, Ready k π out w d pieces rank (face x) x)
    (bp : 0 < B)
    (many : 2^k*((C k a + k*k)*B^(2*k-1)) <
      (support (B^2) k τ rows (fun x j => bin (rank x j))).length) :
    let N := (k+1)*3^(2*k)
    ∃ bs : List (List Nat), bs.Nodup ∧ bs.length = τ ^ a ∧
      ∀ ys ∈ bs, ys.length = a ∧ ys.Nodup ∧ ys ⊆ rows ∧
      ∃ q, q ≤ 2*N ∧ BandPacket k d out w src ys q := by
  have ne : rows ≠ [] := by
    intro e
    have nonempty : 0 < (support (B^2) k τ rows (fun x j => bin (rank x j))).length :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) many
    obtain ⟨r,m⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos nonempty)
    have h := (List.mem_filter.mp m).2
    have b : 2^k*τ ≤ (bucket k rows (fun x j => bin (rank x j)) r).length :=
      of_decide_eq_true h
    have p : 0 < 2^k*τ := Nat.mul_pos (Nat.pow_pos (by decide)) ht
    simp [e,bucket] at b
    omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨_,⟨q,run,e⟩,_⟩ := ready x hx
  have valid := run.perm.symm
  rw [display_names,e] at valid
  simp only [order,columns,List.length_map,List.length_reverse,List.length_range] at valid
  obtain ⟨p,hp⟩ := general_pattern valid
  obtain ⟨dir,_,lots⟩ := one_orientation rows _ face many
  obtain ⟨r,_,_,inventory,plan⟩ := p.columns_packets (List.range a)
  have presc (j : Nat) (hj : j < k) : (reading r dir j).Perm (List.range a) := by
    have cp := column_perm inventory j hj
    unfold reading
    split
    · exact cp
    · exact (List.reverse_perm _).trans cp
  obtain ⟨ord,bs,perm,nb,lb,g⟩ := ordered_choices hk ha bp
    (copies := reading r dir) (fun j m => presc _ (List.mem_range.mp m)) _
    (fun x j => bin (rank x j)) (nd.filter _) lots
  refine ⟨bs,nb,lb,?_⟩
  intro ys my
  obtain ⟨f,rfl,nd,picked,inc⟩ := g ys my
  have ok (i) (hi : i < a) : f i ∈ rows ∧ Ready k π out w d pieces rank dir (f i) := by
    obtain ⟨m,h⟩ := List.mem_filter.mp (picked i hi)
    obtain ⟨live,run,actual⟩ := ready _ m
    refine ⟨m,live,run,?_⟩
    intro j hj
    have e : face (f i) j = dir j := eq_of_beq (List.all_eq_true.mp h j (List.mem_range.mpr hj))
    rw [← e]
    exact actual j hj
  refine ⟨by simp,nd,?_,_,hp,?_⟩
  · intro x hx
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hx
    exact (ok i (List.mem_range.mp m)).1
  let data i := d (f i)
  have compat : Compatible k π (List.range a) data out (w ∘ f) := by
    intro i hi
    have h := (ok i (List.mem_range.mp hi)).2
    exact ⟨h.1,h.2.1⟩
  obtain ⟨keys,words⟩ := repack hk inventory perm dir data
  obtain ⟨vs,permute,len,bandcount,batch⟩ := plan data out (w ∘ f) compat
  refine ⟨_,vs,?_,keys.trans permute,len,by simp [bandcount],?_,?_⟩
  · rw [words]
    apply project src pieces seen _ (fun c => rank (f c.1) c.2)
    · exact List.pairwise_map.mpr ((List.pairwise_map.mp inc).imp (fun h => ordered _ _ h))
    · intro c mc
      obtain ⟨j,hj,m⟩ := List.mem_flatMap.mp mc
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
      have jlt := List.mem_range.mp (perm.mem_iff.mp hj)
      have ilt := List.mem_range.mp ((presc j jlt).mem_iff.mp hi)
      exact (ok i ilt).2.2.2 j jlt
  · rw [List.map_map]
    exact batch
  · exact rack_inventory inventory d f permute

end BurntLimit.Rate
