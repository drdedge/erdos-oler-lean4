import HighDefect

/-! Local vertex links for the large-excess cases of §7. -/

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} (H : L.Tight)

def neighbors (M : Mesh V T I W) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (M.Adj v)

omit [DecidableEq V] [Fintype T] [Fintype I] [Fintype W] in
theorem mem_neighbors {v u : V} : u ∈ neighbors M v ↔ M.Adj v u := by
  classical
  simp [neighbors]

#print axioms mem_neighbors

include H

theorem link_card (v : V) :
    (v ∈ Set.range M.w → ((neighbors M v).card : ℤ) ≤ L.defect v + 4) ∧
    (v ∉ Set.range M.w → ((neighbors M v).card : ℤ) = L.defect v + 6) := by
  classical
  let C := Finset.univ.filter (fun c => M.p c = v)
  let Y := C.image M.dst
  have hc : Y.card = C.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj eq
    exact L.corner_unique H ((Finset.mem_filter.mp hi).2.trans
      (Finset.mem_filter.mp hj).2.symm) eq
  have hi (u : V) (hu : M.Adj v u) : u ∈ Y ∨ ∃ i, v = M.w i ∧ u = M.w (M.s i) := by
    rcases M.incoming_or_link hu with ⟨c,hp,hd⟩|h
    · exact .inl (Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,hd⟩)
    · exact .inr h
  change (_ → _ ≤ (C.card:ℤ) - L.t v + 4) ∧ (_ → _ = (C.card:ℤ) - L.t v + 6)
  constructor
  · rintro ⟨i,hi'⟩
    have hs : neighbors M v ⊆ insert (M.w (M.s i)) Y := by
      intro u hu
      rcases hi u (mem_neighbors.mp hu) with h|⟨j,hv,hw⟩
      · exact Finset.mem_insert_of_mem h
      · have hj := M.distinct (hv.symm.trans hi'.symm)
        rw [hj] at hw
        exact Finset.mem_insert.mpr (.inl hw)
    have ht := L.boundary i
    rw [hi'] at ht
    have hm := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
    omega
  · intro hv
    have he : neighbors M v = Y := by
      ext u
      rw [mem_neighbors]
      constructor
      · intro hu
        rcases hi u hu with h|⟨i,hi',_⟩
        · exact h
        · exact (hv ⟨i,hi'.symm⟩).elim
      · intro h
        obtain ⟨c,hc',rfl⟩ := Finset.mem_image.mp h
        rw [← (Finset.mem_filter.mp hc').2]
        exact M.adj_dst c
    rw [he,hc,L.inner v hv]
    omega

#print axioms link_card

theorem negative_card {v : V} (hv : L.defect v < 0) : (neighbors M v).card ≤ 5 := by
  rcases link_card H v with ⟨h,k⟩
  by_cases w : v ∈ Set.range M.w
  · specialize h w
    omega
  · specialize k w
    omega

#print axioms negative_card

theorem src_unique {c d : T × Fin 3} (hp : M.p c = M.p d) (hs : M.src c = M.src d) :
    c = d := by
  have he := L.directed_unique H ((M.rotate_two c).2.1.trans
    (hp.trans (M.rotate_two d).2.1.symm)) ((M.rotate_two c).2.2.trans
    (hs.trans (M.rotate_two d).2.2.symm))
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext h₁ (add_right_cancel h₂)

#print axioms src_unique

/-- After a cut at any omitted neighbor the oriented corners of the link
are strictly increasing in the lifted argument. -/
theorem link_order {v w : V} (hw : M.Adj v w) {c : T × Fin 3}
    (hp : M.p c = v) (hne : M.dst c ≠ w) :
    M.ray v w (M.src c) < M.ray v w (M.dst c) := by
  have hz := L.jump_zero H hw hp hne
  unfold Mesh.jump at hz
  linarith only [hz,(M.angle_bound c).1]

#print axioms link_order

theorem link_entry {v : V} (hv : v ∉ Set.range M.w) {X : Finset V}
    (hX : X.Nonempty) (hs : X ⊂ neighbors M v) :
    ∃ c, M.p c = v ∧ M.src c ∉ X ∧ M.dst c ∈ X := by
  obtain ⟨w,hw,hn⟩ := Finset.exists_of_ssubset hs
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image X (M.ray v w) hX
  rcases M.incoming_or_link (mem_neighbors.mp (hs.1 hu)) with ⟨c,hc,hd⟩|⟨i,hi,_⟩
  · refine ⟨c,hc,?_,hd.symm ▸ hu⟩
    intro h
    have hlt := link_order H (mem_neighbors.mp hw) hc (by grind)
    rw [hd] at hlt
    exact hlt.not_ge (hmin _ h)
  · exact (hv ⟨i,hi.symm⟩).elim

#print axioms link_entry

/-- Removing at most one vertex from an interior link keeps it connected. -/
theorem link_joint {v : V} (hv : v ∉ Set.range M.w) {X Y : Finset V}
    (hx : X.Nonempty) (hy : Y.Nonempty) (hxy : Disjoint X Y)
    (hs : X ∪ Y ⊆ neighbors M v)
    (hc : (neighbors M v).card ≤ (X ∪ Y).card + 1) :
    ∃ a ∈ X, ∃ b ∈ Y, M.Adj a b := by
  have hx' : X ⊂ neighbors M v := by
    obtain ⟨y,hy⟩ := hy
    exact ⟨Finset.subset_union_left.trans hs,fun h =>
      Finset.disjoint_left.mp hxy (h (hs (Finset.mem_union_right _ hy))) hy⟩
  have hy' : Y ⊂ neighbors M v := by
    obtain ⟨x,hx⟩ := hx
    exact ⟨Finset.subset_union_right.trans hs,fun h =>
      Finset.disjoint_left.mp hxy hx (h (hs (Finset.mem_union_left _ hx)))⟩
  obtain ⟨c,hc',h₁,h₂⟩ := link_entry H hv hx hx'
  obtain ⟨d,hd',k₁,k₂⟩ := link_entry H hv hy hy'
  by_cases h : M.src c ∈ Y
  · exact ⟨_,h₂,_,h,M.adj_symm (M.adj_side c)⟩
  by_cases k : M.src d ∈ X
  · exact ⟨_,k,_,k₂,M.adj_side d⟩
  have hsmall : (neighbors M v \ (X ∪ Y)).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hs]
    omega
  have hmem : M.src c ∈ neighbors M v \ (X ∪ Y) := by
    exact Finset.mem_sdiff.mpr ⟨mem_neighbors.mpr (hc' ▸ M.adj_src c),
      fun t => (Finset.mem_union.mp t).elim h₁ h⟩
  have kmem : M.src d ∈ neighbors M v \ (X ∪ Y) := by
    exact Finset.mem_sdiff.mpr ⟨mem_neighbors.mpr (hd' ▸ M.adj_src d),
      fun t => (Finset.mem_union.mp t).elim k k₁⟩
  have he := src_unique H (hc'.trans hd'.symm) (Finset.card_le_one.mp hsmall _ hmem _ kmem)
  subst d
  exact (Finset.disjoint_left.mp hxy h₂ k₂).elim

#print axioms link_joint

/-- A boundary link has no corner ending in its outgoing wall ray. -/
theorem wall_cut (i : W) {c : T × Fin 3} (hp : M.p c = M.w i) :
    M.dst c ≠ M.w (M.s i) := by
  intro hd
  have hx := M.adj_dist (show M.Adj (M.w i) (M.w (M.s i)) from
    ⟨M.link i,.inl ⟨M.src_link i,M.dst_link i⟩⟩)
  have hk := Finset.single_le_sum
    (s := Finset.univ.filter (fun c => M.p c = M.w i))
    (f := M.jump (M.w i) (M.w (M.s i)))
    (fun j h => M.jump_nonneg hx (Finset.mem_filter.mp h).2)
    (a := c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
  rw [Walls.jump_at_wall,M.ray_at hx] at hk
  linarith only [hk,M.jump_cut hx hp hd,L.angle_wall H i,
    (M.ray_bounds (M.w i) (M.w (M.s i)) (M.w (M.s.symm i))).1]

#print axioms wall_cut

/-- Any proper subset of an interior link, or any subset of a boundary
link, has a vertex with at most one neighbor in the subset. -/
theorem link_leaf {v : V} {X : Finset V} (hX : X.Nonempty) (hs : X ⊆ neighbors M v)
    (hsize : (X.card : ℤ) < L.defect v + 6) :
    ∃ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, M.Adj a b → M.Adj a c → b = c := by
  have cut : ∃ w, M.Adj v w ∧ ∀ c, M.p c = v → M.dst c ∈ X → M.dst c ≠ w := by
    by_cases hv : v ∈ Set.range M.w
    · obtain ⟨i,rfl⟩ := hv
      exact ⟨_,⟨M.link i,.inl ⟨M.src_link i,M.dst_link i⟩⟩,fun _ h _ => wall_cut H i h⟩
    have hh := (link_card H v).2 hv
    have ht : X ⊂ neighbors M v := ⟨hs,fun h => by have := Finset.card_le_card h; omega⟩
    obtain ⟨w,hw,hn⟩ := Finset.exists_of_ssubset ht
    exact ⟨_,mem_neighbors.mp hw,fun _ _ h e => hn (e ▸ h)⟩
  obtain ⟨w,hw,hn⟩ := cut
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image X (M.ray v w) hX
  have hstart (b : V) (hb : b ∈ X) (he : M.Adj a b) :
      ∃ c, M.p c = v ∧ M.src c = a ∧ M.dst c = b := by
    obtain ⟨c,hc,h|⟨h₁,h₂⟩⟩ := L.triangle_facial H (mem_neighbors.mp (hs ha)) he
      (M.adj_symm (mem_neighbors.mp (hs hb)))
    · exact ⟨c,hc,h⟩
    have hlt := link_order H hw hc (hn c hc (h₂.symm ▸ ha))
    rw [h₁,h₂] at hlt
    exact (hlt.not_ge (hmin b hb)).elim
  refine ⟨a,ha,?_⟩
  intro b hb c hc h₁ h₂
  obtain ⟨i,hi,hsi,hdi⟩ := hstart b hb h₁
  obtain ⟨j,hj,hsj,hdj⟩ := hstart c hc h₂
  have he := src_unique H (hi.trans hj.symm) (hsi.trans hsj.symm)
  exact hdi.symm.trans ((congrArg M.dst he).trans hdj)

#print axioms link_leaf

/-- Two disjoint pairs of neighbors of a degree-five site have a
cross edge. In particular two disjoint matched edges are consecutive. -/
theorem four_cross {v a b c d : V} (hv : L.defect v = -1)
    (ha : M.Adj v a) (hb : M.Adj v b) (hc : M.Adj v c) (hd : M.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    M.Adj a c ∨ M.Adj a d ∨ M.Adj b c ∨ M.Adj b d := by
  let X : Finset V := {a,b}
  let Y : Finset V := {c,d}
  have hxy : Disjoint X Y := by simp [X,Y,hac.symm,had.symm,hbc.symm,hbd.symm]
  have he : (X ∪ Y).card = 4 := by
    rw [Finset.card_union_of_disjoint hxy]
    simp [X,Y,hab,hcd]
  have hs : X ∪ Y ⊆ neighbors M v := by
    intro x hx
    simp only [X,Y,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hx
    rw [mem_neighbors]
    grind
  have hi : v ∉ Set.range M.w := by
    intro h
    have := (link_card H v).1 h
    have := Finset.card_le_card hs
    omega
  have hh := (link_card H v).2 hi
  obtain ⟨x,hx,y,hy,h⟩ := link_joint H hi (by simp [X] : X.Nonempty)
    (by simp [Y] : Y.Nonempty) hxy hs (by omega)
  simp only [X,Y,Finset.mem_insert,Finset.mem_singleton] at hx hy
  grind

#print axioms four_cross

/-- The four corners of a square cannot all see a site of defect at
least minus one. This applies equally to degree-five sites and to a
positive site shared by two overlapping intervals in a six-cycle. -/
theorem no_square_link {v a b c d : V} (hv : -1 ≤ L.defect v)
    (ha : M.Adj v a) (hb : M.Adj v b) (hc : M.Adj v c) (hd : M.Adj v d)
    (hab : M.Adj a b) (hbc : M.Adj b c) (hcd : M.Adj c d) (hda : M.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let X : Finset V := {a,b,c,d}
  have hs : X ⊆ neighbors M v := by
    intro x hx
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hx
    rw [mem_neighbors]
    grind
  have hsize : (X.card : ℤ) < L.defect v + 6 := by
    have hi : X.card ≤ 4 := Finset.card_le_four
    omega
  obtain ⟨x,hx,h⟩ := link_leaf H (by simp [X] : X.Nonempty) hs hsize
  simp only [X,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact hbd (h _ (by simp [X]) _ (by simp [X]) hab (M.adj_symm hda))
  · exact hac (h _ (by simp [X]) _ (by simp [X]) (M.adj_symm hab) hbc)
  · exact hbd (h _ (by simp [X]) _ (by simp [X]) (M.adj_symm hbc) hcd)
  · exact hac (h _ (by simp [X]) _ (by simp [X]) hda (M.adj_symm hcd))

#print axioms no_square_link

/-- A fan of marked triangles with one additional positive vertex. The
additional vertex either sees the hub or meets at most one rim vertex. -/
theorem fan_marking {N w : V} {P : Finset V} (hn : L.defect N = -1)
    (hw : 0 < L.defect w) (hp : ∀ x ∈ P, 0 < L.defect x)
    (hall : ∀ x, 0 < L.defect x → x = w ∨ x ∈ P)
    (fan : ∀ x ∈ P, M.Adj N x) (pair : ∀ x ∈ P, ∃ y ∈ P, M.Adj y x)
    (leaf : M.Adj N w ∨
      ∀ x ∈ P, ∀ y ∈ P, M.Adj w x → M.Adj w y → x = y) : Marking L 1 := by
  let X := insert N (insert w P)
  have hd (x : V) (hx : x ∈ X) : x = N ∨ 0 < L.defect x := by
    simp only [X,Finset.mem_insert] at hx
    rcases hx with rfl|rfl|h
    · exact .inl rfl
    · exact .inr hw
    · exact .inr (hp _ h)
  refine ⟨X,?_,?_,?_,?_⟩
  · intro v hv
    exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (hall v hv))
  · intro v hv
    rcases hd v hv with rfl|h
    · exact hn.ge
    · omega
  · apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
    exact ((hd x hx).resolve_right (not_lt.mpr hx'.le)).trans
      ((hd y hy).resolve_right (not_lt.mpr hy'.le)).symm
  · have side {u v : V} (hu : u ∈ X) (hv : v ∈ X) (he : M.Adj u v)
        (no : ∀ z ∈ X, M.Adj z u → M.Adj z v → False) :
        (u = w ∧ (v = N ∨ v ∈ P)) ∨ (v = w ∧ (u = N ∨ u ∈ P)) := by
      have hN : N ∈ X := Finset.mem_insert_self _ _
      have hP : P ⊆ X := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
      have hn' : u ≠ v := by
        obtain ⟨c,h|h⟩ := he
        all_goals have := M.src_ne_dst c; grind
      simp only [X,Finset.mem_insert] at hu hv
      rcases hu with rfl|rfl|h
      · rcases hv with rfl|rfl|k
        · contradiction
        · exact .inr ⟨rfl,.inl rfl⟩
        · obtain ⟨z,hz,hz'⟩ := pair _ k
          exact (no z (hP hz) (M.adj_symm (fan _ hz)) hz').elim
      · grind
      · rcases hv with rfl|rfl|k
        · obtain ⟨z,hz,hz'⟩ := pair _ h
          exact (no z (hP hz) hz' (M.adj_symm (fan _ hz))).elim
        · exact .inr ⟨rfl,.inr h⟩
        · exact (no N hN (fan _ h) (fan _ k)).elim
    have extra (i : I) (hi : i ∈ M.unsupported X) :
        ∃ x, (x = N ∨ x ∈ P) ∧ M.Adj w x ∧ (x ≠ N → ¬M.Adj N w) ∧
        ((M.src (M.left i) = w ∧ M.dst (M.left i) = x) ∨
          (M.dst (M.left i) = w ∧ M.src (M.left i) = x)) := by
      obtain ⟨h,k,_,_⟩ := (Finset.mem_filter.mp hi).2
      have no := fun z hz => L.unsupported_no_triangle H hi (z := z) hz
      rcases side h k (M.adj_side _) no with ⟨e,hx⟩|⟨e,hx⟩
      · refine ⟨_,hx,e ▸ M.adj_side _,?_,.inl ⟨e,rfl⟩⟩
        intro hne hw'
        exact no N (Finset.mem_insert_self _ _) (e.symm ▸ hw') (fan _ (hx.resolve_left hne))
      · refine ⟨_,hx,e ▸ M.adj_symm (M.adj_side _),?_,.inr ⟨e,rfl⟩⟩
        intro hne hw'
        exact no N (Finset.mem_insert_self _ _) (fan _ (hx.resolve_left hne)) (e.symm ▸ hw')
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨x,hx,ax,bx,ex⟩ := extra i hi
    obtain ⟨y,hy,ay,by',ey⟩ := extra j hj
    have eq : x = y := by
      by_cases h : M.Adj N w
      · grind
      have x' := hx.resolve_left (by rintro rfl; exact h (M.adj_symm ax))
      have y' := hy.resolve_left (by rintro rfl; exact h (M.adj_symm ay))
      exact leaf.resolve_left h _ x' _ y' ax ay
    apply L.edge_unique H
    grind

#print axioms fan_marking

omit H [Fintype V] [DecidableEq V] [Fintype T] [Fintype I] [Fintype W] in
theorem opposite_swap {x y j k : V} (ho : M.Opposite x y j k) :
    M.Opposite y x j k := by
  obtain ⟨i,h,g⟩ := ho
  exact ⟨i,h.symm,g⟩

#print axioms opposite_swap

omit H [Fintype V] [DecidableEq V] [Fintype T] [Fintype I] [Fintype W] in
theorem opposite_incidence {x y j k : V} (ho : M.Opposite x y j k) :
    j ≠ k ∧ M.Adj j x ∧ M.Adj j y ∧ M.Adj k x ∧ M.Adj k y := by
  obtain ⟨i,h,g⟩ := ho
  have h₁ := M.adj_src (M.left i)
  have h₂ := M.adj_dst (M.left i)
  have h₃ := M.adj_src (M.right i)
  have h₄ := M.adj_dst (M.right i)
  rw [M.src_right] at h₃
  rw [M.dst_right] at h₄
  have h₅ := M.opposite_ne i
  grind

#print axioms opposite_incidence

theorem opposite_full {x y j k z : V} (ho : M.Opposite x y j k)
    (hx : M.Adj z x) (hy : M.Adj z y) : z = j ∨ z = k := by
  obtain ⟨i,h,g⟩ := ho
  have he : M.Adj x y := ⟨_,h⟩
  obtain ⟨c,hc,hc'⟩ := L.triangle_facial H hx he (M.adj_symm hy)
  have h' : c = M.left i ∨ c = M.right i := by
    by_cases h₁ : M.src c = M.src (M.left i)
    · have hn := M.src_ne_dst c
      exact .inl (L.directed_unique H h₁ (by grind))
    · right
      apply L.directed_unique H
      · rw [M.src_right]
        grind
      · rw [M.dst_right]
        grind
  grind

#print axioms opposite_full

theorem common_pair (x y : V) (he : M.Adj x y) :
    ∃ t : V × V, ∀ z, (z = t.1 ∨ z = t.2) ↔ M.Adj z x ∧ M.Adj z y := by
  classical
  let Q := fun z => M.Adj z x ∧ M.Adj z y
  have q : ∃ z, Q z := by
    obtain ⟨c,h⟩ := he
    exact ⟨M.p c,by unfold Q; have := M.adj_src c; have := M.adj_dst c; grind⟩
  have unique (a b c : V) (ha : Q a) (hb : Q b) (hc : Q c) :
      a = b ∨ a = c ∨ b = c := by
    obtain ⟨i,hi,h₁⟩ := L.triangle_facial H ha.1 he (M.adj_symm ha.2)
    obtain ⟨j,hj,h₂⟩ := L.triangle_facial H hb.1 he (M.adj_symm hb.2)
    obtain ⟨k,hk,h₃⟩ := L.triangle_facial H hc.1 he (M.adj_symm hc.2)
    have aux (u v : T × Fin 3) (h : M.src u = M.src v) (h' : M.dst u = M.dst v) :=
      L.directed_unique H h h'
    have h : i = j ∨ i = k ∨ j = k := by
      rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃
      all_goals first
        | exact .inl (aux i j (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm))
        | exact .inr (.inl (aux i k (h₁.1.trans h₃.1.symm) (h₁.2.trans h₃.2.symm)))
        | exact .inr (.inr (aux j k (h₂.1.trans h₃.1.symm) (h₂.2.trans h₃.2.symm)))
    clear aux
    grind
  obtain ⟨a,ha⟩ := q
  by_cases h : ∃ b, Q b ∧ a ≠ b
  · obtain ⟨b,hb,hn⟩ := h
    refine ⟨(a,b),?_⟩
    intro z
    change (z = a ∨ z = b) ↔ Q z
    constructor
    · rintro (rfl|rfl) <;> assumption
    · intro hz
      exact (unique z a b hz ha hb).imp_right (fun t => t.resolve_right hn)
  · refine ⟨(a,a),?_⟩
    intro z
    change (z = a ∨ z = a) ↔ Q z
    grind

#print axioms common_pair

end
end ErdosOlerCore.HighDefect
