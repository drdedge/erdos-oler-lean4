import Triangulation

/-! Physical face extraction along wall links. The proof uses the frontier
of an open region and the face intersection theorem, without a general
position hypothesis. -/

namespace ErdosOlerCore.Delaunay.Triangulation

open Set Lift

noncomputable section

variable {f g : Face} {S : Finset Point} {F : Finset Face} {p A B C : Point}

def body (f : Face) := convexHull ℝ f.vertices

def side (A B : Point) := convexHull ℝ ({A,B} : Set Point)

def middle (A B : Point) := (1/2 : ℝ) • A + (1/2 : ℝ) • B

def core (f : Face) : Set Point :=
  {x | 0 < turn f.a f.b x ∧ 0 < turn f.b f.c x ∧ 0 < turn f.c f.a x}

theorem turn_affine (A B : Point) {a b : ℝ} (h : a + b = 1) (x y : Point) :
    turn A B (a • x + b • y) = a * turn A B x + b * turn A B y := by
  simpa only [turnLift_val] using lift_affine (turnLift A B) h x y

#print axioms turn_affine

theorem side_subset : side f.a f.b ⊆ body f :=
  convexHull_mono (Set.pair_subset (by simp [Face.vertices]) (by simp [Face.vertices]))

#print axioms side_subset

theorem middle_side (A B : Point) : middle A B ∈ side A B :=
  convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp : A ∈ ({A,B} : Set Point)))
    (subset_convexHull ℝ _ (by simp : B ∈ ({A,B} : Set Point)))
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)

#print axioms middle_side

theorem side_turn (h : p ∈ side A B) : turn A B p = 0 := by
  rw [side,convexHull_pair] at h
  obtain ⟨a,b,_,_,hab,rfl⟩ := h
  rw [turn_affine _ _ hab,turn_first,turn_second,mul_zero,mul_zero,add_zero]

#print axioms side_turn

theorem body_turn (ht : 0 < turn f.a f.b f.c) (hp : p ∈ body f) :
    0 ≤ turn f.a f.b p := by
  have hsub : f.vertices ⊆ {x | 0 ≤ turn f.a f.b x} := by
    intro x hx
    change 0 ≤ turn f.a f.b x
    rcases (show x = f.a ∨ x = f.b ∨ x = f.c from hx) with rfl|rfl|rfl
    · exact (turn_first _ _).ge
    · exact (turn_second _ _).ge
    · exact ht.le
  have hc : Convex ℝ {x | 0 ≤ turn f.a f.b x} := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ turn f.a f.b (a • x + b • y)
    rw [turn_affine _ _ hab]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact convexHull_min hsub hc hp

#print axioms body_turn

theorem body_rot (f : Face) : body f.rot = body f := by
  unfold body
  congr 1
  ext
  simp [Face.vertices,Face.rot]
  tauto

#print axioms body_rot

theorem core_rot (f : Face) : core f.rot = core f := by
  ext
  simp [core,Face.rot]
  tauto

#print axioms core_rot

theorem core_in_body (ht : 0 < turn f.a f.b f.c) : core f ⊆ body f := by
  rintro p ⟨ha,hb,hc⟩
  have hm (x : Point) (hx : x ∈ f.vertices) : x ∈ body f := subset_convexHull ℝ _ hx
  exact inside_triangle (convex_convexHull ℝ f.vertices)
    (hm _ (by simp [Face.vertices])) (hm _ (by simp [Face.vertices]))
    (hm _ (by simp [Face.vertices])) ht hb.le hc.le ha.le

#print axioms core_in_body

theorem positive_mix {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 < y) : 0 < a*x + b*y :=
  add_pos_of_nonneg_of_pos (mul_nonneg ha hx) (mul_pos hb hy)

#print axioms positive_mix

theorem core_convex (f : Face) : Convex ℝ (core f) := by
  rintro x ⟨hx,hy,hz⟩ y ⟨hx',hy',hz'⟩ a b ha hb hab
  simp only [core,mem_ofPred_eq,turn_affine _ _ hab]
  rcases hb.eq_or_lt with h|h
  · rw [← h,add_zero] at hab
    simpa only [← h,hab,one_mul,zero_mul,add_zero] using
      (show 0 < turn f.a f.b x ∧ 0 < turn f.b f.c x ∧ 0 < turn f.c f.a x from ⟨hx,hy,hz⟩)
  exact ⟨positive_mix ha h hx.le hx',positive_mix ha h hy.le hy',positive_mix ha h hz.le hz'⟩

#print axioms core_convex

theorem core_nonempty (ht : 0 < turn f.a f.b f.c) : (core f).Nonempty := by
  refine ⟨middle (middle f.a f.b) f.c, ?_⟩
  have h1 : 0 < turn f.b f.c f.a := by rw [turn_cycle]; exact ht
  have h2 : 0 < turn f.c f.a f.b := by rw [turn_cycle]; exact h1
  have h : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  simp only [core,mem_ofPred_eq,middle,turn_affine _ _ h,turn_first,turn_second]
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms core_nonempty

theorem body_dense (ht : 0 < turn f.a f.b f.c) : body f ⊆ closure (core f) := by
  intro p hp
  obtain ⟨q,h1,h2,h3⟩ := core_nonempty ht
  have ha := body_turn ht hp
  have hb := body_turn (f := f.rot) (by change 0 < turn f.b f.c f.a; rw [turn_cycle]; exact ht)
    (show p ∈ body f.rot by rw [body_rot]; exact hp)
  have hc := body_turn (f := f.rot.rot)
    (by change 0 < turn f.c f.a f.b; rw [turn_cycle,turn_cycle]; exact ht)
    (show p ∈ body f.rot.rot by rw [body_rot,body_rot]; exact hp)
  have hsub : openSegment ℝ p q ⊆ core f := by
    rintro _ ⟨a,b,hap,hbp,hab,rfl⟩
    simp only [core,mem_ofPred_eq,turn_affine _ _ hab]
    exact ⟨positive_mix hap.le hbp ha h1,positive_mix hap.le hbp hb h2,
      positive_mix hap.le hbp hc h3⟩
  have h := closure_mono hsub
  rw [closure_openSegment] at h
  exact h (left_mem_segment _ _ _)

#print axioms body_dense


namespace Mesh

variable (T : Mesh S F)

include T

theorem pos (hf : f ∈ F) : 0 < turn f.a f.b f.c := oriented (T.original hf)

#print axioms pos

/-- The common points of a triangle and a side are generated by their
common vertices. This also handles a different triangle on the other side. -/
theorem side_meet (hf : f ∈ F) (hg : g ∈ F) (hp : p ∈ body f) (hs : p ∈ side g.a g.b) :
    p ∈ convexHull ℝ (f.vertices ∩ ({g.a,g.b} : Set Point)) := by
  let U := convexHull ℝ (f.vertices ∩ ({g.a,g.b} : Set Point))
  let zero : Lift := ⟨0,0,0⟩
  have hz (x : Point) : zero.val x = 0 := by simp [zero,Lift.val]
  have hc := exposed_convex (turnLift g.a g.b) zero (convex_convexHull ℝ
    (f.vertices ∩ ({g.a,g.b} : Set Point)))
  have hk : f.vertices ∩ g.vertices ⊆
      {x | zero.val x ≤ (turnLift g.a g.b).val x ∧
        (zero.val x = (turnLift g.a g.b).val x → x ∈ U)} := by
    rintro x ⟨h1,h2⟩
    simp only [mem_ofPred_eq,hz,turnLift_val]
    refine ⟨body_turn (T.pos hg) (subset_convexHull ℝ _ h2),fun h => ?_⟩
    apply subset_convexHull ℝ
    refine ⟨h1,?_⟩
    rcases (show x = g.a ∨ x = g.b ∨ x = g.c from h2) with hx|hx|hx
    · exact .inl hx
    · exact .inr hx
    · rw [hx] at h
      exact ((T.pos hg).ne h).elim
  have hi : p ∈ convexHull ℝ (f.vertices ∩ g.vertices) := by
    rw [← T.intersection _ hf _ hg]
    exact ⟨hp,side_subset hs⟩
  exact (convexHull_min hk hc hi).2 (by rw [hz,turnLift_val,side_turn hs])

#print axioms side_meet

omit T in
theorem must_use {V : Set Point} (hp : p ∈ convexHull ℝ V)
    (hV : V ⊆ ({A,B,C} : Set Point)) (ht : 0 < turn B C p) : A ∈ V := by
  by_contra h
  have hs : V ⊆ ({B,C} : Set Point) := by
    intro x hx
    rcases (show x = A ∨ x = B ∨ x = C from hV hx) with rfl|h'
    · exact (h hx).elim
    · exact h'
  exact ht.ne' (side_turn (convexHull_mono hs hp))

#print axioms must_use

omit T in
theorem pair_mem {V : Set Point} (hp : p ∈ convexHull ℝ (f.vertices ∩ V))
    (ha : 0 < turn f.b f.c p) (hb : 0 < turn f.c f.a p) : f.a ∈ V ∧ f.b ∈ V := by
  have hs : f.vertices ∩ V ⊆ ({f.b,f.c,f.a} : Set Point) := by
    intro x hx
    have h := hx.1
    simp only [Face.vertices,Set.mem_insert_iff,Set.mem_singleton_iff] at h ⊢
    tauto
  exact ⟨(must_use hp (show f.vertices ∩ V ⊆ f.vertices from inter_subset_left) ha).2,
    (must_use hp hs hb).2⟩

#print axioms pair_mem

theorem middle_match (hf : f ∈ F) (hg : g ∈ F) (hp : middle f.a f.b ∈ side g.a g.b) :
    (f.a = g.a ∧ f.b = g.b) ∨ (f.a = g.b ∧ f.b = g.a) := by
  have ht := T.pos hf
  have h1 : 0 < turn f.b f.c f.a := by rw [turn_cycle]; exact ht
  have h2 : 0 < turn f.c f.a f.b := by rw [turn_cycle]; exact h1
  have h : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have h3 := T.side_meet hf hg (side_subset (middle_side _ _)) hp
  obtain ⟨ha,hb⟩ := pair_mem h3
    (by rw [middle,turn_affine _ _ h,turn_first]; linarith)
    (by rw [middle,turn_affine _ _ h,turn_second]; linarith)
  have hn : f.a ≠ f.b := by intro e; rw [e] at ht; simp [turn] at ht
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (hn (ha.trans hb.symm)).elim
  · exact .inl ⟨ha,hb⟩
  · exact .inr ⟨ha,hb⟩
  · exact (hn (ha.trans hb.symm)).elim

#print axioms middle_match

theorem core_misses_side (hf : f ∈ F) (hg : g ∈ F) (hp : p ∈ core f) :
    p ∉ side g.a g.b := by
  intro hs
  have h1 := T.side_meet hf hg (core_in_body (T.pos hf) hp) hs
  obtain ⟨ha,hb⟩ := pair_mem h1 hp.2.1 hp.2.2
  have hm : middle f.a f.b ∈ side g.a g.b := convexHull_mono (Set.pair_subset ha hb)
    (middle_side _ _)
  have ht := hp.1
  rcases T.middle_match hf hg hm with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b,side_turn hs] at ht
    exact lt_irrefl _ ht
  · rw [a,b,turn_swap,side_turn hs,neg_zero] at ht
    exact lt_irrefl _ ht

#print axioms core_misses_side

end Mesh


/-- Retain precisely the closed faces meeting the open physical region. -/
def physical (F : Finset Face) (U : Set Point) : Finset Face := by
  classical
  exact F.filter (fun f => (body f ∩ U).Nonempty)

variable {U : Set Point} {listed : Face → Prop}

theorem mem_physical : f ∈ physical F U ↔ f ∈ F ∧ (body f ∩ U).Nonempty := by
  classical
  exact Finset.mem_filter

#print axioms mem_physical

/-- A frontier point lies on a link forced into every empty cover.
The classification of a link is independent of its orientation. -/
def OnLinks (sites U : Set Point) (listed : Face → Prop) : Prop :=
  ∀ p ∈ frontier U, ∃ A B : Point, A ≠ B ∧ p ∈ side A B ∧
    (∀ G : Finset Face, EmptyCover sites G → ∃ g ∈ G, A ∈ g.vertices ∧ B ∈ g.vertices) ∧
    (∀ f : Face, ((f.a=A ∧ f.b=B) ∨ (f.b=A ∧ f.a=B)) → listed f)

namespace Mesh

variable (T : Mesh S F)

include T

theorem physical_rot (hf : f ∈ physical F U) : f.rot ∈ physical F U := by
  obtain ⟨hf,hp⟩ := mem_physical.mp hf
  exact mem_physical.mpr ⟨T.rot _ hf, by rw [body_rot]; exact hp⟩

#print axioms physical_rot

theorem order_edge (hf : f ∈ F) (ha : A ∈ f.vertices) (hb : B ∈ f.vertices) (hne : A ≠ B) :
    ∃ g ∈ F, (g.a=A ∧ g.b=B) ∨ (g.b=A ∧ g.a=B) := by
  have h1 := T.rot _ hf
  have h2 := T.rot _ h1
  rcases (show A = f.a ∨ A = f.b ∨ A = f.c from ha) with rfl|rfl|rfl <;>
    rcases (show B = f.a ∨ B = f.b ∨ B = f.c from hb) with rfl|rfl|rfl
  · exact (hne rfl).elim
  · exact ⟨_,hf,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,h2,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨_,hf,.inr ⟨rfl,rfl⟩⟩
  · exact (hne rfl).elim
  · exact ⟨_,h1,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,h2,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,h1,.inr ⟨rfl,rfl⟩⟩
  · exact (hne rfl).elim

#print axioms order_edge

theorem frontier_edge (hL : OnLinks (S : Set Point) U listed) (hp : p ∈ frontier U) :
    ∃ g ∈ F, p ∈ side g.a g.b ∧
      ∀ f : Face, ((f.a=g.a ∧ f.b=g.b) ∨ (f.b=g.a ∧ f.a=g.b)) → listed f := by
  obtain ⟨A,B,hn,hp,he,hl⟩ := hL p hp
  obtain ⟨f,hf,ha,hb⟩ := he F T.cover
  obtain ⟨g,hg,h⟩ := T.order_edge hf ha hb hn
  refine ⟨g,hg,?_⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨hp,hl⟩
  · refine ⟨by rw [side,Set.pair_comm]; exact hp,?_⟩
    intro q hq
    exact hl q (by tauto)

#print axioms frontier_edge

/-- No physical face straddles the frontier. -/
theorem body_in_closure (ho : IsOpen U) (hL : OnLinks (S : Set Point) U listed)
    (hf : f ∈ physical F U) : body f ⊆ closure U := by
  obtain ⟨hf,p,hp,hu⟩ := mem_physical.mp hf
  have hd := body_dense (T.pos hf)
  have hit := (mem_closure_iff.mp (hd hp) U ho hu)
  have hsub : core f ⊆ U ∪ (closure U)ᶜ := by
    intro x hx
    by_cases h : x ∈ U
    · exact .inl h
    right
    intro h'
    have hfr : x ∈ frontier U := ⟨h',fun hi => h (interior_subset hi)⟩
    obtain ⟨g,hg,he,_⟩ := T.frontier_edge hL hfr
    exact T.core_misses_side hf hg hx he
  have hcore := (core_convex f).isPreconnected.subset_left_of_subset_union ho
    isClosed_closure.isOpen_compl (Set.disjoint_left.mpr (fun _ hx h => h (subset_closure hx))) hsub
    (by rw [inter_comm]; exact hit)
  exact hd.trans (closure_mono hcore)

#print axioms body_in_closure

theorem open_reverse (ho : IsOpen U) (hi : U ⊆ convexHull ℝ (S : Set Point))
    (hf : f ∈ F) (hm : middle f.a f.b ∈ U) :
    ∃ g ∈ physical F U, g.a=f.b ∧ g.b=f.a := by
  have he : ∃ q ∈ S, turn f.a f.b q < 0 := by
    by_contra! hn
    have hc : Convex ℝ {x | 0 ≤ turn f.a f.b x} := by
      intro x hx y hy a b ha hb hab
      change 0 ≤ turn f.a f.b (a • x + b • y)
      rw [turn_affine _ _ hab]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hh : U ⊆ {x | 0 ≤ turn f.a f.b x} := hi.trans (convexHull_min hn hc)
    let z := f.a + f.b - f.c
    have hz : turn f.a f.b z < 0 := by
      have h := T.pos hf
      simp only [z,turn,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at h ⊢
      linarith
    have hcl : middle f.a f.b ∈ closure (openSegment ℝ (middle f.a f.b) z) := by
      rw [closure_openSegment]
      exact left_mem_segment _ _ _
    obtain ⟨q,hq,a,b,_,hb,hab,rfl⟩ := mem_closure_iff.mp hcl U ho hm
    have hq' : 0 ≤ turn f.a f.b (a • middle f.a f.b + b • z) := hh hq
    rw [turn_affine _ _ hab,side_turn (middle_side _ _),mul_zero,zero_add] at hq'
    exact (mul_neg_of_pos_of_neg hb hz).not_ge hq'
  obtain ⟨g,hg,ha,hb⟩ := T.opposite _ hf he
  refine ⟨g,mem_physical.mpr ⟨hg,middle f.a f.b,side_subset ?_,hm⟩,ha,hb⟩
  rw [ha,hb,side,Set.pair_comm]
  exact middle_side _ _

#print axioms open_reverse

/-- An edge lacking a reverse incidence in the restricted family is a wall link. -/
theorem physical_boundary (ho : IsOpen U) (hi : U ⊆ convexHull ℝ (S : Set Point))
    (hL : OnLinks (S : Set Point) U listed) (hf : f ∈ physical F U) :
    listed f ∨ ∃ g ∈ physical F U, g.a=f.b ∧ g.b=f.a := by
  have hf' := (mem_physical.mp hf).1
  by_cases h : middle f.a f.b ∈ U
  · exact .inr (T.open_reverse ho hi hf' h)
  have hfr : middle f.a f.b ∈ frontier U :=
    ⟨T.body_in_closure ho hL hf (side_subset (middle_side _ _)),fun hi => h (interior_subset hi)⟩
  obtain ⟨g,hg,hp,he⟩ := T.frontier_edge hL hfr
  exact .inl (he f (by have := T.middle_match hf' hg hp; tauto))

#print axioms physical_boundary

/-- The full closed region is covered by precisely the retained triangle bodies. -/
theorem physical_union (ho : IsOpen U) (hi : U ⊆ convexHull ℝ (S : Set Point))
    (hL : OnLinks (S : Set Point) U listed) :
    (⋃ f ∈ physical F U, body f) = closure U := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset fun f hf => T.body_in_closure ho hL hf
  · have hclosed : IsClosed (⋃ f ∈ physical F U, body f) := by
      apply (physical F U).finite_toSet.isClosed_biUnion
      intro f _
      exact (show f.vertices.Finite by simp [Face.vertices]).isCompact_convexHull ℝ |>.isClosed
    apply hclosed.closure_subset_iff.mpr
    intro p hp
    obtain ⟨f,hf,hp'⟩ := T.cover.cover _ (hi hp)
    exact Set.mem_iUnion₂.mpr ⟨f,mem_physical.mpr ⟨hf,p,hp',hp⟩,hp'⟩

#print axioms physical_union

theorem physical_vertex (ho : IsOpen U) (hi : U ⊆ convexHull ℝ (S : Set Point))
    (hL : OnLinks (S : Set Point) U listed) (hs : (S : Set Point) ⊆ closure U)
    (hp : p ∈ S) : ∃ f ∈ physical F U, p ∈ f.vertices := by
  have hu := hs hp
  rw [← T.physical_union ho hi hL] at hu
  obtain ⟨f,hf,he⟩ := Set.mem_iUnion₂.mp hu
  exact ⟨f,hf,T.vertex _ (mem_physical.mp hf).1 p hp he⟩

#print axioms physical_vertex

end Mesh


/-- The retained physical incidences and geometric information used for
indexing. All points of the packing occur as vertices. -/
structure Patch (K sites U : Set Point) (listed : Face → Prop) (F : Finset Face) : Prop where
  disk : Disk K sites F
  union_eq : (⋃ f ∈ F, body f) = closure U
  used : ∀ p ∈ sites, ∃ f ∈ F, p ∈ f.vertices
  unique : ∀ f ∈ F, ∀ g ∈ F, g.a = f.a → g.b = f.b → g = f
  meet : ∀ f ∈ F, ∀ g ∈ F, body f ∩ body g = convexHull ℝ (f.vertices ∩ g.vertices)
  boundary : ∀ f ∈ F, listed f ∨ ∃ g ∈ F, g.a=f.b ∧ g.b=f.a

/-- Construct a physical subcomplex without assuming a triangulated
disk or its face incidence data. -/
theorem extract {K : Set Point} (hs : spans S) (ho : IsOpen U)
    (hi : U ⊆ convexHull ℝ (S : Set Point)) (hv : (S : Set Point) ⊆ closure U)
    (hL : OnLinks (S : Set Point) U listed)
    (cert : ∀ G : Finset Face, G ⊆ faces S → (∀ f ∈ G, f.rot ∈ G) →
      (∀ f ∈ G, listed f ∨ ∃ g ∈ G, g.a=f.b ∧ g.b=f.a) → Disk K (S : Set Point) G) :
    ∃ G, Patch K (S : Set Point) U listed G := by
  obtain ⟨F,T⟩ := mesh_exists hs
  have hsub : physical F U ⊆ F := fun _ hf => (mem_physical.mp hf).1
  have hb : ∀ f ∈ physical F U, listed f ∨ ∃ g ∈ physical F U, g.a=f.b ∧ g.b=f.a :=
    fun _ hf => T.physical_boundary ho hi hL hf
  have hd := cert (physical F U) (hsub.trans T.original) (fun _ => T.physical_rot) hb
  exact ⟨physical F U,hd,T.physical_union ho hi hL,fun _ hp => T.physical_vertex ho hi hL hv hp,
    fun _ hf _ hg => T.unique _ (hsub hf) _ (hsub hg),
    fun _ hf _ hg => T.intersection _ (hsub hf) _ (hsub hg),hb⟩

#print axioms extract

end
end ErdosOlerCore.Delaunay.Triangulation

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

open ErdosOlerCore.Delaunay ErdosOlerCore.Delaunay.Triangulation
open ErdosOlerCore.Delaunay.Lift

variable {m k : ℕ} {L : ℝ} (P : Normalized m L) {U : Set Point}

theorem triangle_patch (ho : IsOpen U) (hi : U ⊆ convexHull ℝ (Set.range P.coord))
    (hv : Set.range P.coord ⊆ closure U) (hL : OnLinks (Set.range P.coord) U (Listed P)) :
    ∃ G, Patch (region L) (Set.range P.coord) U (Listed P) G := by
  rw [← sites_coe] at hi hv hL ⊢
  refine extract P.spans_sites ho hi hv hL (fun G hf hr hb => ?_)
  rw [sites_coe]
  exact P.triangle_subdisk hf hr hb

#print axioms triangle_patch

theorem reflected_patch (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1) (hsize : L < (k : ℝ)-1)
    (hc : P.strip.card + 1 = k)
    (ho : IsOpen U) (hi : U ⊆ convexHull ℝ (Set.range P.copyCoord))
    (hv : Set.range P.copyCoord ⊆ closure U)
    (hL : OnLinks (Set.range P.copyCoord) U (RhombusListed P)) :
    ∃ G, Patch (rhombusRegion L) (Set.range P.copyCoord) U (RhombusListed P) G := by
  rw [← sites_coe] at hi hv hL ⊢
  refine extract P.spans_copies ho hi hv hL (fun G hf hr hb => ?_)
  rw [sites_coe]
  exact P.reflected_subdisk hk hm hsize hc hf hr hb

#print axioms reflected_patch

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
