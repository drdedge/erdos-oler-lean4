import DelaunayBoundary
import TriangleWeights
import WallBudget

/-!
# Delaunay incidences and the strict defect inequality

Angles are in degrees. A face incidence distinguishes the oriented side
from a to b and the opposite vertex c. The three rotations are used in
place of a choice of ordering by side length.
-/

namespace ErdosOlerCore.Delaunay
noncomputable section

/-- Degree angle opposite x in a metric triangle. -/
def deg (x y z : ℝ) := rad x y z * 180 / Real.pi

lemma deg_flip (x y z : ℝ) : deg x y z = deg x z y := by
  unfold deg rad
  rw [add_comm y z, mul_comm y z]

#print axioms deg_flip

namespace Triangle
variable {x y z t a b c : ℝ} (h : Triangle x y z t)

include h

lemma swap : Triangle y x z t :=
  ⟨h.hy,h.hx,h.hz,h.ht,by linarith only [h.area],by linarith only [h.radius]⟩

#print axioms swap

lemma flip : Triangle x z y t :=
  ⟨h.hx,h.hz,h.hy,h.ht,by linarith only [h.area],by linarith only [h.radius]⟩

#print axioms flip

lemma angle_order (hxy : x ≤ y) : deg x y z ≤ deg y x z := by
  have hp := Real.pi_pos
  have hx : 0 < x := by linarith [h.hx]
  have hy : 0 < y := by linarith [h.hy]
  have hz : 0 < z := by linarith [h.hz]
  have hs : 0 ≤ Real.sin (rad y x z - rad x y z) := by
    rw [Real.sin_sub,h.swap.trig.1,h.swap.trig.2,h.trig.1,h.trig.2,
      div_mul_div_comm,div_mul_div_comm,← sub_div]
    exact div_nonneg (by nlinarith [h.ht]) (by positivity)
  have hr : rad x y z ≤ rad y x z := by
    by_contra! hc
    exact hs.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith)
      (by linarith [h.rad_bounds.2,h.swap.rad_bounds.1]))
  exact div_le_div_of_nonneg_right (by linarith) hp.le

#print axioms angle_order

lemma angle_cos :
    2*Real.sqrt y*Real.sqrt z*Real.cos (deg x y z * Real.pi / 180) = y+z-x := by
  have hy : 0 < y := by linarith [h.hy]
  have hz : 0 < z := by linarith [h.hz]
  rw [show deg x y z * Real.pi / 180 = rad x y z by unfold deg;field_simp,
    h.trig.1,Real.sqrt_mul hy.le]
  field_simp

#print axioms angle_cos

lemma metric (hxy : x ≤ y) (hyz : y ≤ z) :
    FaceMetric x y z (deg x y z) (deg y x z) (deg z x y) (t / Real.sqrt 3) := by
  have hp := Real.pi_pos
  have hh := h.flip.swap
  refine ⟨h.hx,hxy,hyz,hh.sides_lt_four.le,?_,h.angle_order hxy,?_,?_,
    div_pos h.ht (by positivity),?_,h.angle_cos,h.swap.angle_cos,hh.angle_cos⟩
  · exact (le_div_iff₀ hp).mpr (by linarith only [h.rad_bounds.1])
  · rw [deg_flip y,deg_flip z]
    exact h.swap.flip.angle_order hyz
  · unfold deg
    rw [← add_div,← add_div,div_eq_iff hp.ne']
    linarith only [h.rad_sum]
  · unfold heron3
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    linarith only [h.area]

#print axioms metric

omit h in
def Local (a b c x y z t : ℝ) : Prop :=
  a*(60-deg x y z) + b*(60-deg y x z) + c*(60-deg z x y) +
    edgeCharge x (deg x y z) (b+c-2*a) + edgeCharge y (deg y x z) (a+c-2*b) +
    edgeCharge z (deg z x y) (a+b-2*c) ≤ 100*(t/Real.sqrt 3-1)

omit h in
lemma Local.swap (l : Local a b c x y z t) : Local b a c y x z t := by
  unfold Local at *
  rw [deg_flip z y,add_comm b a]
  linarith only [l]

#print axioms Local.swap

omit h in
lemma Local.flip (l : Local a b c x y z t) : Local a c b x z y t := by
  unfold Local at *
  rw [deg_flip x z,add_comm c b]
  linarith only [l]

#print axioms Local.flip

lemma weighted_sorted (hw : FaceAdmissible a b c) (hxy : x ≤ y) (hyz : y ≤ z) :
    Local a b c x y z t := by
  have hl := lemma_3_2 (h.metric hxy hyz) hw
  unfold faceL at hl
  unfold Local edgeCharge
  linarith only [hl]

#print axioms weighted_sorted

lemma weighted_first (hw : FaceAdmissible a b c) (hxy : x ≤ y) (hxz : x ≤ z) :
    Local a b c x y z t := by
  rcases le_total y z with hyz|hzy
  · exact h.weighted_sorted hw hxy hyz
  · apply Local.flip
    apply h.flip.weighted_sorted _ hxz hzy
    obtain ⟨h1,h2,h3⟩ := hw
    exact ⟨by linarith,h3,h2⟩

#print axioms weighted_first

/-- Lemma 3.2 in arbitrary side order, using Heron's formula and the
strict circumradius test obtained from the empty-circle argument. -/
theorem weighted (hw : FaceAdmissible a b c) : Local a b c x y z t := by
  rcases le_total x y with hxy|hyx
  · rcases le_total x z with hxz|hzx
    · exact h.weighted_first hw hxy hxz
    · apply Local.flip
      apply Local.swap
      apply h.flip.swap.weighted_first _ hzx (hzx.trans hxy)
      obtain ⟨h1,h2,h3⟩ := hw
      exact ⟨h3,by linarith,by linarith⟩
  · rcases le_total y z with hyz|hzy
    · apply Local.swap
      apply h.swap.weighted_first _ hyx hyz
      obtain ⟨h1,h2,h3⟩ := hw
      exact ⟨h2,h1,by linarith⟩
    · apply Local.flip
      apply Local.swap
      apply h.flip.swap.weighted_first _ (hzy.trans hyx) hzy
      obtain ⟨h1,h2,h3⟩ := hw
      exact ⟨h3,by linarith,by linarith⟩

#print axioms weighted
end Triangle


def occurrence {T : Type*} (f : T → Face) (p : T × Fin 3) : Face :=
  ![f p.1,(f p.1).rot,(f p.1).rot.rot] p.2

/-- Indexed physical faces. Every side occurs in a reversed interior pair
or exactly once in the oriented boundary. Vertex labels need not carry
a planar embedding as additional data beyond the displayed coordinates. -/
structure Mesh (V T I W : Type*) where
  K : Set Point
  S : Set Point
  faces : Finset Face
  disk : Disk K S faces
  f : T → Face
  mem : ∀ i, f i ∈ faces
  coord : V → Point
  p : T × Fin 3 → V
  labels : ∀ c, coord (p c) = (occurrence f c).c
  covered : Function.Surjective p
  e : (T × Fin 3) ≃ ((I × Bool) ⊕ W)
  w : W → V
  distinct : Function.Injective w
  s : Equiv.Perm W
  joined : ∀ i b, let u := e.symm (.inl (i,b))
                  let v := e.symm (.inl (i,!b))
                  p (u.1,u.2+1) = p (v.1,v.2+2)
  boundary : ∀ i, let u := e.symm (.inr i)
                  p (u.1,u.2+1) = w i ∧ p (u.1,u.2+2) = w (s i)

namespace Mesh
variable {V T I W : Type*} (M : Mesh V T I W)

def face (c : T × Fin 3) := occurrence M.f c

def src (c : T × Fin 3) := M.p (c.1,c.2+1)

def dst (c : T × Fin 3) := M.p (c.1,c.2+2)

def left (i : I) := M.e.symm (.inl (i,true))

def right (i : I) := M.e.symm (.inl (i,false))

def link (i : W) := M.e.symm (.inr i)

def area (i : T) := turn (M.f i).a (M.f i).b (M.f i).c / Real.sqrt 3

def angle (c : T × Fin 3) := (M.face c).angle

def sq (c : T × Fin 3) := ds (M.face c).a (M.face c).b

def len (i : W) := Real.sqrt (M.sq (M.link i))

def q (a : V → ℝ) (c : T × Fin 3) :=
  a (M.src c)+a (M.dst c)-2*a (M.p c)

def charge (a : V → ℝ) (c : T × Fin 3) :=
  edgeCharge (M.sq c) (M.angle c) (M.q a c)

def testFace (a : V → ℝ) : Prop := ∀ c, M.q a c ≤ 2

def testEdge (a : V → ℝ) : Prop :=
  ∀ i, a (M.src (M.left i))+a (M.dst (M.left i)) -
    a (M.p (M.left i)) - a (M.p (M.right i)) ≤ 1

lemma side_mem (c : T × Fin 3) : M.face c ∈ M.faces := by
  obtain ⟨i,j⟩ := c
  fin_cases j
  · exact M.mem i
  · exact M.disk.rotate _ (M.mem i)
  · exact M.disk.rotate _ (M.disk.rotate _ (M.mem i))

#print axioms side_mem

lemma src_coord (c : T × Fin 3) : M.coord (M.src c) = (M.face c).a := by
  unfold src
  rw [M.labels]
  obtain ⟨i,j⟩ := c
  fin_cases j <;> rfl

#print axioms src_coord

lemma dst_coord (c : T × Fin 3) : M.coord (M.dst c) = (M.face c).b := by
  unfold dst
  rw [M.labels]
  obtain ⟨i,j⟩ := c
  fin_cases j <;> rfl

#print axioms dst_coord

lemma src_right (i : I) : M.src (M.right i) = M.dst (M.left i) := M.joined i false

#print axioms src_right

lemma dst_right (i : I) : M.dst (M.right i) = M.src (M.left i) := (M.joined i true).symm

#print axioms dst_right

lemma src_link (i : W) : M.src (M.link i) = M.w i := (M.boundary i).1

#print axioms src_link

lemma dst_link (i : W) : M.dst (M.link i) = M.w (M.s i) := (M.boundary i).2

#print axioms dst_link

lemma reversed (i : I) :
    (M.face (M.right i)).a = (M.face (M.left i)).b ∧
    (M.face (M.right i)).b = (M.face (M.left i)).a := by
  rw [← M.src_coord,← M.dst_coord,← M.dst_coord,← M.src_coord,
    M.src_right,M.dst_right]
  exact ⟨rfl,rfl⟩

#print axioms reversed

lemma sq_eq (i : I) : M.sq (M.right i) = M.sq (M.left i) := by
  unfold sq
  rw [(M.reversed i).1,(M.reversed i).2,ds_symm]

#print axioms sq_eq

lemma unit (c : T × Fin 3) : 1 ≤ M.sq c := M.disk.unit _ (M.side_mem c)

#print axioms unit

lemma len_ge (i : W) : 1 ≤ M.len i := Real.one_le_sqrt.mpr (M.unit _)

#print axioms len_ge

lemma len_sq (i : W) : M.len i ^ 2 = M.sq (M.link i) :=
  Real.sq_sqrt (by linarith [M.unit (M.link i)])

#print axioms len_sq

lemma area_ge (i : T) : 1 ≤ M.area i := (M.disk.triangle (M.mem i)).normalized_area

#print axioms area_ge

lemma angle_bound (c : T × Fin 3) : 30 < M.angle c ∧ M.angle c < 120 ∧
    (90 < M.angle c → 2+2*Real.sin ((M.angle c-90)*Real.pi/180) ≤ M.sq c) :=
  M.disk.face_angles (M.side_mem c)

#print axioms angle_bound

lemma delaunay (i : I) : M.angle (M.left i)+M.angle (M.right i) ≤ 180 :=
  M.disk.opposite_angles (M.side_mem _) (M.side_mem _) (M.reversed i).1 (M.reversed i).2

#print axioms delaunay

/-- The face inequality for actual incidence labels. -/
lemma local_charge {a : V → ℝ} (ha : M.testFace a) (i : T) :
    (∑ j, a (M.p (i,j)) * (60 - M.angle (i,j))) + ∑ j, M.charge a (i,j) ≤
      100*(M.area i-1) := by
  let f := M.f i
  let A := a (M.p (i,0))
  let B := a (M.p (i,1))
  let C := a (M.p (i,2))
  have hA : B+C-2*A ≤ 2 := ha (i,0)
  have hB : C+A-2*B ≤ 2 := ha (i,1)
  have hC : A+B-2*C ≤ 2 := ha (i,2)
  have hw : FaceAdmissible A C B := ⟨by linarith,hC,by linarith⟩
  have hl := (M.disk.triangle (M.mem i)).weighted hw
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change A*(60-deg (ds f.a f.b) (ds f.a f.c) (ds f.b f.c)) +
    B*(60-deg (ds f.b f.c) (ds f.b f.a) (ds f.c f.a)) +
    C*(60-deg (ds f.c f.a) (ds f.c f.b) (ds f.a f.b)) +
    (edgeCharge (ds f.a f.b) (deg (ds f.a f.b) (ds f.a f.c) (ds f.b f.c)) (B+C-2*A) +
    edgeCharge (ds f.b f.c) (deg (ds f.b f.c) (ds f.b f.a) (ds f.c f.a)) (C+A-2*B) +
    edgeCharge (ds f.c f.a) (deg (ds f.c f.a) (ds f.c f.b) (ds f.a f.b)) (A+B-2*C)) ≤
      100*(turn f.a f.b f.c/Real.sqrt 3-1)
  rw [ds_symm f.b f.a,ds_symm f.c f.a,ds_symm f.c f.b,
    deg_flip (ds f.a f.c) (ds f.b f.c),add_comm B C,add_comm C A]
  unfold Triangle.Local at hl
  unfold f
  linarith only [hl]

#print axioms local_charge


/-- Edge test quantity of (3.2). -/
def edgeTest (a : V → ℝ) (i : I) :=
  a (M.src (M.left i))+a (M.dst (M.left i)) - a (M.p (M.left i)) - a (M.p (M.right i))

lemma q_edge (a : V → ℝ) (i : I) :
    M.q a (M.left i)+M.q a (M.right i) = 2*M.edgeTest a i := by
  unfold q edgeTest
  rw [M.src_right,M.dst_right]
  ring

#print axioms q_edge

lemma pair_nonneg {a : V → ℝ} (ha : M.testFace a) (i : I) (hi : M.edgeTest a i ≤ 1) :
    0 ≤ M.charge a (M.left i)+M.charge a (M.right i) := by
  obtain ⟨_,hl,hcl⟩ := M.angle_bound (M.left i)
  obtain ⟨_,hr,hcr⟩ := M.angle_bound (M.right i)
  unfold charge
  rw [M.sq_eq] at hcr ⊢
  exact interior_charge (M.unit _) hl.le hr.le (M.delaunay i) hcl hcr (ha _) (ha _)
    (by linarith only [hi,M.q_edge a i])

#print axioms pair_nonneg

/-- When the edge test fails, only the two H terms can be lost, and each
is at most 15. This is the exception needed for Lemma 4.1. -/
lemma pair_loss {a : V → ℝ} (ha : M.testFace a) (i : I) :
    -30 ≤ M.charge a (M.left i)+M.charge a (M.right i) := by
  obtain ⟨_,hl,hcl⟩ := M.angle_bound (M.left i)
  obtain ⟨_,hr,hcr⟩ := M.angle_bound (M.right i)
  have hterm (c : T × Fin 3) : -15 + pFn (M.sq c) (M.angle c) ≤ M.charge a c := by
    have hq : max 0 (M.q a c) ≤ 2 := max_le (by norm_num) (ha c)
    have h0 : 0 ≤ Hsq (M.sq c) :=
      mul_nonneg (by norm_num) (le_min (sub_nonneg.mpr (M.unit c)) (by norm_num))
    have h1 : Hsq (M.sq c) ≤ 15 := by
      unfold Hsq
      linarith [min_le_right (M.sq c-1) (1:ℝ)]
    unfold charge edgeCharge
    linarith only [h1,mul_le_mul_of_nonneg_right hq h0]
  have h := hterm (M.right i)
  rw [M.sq_eq] at hcr h
  linarith only [h,hterm (M.left i),p_pair_nonneg hl.le hr.le (M.delaunay i) hcl hcr]

#print axioms pair_loss

lemma link_charge {a : V → ℝ} (ha : M.testFace a) (i : W) :
    -100*(M.len i-1) ≤ M.charge a (M.link i) := by
  obtain ⟨_,hl,hc⟩ := M.angle_bound (M.link i)
  unfold charge
  rw [← M.len_sq] at hc ⊢
  exact boundary_charge (M.len_ge i) hl.le hc (ha _)

#print axioms link_charge

variable [Fintype T] [Fintype I] [Fintype W]

def meshSurplus : ℝ := (∑ i, (M.area i-1)) + ∑ i, (M.len i-1)

def deficit (a : V → ℝ) :=
  ∑ f, ∑ j, a (M.p (f,j)) * (60-M.angle (f,j))

/-- Sum the weighted face estimates, charging at most 30 for each
exceptional interior edge. The Delaunay inequality and all metric
hypotheses are consequences of the empty-circle data. -/
theorem eq33_except {a : V → ℝ} (ha : M.testFace a) (U : Finset I)
    (hedge : ∀ i, i ∉ U → M.edgeTest a i ≤ 1) :
    M.deficit a ≤ 100*M.meshSurplus + 30*U.card := by
  classical
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ => M.local_charge ha i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hf
  have he := Equiv.sum_comp M.e.symm (M.charge a)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [Fintype.sum_bool] at he
  have hi : ∀ i, (if i ∈ U then (-30:ℝ) else 0) ≤
      M.charge a (M.left i)+M.charge a (M.right i) := by
    intro i
    split
    · exact M.pair_loss ha i
    next hn => exact M.pair_nonneg ha i (hedge i hn)
  have hi' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul] at hi'
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => M.link_charge ha i)
  rw [← Finset.mul_sum] at hb
  unfold left right at hi'
  unfold link at hb
  unfold deficit meshSurplus
  linarith only [hf,he,hi',hb]

#print axioms eq33_except

theorem eq33 {a : V → ℝ} (ha : M.testFace a) (he : M.testEdge a) :
    M.deficit a ≤ 100*M.meshSurplus := by
  simpa using M.eq33_except ha ∅ (fun i _ => he i)

#print axioms eq33


end Mesh

/-! ### Unit directions and the angular winding around a vertex -/

def phase (u : ℝ) : ℂ := Complex.exp (↑(u*Real.pi/180) * Complex.I)

lemma phase_add (u v : ℝ) : phase (u+v) = phase u * phase v := by
  unfold phase
  rw [show (u+v)*Real.pi/180 = u*Real.pi/180+v*Real.pi/180 by ring,
    Complex.ofReal_add,add_mul,Complex.exp_add]

#print axioms phase_add

lemma phase_zero : phase 0 = 1 := by simp [phase]

#print axioms phase_zero

lemma phase_ne (u : ℝ) : phase u ≠ 0 := Complex.exp_ne_zero _

#print axioms phase_ne

lemma phase_neg (u : ℝ) : phase (-u) = (phase u)⁻¹ := by
  unfold phase
  rw [neg_mul,neg_div,Complex.ofReal_neg,neg_mul,Complex.exp_neg]

#print axioms phase_neg

lemma phase_sub (u v : ℝ) : phase (u-v) = phase u / phase v := by
  rw [sub_eq_add_neg,phase_add,phase_neg,div_eq_mul_inv]

#print axioms phase_sub

lemma phase_180 : phase 180 = -1 := by
  unfold phase
  rw [show 180*Real.pi/180 = Real.pi by ring,Complex.exp_pi_mul_I]

#print axioms phase_180

lemma phase_360 : phase 360 = 1 := by
  rw [show (360:ℝ) = 180+180 by norm_num,phase_add,phase_180]
  norm_num

#print axioms phase_360

lemma phase_sum {C : Type*} (s : Finset C) (a : C → ℝ) :
    phase (∑ c ∈ s, a c) = ∏ c ∈ s, phase (a c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.prod_insert hj,phase_add,ih]

#print axioms phase_sum

def asComplex (P : Point) : ℂ := ⟨P.1,P.2⟩

def vector (P Q : Point) : ℂ := asComplex Q - asComplex P

def dir (P Q : Point) : ℂ := vector P Q / ↑(Real.sqrt (ds P Q))

lemma dir_ne {P Q : Point} (h : 1 ≤ ds P Q) : dir P Q ≠ 0 := by
  have hd : 0 < ds P Q := by linarith
  apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne')
  intro e
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp only [vector,asComplex,Complex.sub_re,Complex.sub_im,Complex.zero_re,
    Complex.zero_im] at e1 e2
  unfold ds at h
  rw [sub_eq_zero.mp e1,sub_eq_zero.mp e2] at h
  norm_num at h

#print axioms dir_ne

lemma dir_reverse (P Q : Point) : dir Q P = -dir P Q := by
  unfold dir vector
  rw [ds_symm P Q,← neg_div,neg_sub]

#print axioms dir_reverse

lemma phase_lower {u v : ℝ} (hu : 0 < u) (hv : v ≤ 360) (he : phase u = phase v) :
    v ≤ u := by
  by_contra! h
  have hx : phase (v-u) = 1 := by rw [phase_sub,he,div_self (phase_ne _)]
  have hc := congrArg Complex.re hx
  simp only [phase,Complex.exp_ofReal_mul_I_re,Complex.one_re] at hc
  have hp := Real.pi_pos
  have hi : 0 < (v-u)*Real.pi/180 := by nlinarith
  have ht : (v-u)*Real.pi/180 < 2*Real.pi := by nlinarith
  exact hi.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) ht).mp hc)

#print axioms phase_lower

/-- The counterclockwise angle at C rotates the unit vector CA to CB.
The real and imaginary parts reduce to dot products and determinants. -/
lemma triangle_phase {A B C : Point} (h : Triangle (ds A B) (ds A C) (ds B C) (turn A B C)) :
    phase (deg (ds A B) (ds A C) (ds B C)) = dir C B / dir C A := by
  have hx : 0 < ds A C := by linarith [h.hy]
  have hy : 0 < ds B C := by linarith [h.hz]
  have ha := Real.sqrt_pos.mpr hx
  have hb := Real.sqrt_pos.mpr hy
  rw [eq_div_iff (dir_ne (by rw [ds_symm]; exact h.hy))]
  unfold dir phase deg
  rw [ds_symm C A,ds_symm C B,← mul_div_assoc,div_eq_div_iff
    (Complex.ofReal_ne_zero.mpr ha.ne') (Complex.ofReal_ne_zero.mpr hb.ne'),
    show rad (ds A B) (ds A C) (ds B C)*180/Real.pi*Real.pi/180 =
      rad (ds A B) (ds A C) (ds B C) by field_simp]
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,h.trig.1,h.trig.2,
      Real.sqrt_mul hx.le,vector,asComplex,Complex.sub_re,Complex.sub_im,mul_zero,
      sub_zero,zero_add] <;>
    field_simp <;> rw [Real.sq_sqrt hx.le] <;> unfold ds turn <;> ring

#print axioms triangle_phase

namespace Mesh
variable {V T I W : Type*} (M : Mesh V T I W)

lemma angle_phase (c : T × Fin 3) :
    phase (M.angle c) = dir (M.coord (M.p c)) (M.coord (M.dst c)) /
      dir (M.coord (M.p c)) (M.coord (M.src c)) := by
  rw [M.src_coord,M.dst_coord,M.labels]
  exact triangle_phase (M.disk.triangle (M.side_mem c))

#print axioms angle_phase

variable [DecidableEq V]

def incoming (v : V) (c : T × Fin 3) : ℂ :=
  if M.dst c = v then dir (M.coord (M.dst c)) (M.coord (M.src c)) else 1

def outgoing (v : V) (c : T × Fin 3) : ℂ :=
  if M.src c = v then dir (M.coord (M.src c)) (M.coord (M.dst c)) else 1

lemma outgoing_ne (v : V) (c : T × Fin 3) : M.outgoing v c ≠ 0 := by
  unfold outgoing
  split
  · rw [M.src_coord,M.dst_coord]
    exact dir_ne (M.unit c)
  · exact one_ne_zero

#print axioms outgoing_ne

lemma incoming_ne (v : V) (c : T × Fin 3) : M.incoming v c ≠ 0 := by
  unfold incoming
  split
  · rw [M.src_coord,M.dst_coord,dir_reverse]
    exact neg_ne_zero.mpr (dir_ne (M.unit c))
  · exact one_ne_zero

#print axioms incoming_ne

lemma phase_corner (v : V) (c : T × Fin 3) :
    (if M.p c = v then phase (M.angle c) else 1) =
      M.incoming v (c.1,c.2+1) / M.outgoing v (c.1,c.2+2) := by
  have h1 : M.dst (c.1,c.2+1) = M.p c := by
    obtain ⟨i,j⟩ := c
    fin_cases j <;> rfl
  have h2 : M.src (c.1,c.2+2) = M.p c := by
    obtain ⟨i,j⟩ := c
    fin_cases j <;> rfl
  have h3 : M.src (c.1,c.2+1) = M.dst c := by
    obtain ⟨i,j⟩ := c
    fin_cases j <;> rfl
  have h4 : M.dst (c.1,c.2+2) = M.src c := by
    obtain ⟨i,j⟩ := c
    fin_cases j <;> rfl
  unfold incoming outgoing
  rw [h1,h2,h3,h4,M.angle_phase]
  split <;> simp

#print axioms phase_corner

lemma phase_face (v : V) (i : T) :
    (∏ j, if M.p (i,j) = v then phase (M.angle (i,j)) else 1) =
      ∏ j, M.incoming v (i,j) / M.outgoing v (i,j) := by
  simp only [M.phase_corner]
  rw [Fin.prod_univ_three,Fin.prod_univ_three]
  change M.incoming v (i,1) / M.outgoing v (i,2) *
    (M.incoming v (i,2) / M.outgoing v (i,0)) * (M.incoming v (i,0) / M.outgoing v (i,1)) = _
  ring

#print axioms phase_face

lemma phase_edge (v : V) (i : I) :
    M.incoming v (M.left i)/M.outgoing v (M.left i) *
      (M.incoming v (M.right i)/M.outgoing v (M.right i)) = 1 := by
  have h1 : M.incoming v (M.right i) = M.outgoing v (M.left i) := by
    unfold incoming outgoing
    rw [M.src_right,M.dst_right]
  have h2 : M.outgoing v (M.right i) = M.incoming v (M.left i) := by
    unfold incoming outgoing
    rw [M.src_right,M.dst_right]
  rw [h1,h2,div_mul_div_comm,mul_comm,div_self
    (mul_ne_zero (M.outgoing_ne _ _) (M.incoming_ne _ _))]

#print axioms phase_edge

variable [Fintype T] [Fintype I] [Fintype W]

def angleSum (v : V) := ∑ c with M.p c = v, M.angle c

/-- The product of all turns around v reduces to the incoming and outgoing
boundary directions. No ordering of the fan at v is needed. -/
theorem phase_vertex (v : V) :
    phase (M.angleSum v) =
      ∏ i, M.incoming v (M.link (M.s.symm i)) / M.outgoing v (M.link i) := by
  unfold angleSum
  rw [phase_sum,Finset.prod_filter,Fintype.prod_prod_type]
  simp only [M.phase_face]
  rw [← Fintype.prod_prod_type' (fun i j => M.incoming v (i,j)/M.outgoing v (i,j))]
  rw [← Equiv.prod_comp M.e.symm,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  change (∏ i, M.incoming v (M.left i)/M.outgoing v (M.left i) *
    (M.incoming v (M.right i)/M.outgoing v (M.right i))) *
    (∏ i, M.incoming v (M.link i)/M.outgoing v (M.link i)) = _
  simp only [M.phase_edge,Finset.prod_const_one,one_mul]
  rw [Finset.prod_div_distrib,Finset.prod_div_distrib,Equiv.prod_comp M.s.symm
    (fun i => M.incoming v (M.link i))]

#print axioms phase_vertex

end Mesh


/-! ### Signed area of the physical faces and boundary trapezoids -/

def wedge (P Q : Point) := (P.1*Q.2-P.2*Q.1)/2

lemma wedge_reverse (P Q : Point) : wedge Q P = -wedge P Q := by unfold wedge;ring

#print axioms wedge_reverse

namespace Mesh
variable {V T I W : Type*} (M : Mesh V T I W)

def sideArea (c : T × Fin 3) := wedge (M.coord (M.src c)) (M.coord (M.dst c))

lemma face_area_sum (i : T) :
    (∑ j, M.sideArea (i,j)) = M.area i * Real.sqrt 3 / 4 := by
  unfold sideArea area
  simp only [M.src_coord,M.dst_coord]
  rw [Fin.sum_univ_three,div_mul_cancel₀ _ (by positivity : Real.sqrt 3 ≠ 0)]
  change wedge (M.f i).a (M.f i).b + wedge (M.f i).b (M.f i).c +
    wedge (M.f i).c (M.f i).a = _
  unfold wedge turn
  ring

#print axioms face_area_sum

lemma reversed_area (i : I) : M.sideArea (M.left i)+M.sideArea (M.right i) = 0 := by
  unfold sideArea
  rw [M.src_right,M.dst_right,wedge_reverse (M.coord (M.src (M.left i))),add_neg_cancel]

#print axioms reversed_area

lemma boundary_area [Fintype T] [Fintype I] [Fintype W] :
    (∑ i, M.area i) * Real.sqrt 3 / 4 = ∑ i, wedge (M.coord (M.w i)) (M.coord (M.w (M.s i))) := by
  have he := Equiv.sum_comp M.e.symm M.sideArea
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [Fintype.sum_bool,M.face_area_sum] at he
  change (∑ i, (M.sideArea (M.left i)+M.sideArea (M.right i))) +
    (∑ i, M.sideArea (M.link i)) = ∑ i, M.area i*Real.sqrt 3/4 at he
  simp only [M.reversed_area,Finset.sum_const_zero,zero_add,← Finset.sum_div,← Finset.sum_mul] at he
  rw [← he]
  simp only [sideArea,M.src_link,M.dst_link]

#print axioms boundary_area

lemma len_coord (i : W) :
    M.len i ^ 2 = ds (M.coord (M.w i)) (M.coord (M.w (M.s i))) := by
  rw [M.len_sq,← M.src_link,← M.dst_link,M.src_coord,M.dst_coord]
  rfl

#print axioms len_coord
end Mesh

/-- Move along a unit tangent by g and then along its inward normal by u. -/
def shift (A D : Point) (g u : ℝ) : Point :=
  (A.1+g*D.1-u*D.2,A.2+g*D.2+u*D.1)

lemma shift_length {A D : Point} {g u v : ℝ} (h : D.1^2 + D.2^2 = 1) :
    ds (shift A D 0 u) (shift A D g v) = g^2+(v-u)^2 := by
  simp only [ds,shift]
  linarith only [congrArg (fun z => (g^2+(v-u)^2)*z) h]

#print axioms shift_length

lemma shift_area {A D : Point} {g u v : ℝ} (h : D.1^2 + D.2^2 = 1) :
    wedge (shift A D 0 u) (shift A D g v) + wallTrapezoid u v g =
      wedge A (shift A D g 0) + wedge (shift A D g 0) (shift A D g v) -
      wedge A (shift A D 0 u) := by
  simp only [wedge,shift,wallTrapezoid]
  linarith only [congrArg (fun z => g*(u+v)*z) h]

#print axioms shift_area

/-- Reference polygon and physical wall links in local tangent coordinates.
The reference sector counts are six at interior vertices and at most
three at the boundary. The sum of exterior turns is checked separately. -/
structure Walls {V T I W : Type*} (M : Mesh V T I W) where
  base : W → Point
  axis : W → Point
  g : W → ℝ
  u : W → ℝ
  t : V → ℕ
  unit : ∀ i, (axis i).1^2+(axis i).2^2 = 1
  run : ∀ i, 0 ≤ g i
  height : ∀ i, u i ∈ Set.Icc (0:ℝ) (1/2)
  step : ∀ i, base (M.s i) = shift (base i) (axis i) (g i) 0
  first : ∀ i, M.coord (M.w i) = shift (base i) (axis i) 0 (u i)
  last : ∀ i, M.coord (M.w (M.s i)) = shift (base i) (axis i) (g i) (u (M.s i))
  inner : ∀ v, v ∉ Set.range M.w → t v = 6
  boundary : ∀ i, t (M.w i) ≤ 3
  direction : ∀ i, -asComplex (axis (M.s.symm i)) =
    phase (60*t (M.w i))*asComplex (axis i)

namespace Walls
variable {V T I W : Type*} {M : Mesh V T I W} (L : Walls M)

lemma pyth (i : W) : M.len i ^ 2 = L.g i ^ 2 + (L.u (M.s i)-L.u i)^2 := by
  rw [M.len_coord i,L.last i,L.first i]
  exact shift_length (L.unit i)

#print axioms pyth

lemma link_area (i : W) :
    wedge (M.coord (M.w i)) (M.coord (M.w (M.s i))) +
      wallTrapezoid (L.u i) (L.u (M.s i)) (L.g i) =
    wedge (L.base i) (L.base (M.s i)) +
      wedge (L.base (M.s i)) (M.coord (M.w (M.s i))) -
      wedge (L.base i) (M.coord (M.w i)) := by
  rw [L.last i,L.first i,L.step i]
  exact shift_area (L.unit i)

#print axioms link_area

variable [Fintype W]

def area := ∑ i, wedge (L.base i) (L.base (M.s i))

def perimeter := ∑ i, L.g i

def surplus [Fintype V] := containerSurplus L.area L.perimeter (Fintype.card V)

/-- The partition equation from the signed area sum. The perpendicular
segments joining wall vertices to their projections cancel cyclically. -/
theorem partition [Fintype T] [Fintype I] :
    (∑ i, M.area i)*Real.sqrt 3/4 +
      (∑ i, wallTrapezoid (L.u i) (L.u (M.s i)) (L.g i)) = L.area := by
  rw [M.boundary_area,← Finset.sum_add_distrib]
  simp only [L.link_area,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [Equiv.sum_comp M.s (fun i => wedge (L.base i) (M.coord (M.w i)))]
  exact add_sub_cancel_right _ _

#print axioms partition

end Walls

-- Vertex sums

namespace Walls
variable {V T I W : Type*} {M : Mesh V T I W} (L : Walls M)

/-- Inclinations measured relative to the straight supporting lines. -/
def psi (i : W) := wallAngle (L.u i) (L.u (M.s i)) (M.len i)

lemma psi_bound (i : W) : |L.psi i| ≤ 30 :=
  (wall_angle_spec (L.height i) (L.height (M.s i)) (M.len_ge i)).1

#print axioms psi_bound

lemma psi_sin (i : W) :
    M.len i * Real.sin (L.psi i * Real.pi/180) = L.u (M.s i)-L.u i :=
  (wall_angle_spec (L.height i) (L.height (M.s i)) (M.len_ge i)).2.symm

#print axioms psi_sin

lemma psi_cos (i : W) : M.len i * Real.cos (L.psi i * Real.pi/180) = L.g i := by
  have hp := Real.pi_pos
  have h0 := (abs_le.mp (L.psi_bound i)).1
  have h1 := (abs_le.mp (L.psi_bound i)).2
  have hc := Real.cos_nonneg_of_mem_Icc
    (show L.psi i*Real.pi/180 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)
      from ⟨by nlinarith,by nlinarith⟩)
  have he : (M.len i * Real.cos (L.psi i*Real.pi/180))^2 = L.g i^2 := by
    linarith only [L.pyth i,congrArg (fun t => t^2) (L.psi_sin i),
      congrArg (fun t => M.len i^2*t) (Real.sin_sq_add_cos_sq (L.psi i*Real.pi/180))]
  have hd : 0 ≤ M.len i := by linarith [M.len_ge i]
  nlinarith only [he,mul_nonneg hd hc,L.run i]

#print axioms psi_cos

lemma link_direction (i : W) :
    dir (M.coord (M.w i)) (M.coord (M.w (M.s i))) =
      phase (L.psi i)*asComplex (L.axis i) := by
  have hd : 0 < M.len i := by linarith [M.len_ge i]
  unfold dir
  rw [← M.len_coord,Real.sqrt_sq hd.le,div_eq_iff (Complex.ofReal_ne_zero.mpr hd.ne'),
    L.last i,L.first i]
  apply Complex.ext <;>
    simp only [vector,asComplex,shift,phase,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.sub_re,Complex.sub_im] <;>
    linarith only [congrArg (fun z => (L.axis i).1*z) (L.psi_cos i),
      congrArg (fun z => (L.axis i).2*z) (L.psi_cos i),
      congrArg (fun z => (L.axis i).1*z) (L.psi_sin i),
      congrArg (fun z => (L.axis i).2*z) (L.psi_sin i)]

#print axioms link_direction

lemma prev_direction (i : W) :
    dir (M.coord (M.w i)) (M.coord (M.w (M.s.symm i))) =
      phase (60*L.t (M.w i)+L.psi (M.s.symm i))*asComplex (L.axis i) := by
  have h := L.link_direction (M.s.symm i)
  rw [Equiv.apply_symm_apply] at h
  rw [dir_reverse,h,← mul_neg,L.direction,phase_add]
  ring

#print axioms prev_direction

variable [DecidableEq V]

lemma link_phase (v : V) (i : W) :
    M.incoming v (M.link (M.s.symm i))/M.outgoing v (M.link i) =
    if M.w i = v then phase (60*L.t v + (L.psi (M.s.symm i)-L.psi i)) else 1 := by
  rw [div_eq_iff (M.outgoing_ne _ _)]
  simp only [Mesh.incoming,Mesh.outgoing,M.src_link,M.dst_link,
    Equiv.apply_symm_apply]
  split
  next he =>
    subst v
    rw [L.prev_direction,L.link_direction,phase_add,phase_add,phase_sub]
    have hn := phase_ne (L.psi i)
    field_simp
  · simp

#print axioms link_phase

variable [Fintype W]

def eta (v : V) := ∑ i with M.w i = v, (L.psi (M.s.symm i)-L.psi i)

def target (v : V) := 60*L.t v + L.eta v

lemma eta_at (i : W) : L.eta (M.w i) = L.psi (M.s.symm i)-L.psi i := by
  unfold eta
  apply Finset.sum_eq_single i
  · intro j hj hne
    exact (hne (M.distinct (Finset.mem_filter.mp hj).2)).elim
  · simp

#print axioms eta_at

lemma target_inner {v : V} (hv : v ∉ Set.range M.w) : L.target v = 360 := by
  have he : ∀ i, M.w i ≠ v := fun i e => hv ⟨i,e⟩
  norm_num [target,eta,L.inner v hv,he]

#print axioms target_inner

lemma target_le (v : V) : L.target v ≤ 360 := by
  by_cases hv : v ∈ Set.range M.w
  · obtain ⟨i,rfl⟩ := hv
    have h : (L.t (M.w i) : ℝ) ≤ 3 := by exact_mod_cast L.boundary i
    rw [target,L.eta_at]
    linarith [(abs_le.mp (L.psi_bound (M.s.symm i))).2,(abs_le.mp (L.psi_bound i)).1]
  · exact (L.target_inner hv).le

#print axioms target_le

variable [Fintype T] [Fintype I]

theorem phase_eq (v : V) : phase (M.angleSum v) = phase (L.target v) := by
  rw [M.phase_vertex]
  simp only [L.link_phase]
  by_cases hv : v ∈ Set.range M.w
  · obtain ⟨i,rfl⟩ := hv
    rw [target,L.eta_at]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hne
      rw [ite_eq_right (fun hj => hne (M.distinct hj))]
    · simp
  · have he : ∀ i, M.w i ≠ v := fun i e => hv ⟨i,e⟩
    simp [he,L.target_inner hv,phase_360]

#print axioms phase_eq

lemma angle_lower (v : V) : L.target v ≤ M.angleSum v := by
  have hv : 0 < M.angleSum v := by
    obtain ⟨c,hc⟩ := M.covered v
    exact Finset.sum_pos (fun j _ => by linarith [(M.angle_bound j).1])
      ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  exact phase_lower hv (L.target_le v) (L.phase_eq v)

#print axioms angle_lower
end Walls


namespace Mesh
variable {V T I W : Type*} (M : Mesh V T I W) [Fintype T] [Fintype I] [Fintype W]

include M in
lemma card_edges : 3*Fintype.card T = 2*Fintype.card I + Fintype.card W := by
  have h := Fintype.card_congr M.e
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool] at h
  omega

#print axioms card_edges

omit [Fintype I] [Fintype W] in
lemma sum_angles [Fintype V] [DecidableEq V] :
    ∑ v, M.angleSum v = 180 * Fintype.card T := by
  have he := weight_by_incidence M.p (fun _ => 1) M.angle
  simp only [one_mul,Fintype.sum_prod_type,Fin.sum_univ_three] at he
  have hh (i : T) : M.angle (i,0)+M.angle (i,1)+M.angle (i,2) = 180 :=
    M.disk.angle_sum (M.mem i)
  simp only [hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  unfold angleSum
  linarith only [he]

#print axioms sum_angles
end Mesh

namespace Walls
variable {V T I W : Type*} {M : Mesh V T I W} (L : Walls M)
  [Fintype V] [Fintype T] [Fintype W] [Fintype I]

/-- Total exterior turning, in units of 60 degrees. -/
def turns := ∑ i, (3-(L.t (M.w i) : ℝ))

/-- The signed area computation before using Euler's equation. -/
lemma raw_budget :
    M.meshSurplus + wallBudget M.s L.u L.g M.len + Fintype.card T + Fintype.card W =
      L.surplus - 2 + 2*Fintype.card V := by
  have ha : (∑ i, M.area i) +
      4*(∑ i, wallTrapezoid (L.u i) (L.u (M.s i)) (L.g i)) / Real.sqrt 3 =
      4*L.area / Real.sqrt 3 := by
    rw [← L.partition]
    field_simp
  unfold Mesh.meshSurplus wallBudget wallCost surplus containerSurplus perimeter
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one,← Finset.sum_div,← Finset.mul_sum]
  linarith only [ha]

#print axioms raw_budget

omit [Fintype V] [Fintype I] in
lemma budget_nonneg :
    0 ≤ M.meshSurplus + wallBudget M.s L.u L.g M.len := by
  obtain ⟨h1,h2,h3⟩ := wall_surplus_nonneg M.s L.u L.g M.len M.area L.height L.run
    M.len_ge L.pyth M.area_ge
  exact add_nonneg (add_nonneg h1 h2) h3

#print axioms budget_nonneg

/-- The strict surplus and the parity of the edge count give the upper
Euler bound even without assuming a topological disk. -/
theorem count_upper (hs : L.surplus < 2) :
    Fintype.card T + Fintype.card W + 2 ≤ 2*Fintype.card V := by
  have hr : (Fintype.card T:ℝ)+Fintype.card W < 2*Fintype.card V := by
    linarith only [hs,L.raw_budget,L.budget_nonneg]
  have hn : Fintype.card T + Fintype.card W < 2*Fintype.card V := by exact_mod_cast hr
  have hm := M.card_edges
  omega

#print axioms count_upper

variable [DecidableEq V]

omit [Fintype T] [Fintype I] in
lemma sum_t :
    (∑ v, (L.t v:ℝ)) = 6*Fintype.card V - 3*Fintype.card W - L.turns := by
  have hf (v : V) : 6-(L.t v:ℝ) =
      ∑ i with M.w i = v, (6-(L.t (M.w i):ℝ)) := by
    by_cases hv : v ∈ Set.range M.w
    · obtain ⟨i,rfl⟩ := hv
      symm
      apply Finset.sum_eq_single i
      · intro j hj hne
        exact (hne (M.distinct (Finset.mem_filter.mp hj).2)).elim
      · simp
    · have he : ∀ i, M.w i ≠ v := fun i e => hv ⟨i,e⟩
      simp [L.inner v hv,he]
  have h := weight_by_incidence M.w (fun _ => 1) (fun i => 6-(L.t (M.w i):ℝ))
  simp only [one_mul,← hf] at h
  unfold turns
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h ⊢
  linarith only [h]

#print axioms sum_t

omit [Fintype T] [Fintype I] in
lemma sum_target :
    ∑ v, L.target v = 60 * ∑ v, (L.t v:ℝ) := by
  have h := weight_by_incidence M.w (fun _ => 1)
    (fun i => L.psi (M.s.symm i)-L.psi i)
  simp only [one_mul] at h
  unfold target eta
  rw [Finset.sum_add_distrib,← Finset.mul_sum,h,Finset.sum_sub_distrib,
    Equiv.sum_comp M.s.symm L.psi,sub_self,add_zero]

#print axioms sum_target

/-- Equality in the Euler count and every individual angle sum follows
from the two opposite inequalities, without a fan or winding hypothesis. -/
theorem counts (ht : L.turns ≤ 6) (hs : L.surplus < 2) :
    Fintype.card T + Fintype.card W + 2 = 2*Fintype.card V ∧
    (∑ v, (L.t v:ℝ)) = 3 * Fintype.card T ∧
    (∀ v, L.target v = M.angleSum v) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => L.angle_lower v)
  rw [L.sum_target,M.sum_angles] at h
  have hu : (Fintype.card T:ℝ)+Fintype.card W+2 ≤ 2*Fintype.card V := by
    exact_mod_cast L.count_upper hs
  have hc : (Fintype.card T:ℝ)+Fintype.card W+2 = 2*Fintype.card V := by
    linarith only [ht,h,hu,L.sum_t]
  have he : (∑ v, (L.t v:ℝ)) = 3 * Fintype.card T := by
    linarith only [ht,h,hc,L.sum_t]
  refine ⟨by exact_mod_cast hc,he,?_⟩
  have hp : ∑ v, L.target v = ∑ v, M.angleSum v := by
    rw [L.sum_target,M.sum_angles,he]
    ring
  exact fun v => (Finset.sum_eq_sum_iff_of_le
    (fun j _ => L.angle_lower j)).mp hp v (Finset.mem_univ v)

#print axioms counts
end Walls


namespace Mesh
variable {V T I W : Type*} (M : Mesh V T I W)

def Adj (u v : V) : Prop := ∃ c,
  (M.src c = u ∧ M.dst c = v) ∨ (M.src c = v ∧ M.dst c = u)

def Facial (u v w : V) : Prop := ∃ c, M.p c = u ∧
  ((M.src c = v ∧ M.dst c = w) ∨ (M.src c = w ∧ M.dst c = v))

def Opposite (u v j k : V) : Prop := ∃ i,
  ((M.src (M.left i) = u ∧ M.dst (M.left i) = v) ∨
   (M.src (M.left i) = v ∧ M.dst (M.left i) = u)) ∧
  ((M.p (M.left i) = j ∧ M.p (M.right i) = k) ∨
   (M.p (M.left i) = k ∧ M.p (M.right i) = j))

lemma adj_symm {u v : V} (h : M.Adj u v) : M.Adj v u := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.symm⟩

#print axioms adj_symm

lemma ds_src (c : T × Fin 3) : 1 ≤ ds (M.coord (M.src c)) (M.coord (M.dst c)) := by
  rw [M.src_coord,M.dst_coord]
  exact M.unit c

#print axioms ds_src

lemma src_ne_dst (c : T × Fin 3) : M.src c ≠ M.dst c := by
  intro e
  have h := M.ds_src c
  rw [e] at h
  norm_num [ds] at h

#print axioms src_ne_dst

lemma adj_irrefl (v : V) : ¬ M.Adj v v := by
  rintro ⟨c,⟨h,k⟩|⟨h,k⟩⟩ <;> exact M.src_ne_dst c (h.trans k.symm)

#print axioms adj_irrefl

lemma face_test {a : V → ℝ} (h : ∀ i j k, M.Facial i j k →
    a i + a j + a k - 3 * min (a i) (min (a j) (a k)) ≤ 2) : M.testFace a := by
  intro c
  have ht := h (M.p c) (M.src c) (M.dst c) ⟨c,rfl,.inl ⟨rfl,rfl⟩⟩
  unfold q
  linarith only [ht,min_le_left (a (M.p c)) (min (a (M.src c)) (a (M.dst c)))]

#print axioms face_test

lemma edge_test {a : V → ℝ}
    (h : ∀ i j k l, M.Adj i j → M.Opposite i j k l → a i + a j - a k - a l ≤ 1) :
    M.testEdge a := by
  intro i
  exact h _ _ _ _ ⟨M.left i,.inl ⟨rfl,rfl⟩⟩ ⟨i,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩

#print axioms edge_test

end Mesh

namespace Walls
variable {V T I W : Type*} {M : Mesh V T I W} (L : Walls M)

def testWall (a : V → ℝ) : Prop :=
  ∀ i, 0 < L.u i → max 0 (a (M.w i) - a (M.w (M.s i))) +
    max 0 (a (M.w i) - a (M.w (M.s.symm i))) ≤ 12 / 5

variable [Fintype T] [DecidableEq V]

def defect (v : V) : ℤ :=
  ((Finset.univ.filter (fun c => M.p c = v)).card : ℤ) - L.t v

lemma defect_real (v : V) : (L.defect v:ℝ) = diskDefect M.p L.t v := by
  simp [defect,diskDefect]

#print axioms defect_real

variable [Fintype V] [Fintype I] [Fintype W]

/-- The two global hypotheses used after the incidence and wall data.
The surplus is that of the container, not of the physical faces. -/
structure Tight : Prop where
  turns : L.turns ≤ 6
  surplus : L.surplus < 2

variable {L} (H : L.Tight)

include H

theorem zero_sum : ∑ v, L.defect v = 0 := by
  have he := weight_by_incidence M.p (fun _ => 1) (fun _ => 1)
  simp only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin] at he
  have h : ∑ v, (L.defect v:ℝ) = 0 := by
    simp only [defect_real,diskDefect,Finset.sum_sub_distrib,he,
      (L.counts H.turns H.surplus).2.1]
    push_cast
    ring
  exact_mod_cast h

#print axioms zero_sum

theorem budget :
    M.meshSurplus + wallBudget M.s L.u L.g M.len = L.surplus := by
  have he : (Fintype.card T:ℝ)+Fintype.card W+2 = 2*Fintype.card V := by
    exact_mod_cast (L.counts H.turns H.surplus).1
  linarith only [he,L.raw_budget]

#print axioms budget

theorem angle_identity (v : V) :
    (∑ c with M.p c = v, M.angle c) - 60 * L.t v =
      ∑ i with M.w i = v, (L.psi (M.s.symm i) - L.psi i) := by
  change M.angleSum v - 60*L.t v = L.eta v
  rw [← (L.counts H.turns H.surplus).2.2 v,target]
  ring

#print axioms angle_identity

theorem wall_bound {a : V → ℝ} (h : L.testWall a) :
    60 * (∑ v, a v * (L.defect v : ℝ)) ≤
      M.deficit a + 100*wallBudget M.s L.u L.g M.len := by
  have hu := fun i => (L.height i).1
  have h1 := wall_correction M.s (fun i => a (M.w i)) L.psi L.u M.len (12/5) hu L.psi_bound
    M.len_ge (fun i => (L.psi_sin i).symm) h
  have h2 := wall_allowance (Finset.sum_nonneg fun i _ => hu i)
    (wall_budget_lower M.s L.u L.g M.len L.height L.run M.len_ge L.pyth)
  simp only [defect_real]
  rw [disk_angle_identity M.p M.w M.s a L.t M.angle L.psi (L.angle_identity H)]
  exact add_le_add le_rfl (h1.trans h2)

#print axioms wall_bound

/-- Equation (3.4) for the embedded disk, including the exceptional edges
needed for indicator weights. -/
theorem weighted_except {a : V → ℝ} (hf : M.testFace a) (hw : L.testWall a)
    (U : Finset I) (he : ∀ i, i ∉ U → M.edgeTest a i ≤ 1) :
    60 * (∑ v, a v * (L.defect v : ℝ)) ≤ 100*L.surplus + 30*U.card := by
  linarith only [L.wall_bound H hw,M.eq33_except hf U he,L.budget H]

#print axioms weighted_except

theorem eq34 {a : V → ℝ} (hf : M.testFace a) (he : M.testEdge a) (hw : L.testWall a) :
    60 * (∑ v, a v * (L.defect v : ℝ)) ≤ 100*L.surplus := by
  linarith only [L.wall_bound H hw,M.eq33 hf he,L.budget H]

#print axioms eq34

theorem eq41 {a : V → ℝ} (hf : M.testFace a) (he : M.testEdge a) (hw : L.testWall a) :
    ∑ v, a v * (L.defect v : ℝ) < 10/3 := by
  linarith only [L.eq34 H hf he hw,H.surplus]

#print axioms eq41

/-- The graph data for the combinatorial classification. The strict
weight test follows from the embedding and the two global inequalities. -/
def graph (H : L.Tight) : DefectGraph V where
  adj := M.Adj
  adj_symm := fun _ _ => M.adj_symm
  adj_irrefl := M.adj_irrefl
  d := L.defect
  sum_d_zero := L.zero_sum H
  oppPair := M.Opposite
  face := M.Facial
  weight_ineq := by
    intro a hf he hw
    apply L.eq41 H (M.face_test hf) (M.edge_test he)
    intro i _
    rw [max_comm 0,max_comm 0]
    exact hw _ _ _

#print axioms graph

end Walls
-- Markings

/-! ### Indicator tests and elementary degree bounds -/

namespace Mesh
variable {V T I W : Type*} (M : Mesh V T I W) [DecidableEq V]

def mark (X : Finset V) (v : V) : ℝ := if v ∈ X then 1 else 0

lemma mark_range (X : Finset V) (v : V) : 0 ≤ mark X v ∧ mark X v ≤ 1 := by
  unfold mark
  split <;> norm_num

#print axioms mark_range

omit [DecidableEq V] in
lemma face_of_range {a : V → ℝ} (ha : ∀ v, 0 ≤ a v ∧ a v ≤ 1) : M.testFace a := by
  intro c
  unfold q
  linarith only [(ha (M.src c)).2,(ha (M.dst c)).2,(ha (M.p c)).1]

#print axioms face_of_range

omit [DecidableEq V] in
lemma edge_of_half {a : V → ℝ} (ha : ∀ v, 0 ≤ a v ∧ a v ≤ 1/2) : M.testEdge a := by
  intro i
  linarith only [(ha (M.src (M.left i))).2,(ha (M.dst (M.left i))).2,
    (ha (M.p (M.left i))).1,(ha (M.p (M.right i))).1]

#print axioms edge_of_half

variable [Fintype I]

/-- Both ends are marked but neither incident face is entirely marked. -/
def unsupported (X : Finset V) : Finset I :=
  Finset.univ.filter (fun i => M.src (M.left i) ∈ X ∧ M.dst (M.left i) ∈ X ∧
    M.p (M.left i) ∉ X ∧ M.p (M.right i) ∉ X)

lemma marked_edge (X : Finset V) (i : I) (hi : i ∉ M.unsupported X) :
    M.edgeTest (mark X) i ≤ 1 := by
  simp only [unsupported,Finset.mem_filter,Finset.mem_univ,true_and] at hi
  unfold edgeTest mark
  split_ifs <;> norm_num1
  tauto

#print axioms marked_edge
end Mesh

namespace Walls
variable {V T I W : Type*} {M : Mesh V T I W} (L : Walls M)

lemma wall_of_range {a : V → ℝ} (ha : ∀ v, 0 ≤ a v ∧ a v ≤ 1) : L.testWall a := by
  intro i _
  have hu (j : W) : max 0 (a (M.w i)-a (M.w j)) ≤ 1 :=
    max_le (by norm_num) (by linarith only [(ha (M.w i)).2,(ha (M.w j)).1])
  linarith only [hu (M.s i),hu (M.s.symm i)]

#print axioms wall_of_range

variable [Fintype V] [Fintype T] [Fintype I] [Fintype W] [DecidableEq V]
  {L} (H : L.Tight)

include H

theorem marked_loss (X : Finset V) :
    60*(∑ v ∈ X, (L.defect v : ℝ)) ≤ 100*L.surplus + 30*(M.unsupported X).card := by
  have hr := Mesh.mark_range X
  have h := L.weighted_except H (M.face_of_range hr) (L.wall_of_range hr)
    (M.unsupported X) (M.marked_edge X)
  simpa [Mesh.mark,Finset.sum_filter] using h

#print axioms marked_loss

/-- Lemma 4.1 including the exact count of failing physical interior edges. -/
theorem indicator_bound (X : Finset V) :
    2*(∑ v ∈ X, L.defect v) - ((M.unsupported X).card:ℤ) ≤ 6 := by
  have h : 2*(∑ v ∈ X, (L.defect v : ℝ)) - (M.unsupported X).card < 7 := by
    linarith only [L.marked_loss H X,H.surplus]
  have hi : 2*(∑ v ∈ X, L.defect v) - ((M.unsupported X).card:ℤ) < 7 := by
    exact_mod_cast h
  omega

#print axioms indicator_bound

theorem half_bound {a : V → ℝ} (h : ∀ v, 0 ≤ a v ∧ a v ≤ 1/2) :
    ∑ v, a v * (L.defect v : ℝ) < 10/3 := by
  have h1 : ∀ v, 0 ≤ a v ∧ a v ≤ 1 := fun v => ⟨(h v).1,by linarith [(h v).2]⟩
  exact L.eq41 H (M.face_of_range h1) (M.edge_of_half h) (L.wall_of_range h1)

#print axioms half_bound

theorem positive_mass : posExcess L.defect ≤ 6 := by
  let a : V → ℝ := fun v => if 0 < L.defect v then 1/2 else 0
  have h := L.half_bound H (a := a) (by intro v; unfold a; split <;> norm_num)
  have he : (posExcess L.defect : ℝ) = 2 * ∑ v, a v * (L.defect v : ℝ) := by
    unfold posExcess
    rw [Int.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    unfold a
    split
    next hp => rw [max_eq_left hp.le];ring
    next hn => rw [max_eq_right (le_of_not_gt hn)];simp
  have hu : (posExcess L.defect : ℝ) < 7 := by linarith
  have hi : posExcess L.defect < 7 := by exact_mod_cast hu
  omega

#print axioms positive_mass

/-- A physical interior vertex has at least four incident faces. Every
boundary vertex has at least one, and its reference count is at most three. -/
theorem defect_lower (v : V) : -2 ≤ L.defect v := by
  let C := Finset.univ.filter (fun c => M.p c = v)
  have hn : C.Nonempty := by
    obtain ⟨c,hc⟩ := M.covered v
    exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  change -2 ≤ (C.card:ℤ) - L.t v
  by_cases hv : v ∈ Set.range M.w
  · obtain ⟨i,rfl⟩ := hv
    have := L.boundary i
    have := Finset.card_pos.mpr hn
    omega
  · have he := (L.counts H.turns H.surplus).2.2 v
    rw [L.target_inner hv] at he
    have hu : M.angleSum v < ∑ _ ∈ C, (120:ℝ) :=
      Finset.sum_lt_sum_of_nonempty hn (fun c _ => (M.angle_bound c).2.1)
    rw [Finset.sum_const,nsmul_eq_mul] at hu
    have hh : 3 < (C.card:ℝ) := by linarith
    have hk : 3 < C.card := by exact_mod_cast hh
    rw [L.inner v hv]
    omega

#print axioms defect_lower
end Walls


/-! ### Simplicity of the oriented incidence data

For a chosen direction cut, lift each ray to [0,360). Each corner
then contributes its angle plus the jump from the final lift back to
the initial lift. These contributions are nonnegative. A corner ending
on the cut contributes at least 360. -/

def principal (z : ℂ) : ℝ :=
  let a := Complex.arg z * 180 / Real.pi
  if a < 0 then 360+a else a

lemma principal_bounds (z : ℂ) : 0 ≤ principal z ∧ principal z < 360 := by
  have hp := Real.pi_pos
  have hu : Complex.arg z * 180 / Real.pi ≤ 180 :=
    (div_le_iff₀ hp).mpr (by linarith [Complex.arg_le_pi z])
  have hl : -180 < Complex.arg z * 180 / Real.pi :=
    (lt_div_iff₀ hp).mpr (by linarith [Complex.neg_pi_lt_arg z])
  unfold principal
  dsimp only
  split <;> constructor <;> linarith

#print axioms principal_bounds

lemma phase_principal {z : ℂ} (hz : ‖z‖ = 1) : phase (principal z) = z := by
  have ha : phase (Complex.arg z * 180 / Real.pi) = z := by
    unfold phase
    rw [show Complex.arg z * 180 / Real.pi * Real.pi / 180 = Complex.arg z by field_simp]
    simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z
  unfold principal
  dsimp only
  split
  · rw [phase_add,phase_360,ha,one_mul]
  · exact ha

#print axioms phase_principal

lemma norm_dir {A B : Point} (h : 1 ≤ ds A B) : ‖dir A B‖ = 1 := by
  have hv : ‖vector A B‖ = Real.sqrt (ds A B) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    simp only [vector,asComplex,Complex.sub_re,Complex.sub_im,ds]
    congr 1
    ring
  unfold dir
  rw [norm_div,hv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_self (Real.sqrt_pos.mpr (by linarith)).ne'

#print axioms norm_dir

namespace Mesh
variable {V T I W : Type*} (M : Mesh V T I W)

lemma p_src (c : T × Fin 3) : 1 ≤ ds (M.coord (M.p c)) (M.coord (M.src c)) := by
  rw [M.labels,M.src_coord,ds_symm]
  exact (M.disk.triangle (M.side_mem c)).hy

#print axioms p_src

lemma p_dst (c : T × Fin 3) : 1 ≤ ds (M.coord (M.p c)) (M.coord (M.dst c)) := by
  rw [M.labels,M.dst_coord,ds_symm]
  exact (M.disk.triangle (M.side_mem c)).hz

#print axioms p_dst

def ray (v w u : V) : ℝ :=
  principal (dir (M.coord v) (M.coord u)/dir (M.coord v) (M.coord w))

lemma ray_at {v w : V} (h : 1 ≤ ds (M.coord v) (M.coord w)) : M.ray v w w = 0 := by
  unfold ray
  rw [div_self (dir_ne h)]
  norm_num [principal]

#print axioms ray_at

lemma ray_bounds (v w u : V) : 0 ≤ M.ray v w u ∧ M.ray v w u < 360 :=
  principal_bounds _

#print axioms ray_bounds

lemma ray_phase {v w u : V} (h : 1 ≤ ds (M.coord v) (M.coord w))
    (hu : 1 ≤ ds (M.coord v) (M.coord u)) :
    phase (M.ray v w u) = dir (M.coord v) (M.coord u) / dir (M.coord v) (M.coord w) := by
  apply phase_principal
  rw [norm_div,norm_dir h,norm_dir hu,div_one]

#print axioms ray_phase

def jump (v w : V) (c : T × Fin 3) :=
  M.angle c + (M.ray v w (M.src c) - M.ray v w (M.dst c))

lemma jump_phase {v w : V} (h : 1 ≤ ds (M.coord v) (M.coord w))
    {c : T × Fin 3} (hc : M.p c = v) : phase (M.jump v w c) = 1 := by
  subst v
  rw [jump,phase_add,phase_sub,M.angle_phase,M.ray_phase h (M.p_src c),
    M.ray_phase h (M.p_dst c)]
  have hn := dir_ne h
  have hs := dir_ne (M.p_src c)
  have hd := dir_ne (M.p_dst c)
  field_simp

#print axioms jump_phase

lemma jump_nonneg {v w : V} (h : 1 ≤ ds (M.coord v) (M.coord w))
    {c : T × Fin 3} (hc : M.p c = v) : 0 ≤ M.jump v w c := by
  have hp : 0 < 360+M.jump v w c := by
    unfold jump
    linarith only [(M.angle_bound c).1,(M.ray_bounds v w (M.src c)).1,
      (M.ray_bounds v w (M.dst c)).2]
  have he : phase (360+M.jump v w c) = phase 360 := by
    rw [phase_add,M.jump_phase h hc,mul_one]
  linarith only [phase_lower hp le_rfl he]

#print axioms jump_nonneg

lemma jump_cut {v w : V} (h : 1 ≤ ds (M.coord v) (M.coord w))
    {c : T × Fin 3} (hc : M.p c = v) (hd : M.dst c = w) :
    360 ≤ M.jump v w c := by
  have hp : 0 < M.jump v w c := by
    rw [jump,hd,M.ray_at h]
    linarith only [(M.angle_bound c).1,(M.ray_bounds v w (M.src c)).1]
  exact phase_lower hp le_rfl ((M.jump_phase h hc).trans phase_360.symm)

#print axioms jump_cut

variable [DecidableEq V]

def drift (v : V) (g : V → ℝ) (c : T × Fin 3) :=
  (if M.src c = v then g (M.dst c) else 0) -
  (if M.dst c = v then g (M.src c) else 0)

lemma drift_face (v : V) (g : V → ℝ) (f : T) :
    (∑ j, if M.p (f,j) = v then g (M.src (f,j))-g (M.dst (f,j)) else 0) =
    ∑ j, M.drift v g (f,j) := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  have he (P : Prop) [Decidable P] (a b : ℝ) :
      (if P then a-b else 0) = (if P then a else 0)-(if P then b else 0) := by
    split <;> simp
  simp only [he,drift,src,dst,show (0:Fin 3)+1 = 1 by rfl,show (0:Fin 3)+2 = 2 by rfl,
    show (1:Fin 3)+1 = 2 by rfl,show (1:Fin 3)+2 = 0 by rfl,
    show (2:Fin 3)+1 = 0 by rfl,show (2:Fin 3)+2 = 1 by rfl]
  ring

#print axioms drift_face

lemma drift_interior (v : V) (g : V → ℝ) (i : I) :
    M.drift v g (M.left i) + M.drift v g (M.right i) = 0 := by
  unfold drift
  rw [M.src_right,M.dst_right]
  ring

#print axioms drift_interior

variable [Fintype T] [Fintype I] [Fintype W]

lemma drift_sum (v : V) (g : V → ℝ) :
    (∑ c with M.p c = v, (g (M.src c)-g (M.dst c))) =
      ∑ i with M.w i = v, (g (M.w (M.s i))-g (M.w (M.s.symm i))) := by
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp only [M.drift_face]
  rw [← Fintype.sum_prod_type (M.drift v g),← Equiv.sum_comp M.e.symm,
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change (∑ i, (M.drift v g (M.left i)+M.drift v g (M.right i))) +
    (∑ i, M.drift v g (M.link i)) = _
  simp only [M.drift_interior,Finset.sum_const_zero,zero_add]
  simp only [drift,
    M.src_link,M.dst_link,Finset.sum_sub_distrib,Finset.sum_filter]
  rw [← Equiv.sum_comp M.s.symm (fun i => if M.w (M.s i) = v then g (M.w i) else 0)]
  simp only [Equiv.apply_symm_apply]

#print axioms drift_sum
end Mesh

namespace Mesh
variable {V T I W : Type*} (M : Mesh V T I W)

/-- A physical edge has distinct opposite vertices, including in
the cocircular case. -/
theorem opposite_ne (i : I) : M.p (M.left i) ≠ M.p (M.right i) := by
  intro he
  have hp : (M.face (M.left i)).c = (M.face (M.right i)).c := by
    exact (M.labels _).symm.trans ((congrArg M.coord he).trans (M.labels _))
  have hl := M.disk.oriented _ (M.side_mem (M.left i))
  have hr := M.disk.oriented _ (M.side_mem (M.right i))
  rw [(M.reversed i).1,(M.reversed i).2,← hp,turn_swap] at hr
  linarith

#print axioms opposite_ne

lemma angleSum_pos [Fintype T] [DecidableEq V] (v : V) : 0 < M.angleSum v := by
  obtain ⟨c,hc⟩ := M.covered v
  exact Finset.sum_pos (fun j _ => by linarith [(M.angle_bound j).1])
    ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩

#print axioms angleSum_pos
end Mesh

namespace Walls
variable {V T I W : Type*} {M : Mesh V T I W} [Fintype V] [Fintype T] [Fintype I]
  [Fintype W] [DecidableEq V] {L : Walls M} (H : L.Tight)
include H

theorem angle_wall (i : W) : M.angleSum (M.w i) ≤ 240 := by
  have h : (L.t (M.w i) : ℝ) ≤ 3 := by exact_mod_cast L.boundary i
  rw [← (L.counts H.turns H.surplus).2.2 (M.w i),target,L.eta_at]
  linarith [(abs_le.mp (L.psi_bound (M.s.symm i))).2,(abs_le.mp (L.psi_bound i)).1]

#print axioms angle_wall

theorem next_ne_prev (i : W) : M.s i ≠ M.s.symm i := by
  intro hi
  have h : phase (M.angleSum (M.w i)) = 1 := by
    rw [M.phase_vertex]
    apply Finset.prod_eq_one
    intro j _
    by_cases hj : M.w j = M.w i
    · obtain rfl := M.distinct hj
      have ht : M.incoming (M.w j) (M.link (M.s.symm j)) = M.outgoing (M.w j) (M.link j) := by
        simp only [Mesh.incoming,Mesh.outgoing,M.dst_link,M.src_link,Equiv.apply_symm_apply,hi]
      rw [ht,div_self (M.outgoing_ne _ _)]
    · simp only [L.link_phase,ite_eq_right hj]
  have hb := phase_lower (M.angleSum_pos (M.w i)) le_rfl (h.trans phase_360.symm)
  linarith only [hb,L.angle_wall H i]

#print axioms next_ne_prev

lemma jump_sum_lt (v w : V) :
    (∑ c with M.p c = v, M.jump v w c) < 720 := by
  unfold Mesh.jump
  rw [Finset.sum_add_distrib,M.drift_sum]
  have ha : M.angleSum v ≤ 360 := by
    rw [← (L.counts H.turns H.surplus).2.2 v]
    exact L.target_le v
  have hb : (∑ i with M.w i = v,
      (M.ray v w (M.w (M.s i))-M.ray v w (M.w (M.s.symm i)))) < 360 := by
    by_cases hv : v ∈ Set.range M.w
    · obtain ⟨i,rfl⟩ := hv
      rw [Finset.sum_eq_single i]
      · linarith only [(M.ray_bounds (M.w i) w (M.w (M.s i))).2,
          (M.ray_bounds (M.w i) w (M.w (M.s.symm i))).1]
      · intro j hj hne
        exact (hne (M.distinct (Finset.mem_filter.mp hj).2)).elim
      · simp
    · have he : ∀ i, M.w i ≠ v := fun i e => hv ⟨i,e⟩
      norm_num [he]
  unfold Mesh.angleSum at ha
  linarith only [ha,hb]

#print axioms jump_sum_lt

theorem corner_unique {c d : T × Fin 3} (hp : M.p c = M.p d) (hd : M.dst c = M.dst d) :
    c = d := by
  classical
  by_contra hn
  have h := M.p_dst d
  let C := Finset.univ.filter (fun j => M.p j = M.p d)
  have hs : ({c,d} : Finset (T × Fin 3)) ⊆ C := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hk := Finset.sum_le_sum_of_subset_of_nonneg
    (f := M.jump (M.p d) (M.dst d)) hs
    (fun j hj _ => M.jump_nonneg h (Finset.mem_filter.mp hj).2)
  rw [Finset.sum_pair hn] at hk
  have hut := L.jump_sum_lt H (M.p d) (M.dst d)
  have hh := hk.trans_lt hut
  linarith only [hh,M.jump_cut h hp hd,M.jump_cut h (c := d) rfl rfl]

#print axioms corner_unique

/-- No two different face incidences use the same directed edge. -/
theorem directed_unique {c d : T × Fin 3} (hs : M.src c = M.src d) (hd : M.dst c = M.dst d) :
    c = d := by
  have h1 (j : T × Fin 3) : M.dst (j.1,j.2+2) = M.src j := by
    obtain ⟨i,k⟩ := j
    fin_cases k <;> rfl
  have he := L.corner_unique H (c := (c.1,c.2+2)) (d := (d.1,d.2+2)) hd
    (by rw [h1,h1,hs])
  have hfst := congrArg Prod.fst he
  have hsnd := congrArg Prod.snd he
  exact Prod.ext hfst (add_right_cancel hsnd)

#print axioms directed_unique
end Walls


-- Vertex links
namespace Mesh
variable {V T I W : Type*} (M : Mesh V T I W)

lemma adj_side (c : T × Fin 3) : M.Adj (M.src c) (M.dst c) :=
  ⟨c,.inl ⟨rfl,rfl⟩⟩

#print axioms adj_side

lemma rotate_one (c : T × Fin 3) :
    M.p (c.1,c.2+1) = M.src c ∧ M.src (c.1,c.2+1) = M.dst c ∧
    M.dst (c.1,c.2+1) = M.p c := by
  obtain ⟨i,j⟩ := c
  fin_cases j <;> exact ⟨rfl,rfl,rfl⟩

#print axioms rotate_one

lemma rotate_two (c : T × Fin 3) :
    M.p (c.1,c.2+2) = M.dst c ∧ M.src (c.1,c.2+2) = M.p c ∧
    M.dst (c.1,c.2+2) = M.src c := by
  obtain ⟨i,j⟩ := c
  fin_cases j <;> exact ⟨rfl,rfl,rfl⟩

#print axioms rotate_two

lemma adj_src (c : T × Fin 3) : M.Adj (M.p c) (M.src c) :=
  ⟨_,.inl (M.rotate_two c).2⟩

#print axioms adj_src

lemma adj_dst (c : T × Fin 3) : M.Adj (M.p c) (M.dst c) := by
  apply M.adj_symm
  exact ⟨_,.inl (M.rotate_one c).2⟩

#print axioms adj_dst

lemma adj_dist {v u : V} (h : M.Adj v u) : 1 ≤ ds (M.coord v) (M.coord u) := by
  obtain ⟨c,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact M.ds_src c
  · rw [ds_symm];exact M.ds_src c

#print axioms adj_dist

lemma side_cases (c : T × Fin 3) : (∃ i, c = M.left i) ∨ (∃ i, c = M.right i) ∨
    (∃ i, c = M.link i) := by
  have h := M.e.symm_apply_apply c
  cases he : M.e c with
  | inl p =>
    obtain ⟨i,b⟩ := p
    rw [he] at h
    cases b
    · exact .inr (.inl ⟨i,h.symm⟩)
    · exact .inl ⟨i,h.symm⟩
  | inr i =>
    rw [he] at h
    exact .inr (.inr ⟨i,h.symm⟩)

#print axioms side_cases

/-- Every neighbor supplies a corner ending at its ray, with just one
possible exception, the first boundary ray. -/
lemma incoming_or_link {v u : V} (ha : M.Adj v u) :
    (∃ c, M.p c = v ∧ M.dst c = u) ∨ (∃ i, v = M.w i ∧ u = M.w (M.s i)) := by
  obtain ⟨c,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := ha
  · rcases M.side_cases c with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · obtain ⟨h1,_,h2⟩ := M.rotate_two (M.right i)
      exact .inl ⟨_,h1.trans (M.dst_right i),h2.trans (M.src_right i)⟩
    · obtain ⟨h1,_,h2⟩ := M.rotate_two (M.left i)
      exact .inl ⟨_,h1.trans (M.src_right i).symm,h2.trans (M.dst_right i).symm⟩
    · exact .inr ⟨i,M.src_link i,M.dst_link i⟩
  · obtain ⟨h1,_,h2⟩ := M.rotate_two c
    exact .inl ⟨_,h1,h2⟩

#print axioms incoming_or_link

lemma facial_flip {x y z : V} (h : M.Facial x y z) : M.Facial x z y := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,hc,he.symm⟩

#print axioms facial_flip

lemma facial_rot {x y z : V} (h : M.Facial x y z) : M.Facial y z x := by
  obtain ⟨c,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact ⟨_,(M.rotate_one c).1,.inl (M.rotate_one c).2⟩
  · exact ⟨_,(M.rotate_two c).1,.inr (M.rotate_two c).2⟩

#print axioms facial_rot

end Mesh

namespace Walls
variable {V T I W : Type*} {M : Mesh V T I W} [Fintype V] [Fintype T] [Fintype I]
  [Fintype W] [DecidableEq V] {L : Walls M} (H : L.Tight)
include H

omit [Fintype V] H in
lemma jump_at_wall (i : W) (w : V) :
    (∑ c with M.p c = M.w i, M.jump (M.w i) w c) =
      M.angleSum (M.w i) + (M.ray (M.w i) w (M.w (M.s i)) -
        M.ray (M.w i) w (M.w (M.s.symm i))) := by
  unfold Mesh.jump
  rw [Finset.sum_add_distrib,M.drift_sum]
  congr 1
  apply Finset.sum_eq_single i
  · intro j hj hne
    exact (hne (M.distinct (Finset.mem_filter.mp hj).2)).elim
  · simp

#print axioms jump_at_wall

lemma jump_zero {v w : V} (h : M.Adj v w) {c : T × Fin 3}
    (hc : M.p c = v) (hd : M.dst c ≠ w) : M.jump v w c = 0 := by
  classical
  have hx := M.adj_dist h
  symm
  apply (M.jump_nonneg hx hc).eq_or_lt.resolve_right
  intro hpos
  have hc' := phase_lower hpos le_rfl ((M.jump_phase hx hc).trans phase_360.symm)
  let C := Finset.univ.filter (fun j => M.p j = v)
  have hnn : ∀ j ∈ C, 0 ≤ M.jump v w j := fun j hj =>
    M.jump_nonneg hx (Finset.mem_filter.mp hj).2
  rcases M.incoming_or_link h with ⟨d,hp,hw⟩|⟨i,rfl,rfl⟩
  · have hn : c ≠ d := by rintro rfl; contradiction
    have hs : ({c,d} : Finset (T × Fin 3)) ⊆ C := by
      intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
    have hk := Finset.sum_le_sum_of_subset_of_nonneg
      (f := M.jump v w) hs (fun j hj _ => hnn j hj)
    rw [Finset.sum_pair hn] at hk
    linarith only [hk.trans_lt (L.jump_sum_lt H v w),hc',M.jump_cut hx hp hw]
  · have hk := Finset.single_le_sum hnn
      (show c ∈ C from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
    unfold C at hk
    rw [jump_at_wall,M.ray_at hx] at hk
    linarith only [hc',hk,L.angle_wall H i,
      (M.ray_bounds (M.w i) (M.w (M.s i)) (M.w (M.s.symm i))).1]

#print axioms jump_zero

lemma next_gap (i : W) {w : V} (h : M.Adj (M.w i) w) (hne : M.w (M.s i) ≠ w) :
    120 ≤ M.ray (M.w i) w (M.w (M.s i)) := by
  have hx := M.adj_dist h
  rcases M.incoming_or_link h with ⟨c,hp,hw⟩|⟨j,hj,rfl⟩
  · have hk := Finset.single_le_sum
      (s := Finset.univ.filter (fun c => M.p c = M.w i))
      (f := M.jump (M.w i) w)
      (fun j h => M.jump_nonneg hx (Finset.mem_filter.mp h).2)
      (a := c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
    rw [jump_at_wall] at hk
    linarith only [hk,M.jump_cut hx hp hw,L.angle_wall H i,
      (M.ray_bounds (M.w i) w (M.w (M.s.symm i))).1]
  · obtain rfl := M.distinct hj
    contradiction

#print axioms next_gap

theorem ray_lower {v w u : V} (hw : M.Adj v w) (hu : M.Adj v u) (hne : u ≠ w) :
    30 < M.ray v w u := by
  rcases M.incoming_or_link hu with ⟨c,hp,hd⟩|⟨i,rfl,rfl⟩
  · have hj := L.jump_zero H hw hp (hd ▸ hne)
    rw [Mesh.jump,hd] at hj
    linarith only [hj,(M.angle_bound c).1,(M.ray_bounds v w (M.src c)).1]
  · linarith only [L.next_gap H i hw hne]

#print axioms ray_lower

/-- A sector of 60° or less between distinct neighbors must be a
single physical corner: two physical sectors would already exceed 60°. -/
theorem short_sector {v w u : V} (hw : M.Adj v w) (hu : M.Adj v u) (hne : u ≠ w)
    (h : M.ray v w u ≤ 60) : M.Facial v w u := by
  rcases M.incoming_or_link hu with ⟨c,hp,hd⟩|⟨i,rfl,rfl⟩
  · have hj := L.jump_zero H hw hp (hd ▸ hne)
    rw [Mesh.jump,hd] at hj
    by_cases he : M.src c = w
    · exact ⟨c,hp,.inl ⟨he,hd⟩⟩
    · have ha : M.Adj v (M.src c) := hp ▸ M.adj_src c
      linarith only [h,hj,(M.angle_bound c).1,L.ray_lower H hw ha he]
  · linarith only [h,L.next_gap H i hw hne]

#print axioms short_sector
end Walls


/-- Dot product formula for the directed principal angle, including the
case when the shorter turn is clockwise. -/
lemma ray_cosine {A B C : Point} {r : ℝ} (hx : 1 ≤ ds A B) (hy : 1 ≤ ds A C)
    (hr : phase r = dir A C / dir A B) :
    2*Real.sqrt (ds A B)*Real.sqrt (ds A C)*Real.cos (r*Real.pi/180) =
      ds A B+ds A C-ds B C := by
  have hp := Real.sqrt_pos.mpr (show 0 < ds A B by linarith)
  have hq := Real.sqrt_pos.mpr (show 0 < ds A C by linarith)
  rw [eq_div_iff (dir_ne hx)] at hr
  unfold dir phase at hr
  rw [← mul_div_assoc,div_eq_div_iff (Complex.ofReal_ne_zero.mpr hp.ne')
    (Complex.ofReal_ne_zero.mpr hq.ne')] at hr
  have h1 := congrArg Complex.re hr
  have h2 := congrArg Complex.im hr
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,vector,asComplex,
    Complex.sub_re,Complex.sub_im,mul_zero,sub_zero,zero_add] at h1 h2
  apply mul_left_cancel₀ hp.ne'
  rw [← mul_assoc,← mul_assoc,mul_left_comm (Real.sqrt (ds A B)) 2,
    Real.mul_self_sqrt (by linarith)]
  unfold ds at h1 h2 ⊢
  linarith only [congrArg (fun v => (B.1-A.1)*v) h1,congrArg (fun v => (B.2-A.2)*v) h2]

#print axioms ray_cosine

namespace Mesh
variable {V T I W : Type*} (M : Mesh V T I W)

lemma ray_reverse {v w u : V} (hw : M.Adj v w) (hu : M.Adj v u) :
    M.ray v w u ≤ 180 ∨ M.ray v u w ≤ 180 := by
  rcases le_or_gt (M.ray v w u) 180 with h|h
  · exact .inl h
  right
  have h1 := M.ray_bounds v w u
  have h2 := M.ray_bounds v u w
  have he : phase (360-M.ray v w u) = phase (M.ray v u w) := by
    rw [phase_sub,phase_360,M.ray_phase (M.adj_dist hw) (M.adj_dist hu),
      M.ray_phase (M.adj_dist hu) (M.adj_dist hw),one_div,inv_div]
  have hle := phase_lower (sub_pos.mpr h1.2) h2.2.le he
  linarith

#print axioms ray_reverse

lemma ray_short {v w u : V} (hw : M.Adj v w) (hu : M.Adj v u)
    (h1 : ds (M.coord w) (M.coord u) ≤ ds (M.coord v) (M.coord w))
    (h2 : ds (M.coord w) (M.coord u) ≤ ds (M.coord v) (M.coord u))
    (hr : M.ray v w u ≤ 180) : M.ray v w u ≤ 60 := by
  let x := ds (M.coord v) (M.coord w)
  let y := ds (M.coord v) (M.coord u)
  have hx : 1 ≤ x := M.adj_dist hw
  have hy : 1 ≤ y := M.adj_dist hu
  have hcos := ray_cosine hx hy (M.ray_phase hx hy (u := u) (w := w) (v := v))
  have hX : 0 < x := by linarith
  have hY : 0 < y := by linarith
  change ds _ _ ≤ x at h1
  change ds _ _ ≤ y at h2
  have hhalf : 1/2 ≤ Real.cos (M.ray v w u * Real.pi / 180) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*Real.sqrt x*Real.sqrt y by positivity)
    nlinarith only [h1,h2,hcos,Real.sq_sqrt hX.le,Real.sq_sqrt hY.le,
      sq_nonneg (Real.sqrt x-Real.sqrt y)]
  have hp := Real.pi_pos
  have h0 := (M.ray_bounds v w u).1
  by_contra! h
  have hlt := Real.strictAntiOn_cos
    (show Real.pi/3 ∈ Set.Icc 0 Real.pi from ⟨by linarith,by linarith⟩)
    (show M.ray v w u * Real.pi/180 ∈ Set.Icc 0 Real.pi from ⟨by positivity,by nlinarith⟩)
    (by nlinarith)
  rw [Real.cos_pi_div_three] at hlt
  exact hlt.not_ge hhalf

#print axioms ray_short
end Mesh

namespace Walls
variable {V T I W : Type*} {M : Mesh V T I W} [Fintype V] [Fintype T] [Fintype I]
  [Fintype W] [DecidableEq V] {L : Walls M} (H : L.Tight)
include H

lemma facial_shortest {v w u : V} (hw : M.Adj v w) (hu : M.Adj v u) (hwu : M.Adj w u)
    (h1 : ds (M.coord w) (M.coord u) ≤ ds (M.coord v) (M.coord w))
    (h2 : ds (M.coord w) (M.coord u) ≤ ds (M.coord v) (M.coord u)) :
    M.Facial v w u := by
  have hne : w ≠ u := by rintro rfl;exact M.adj_irrefl _ hwu
  rcases M.ray_reverse hw hu with h|h
  · exact L.short_sector H hw hu hne.symm (M.ray_short hw hu h1 h2 h)
  · rw [ds_symm (M.coord w) (M.coord u)] at h1 h2
    exact M.facial_flip (L.short_sector H hu hw hne (M.ray_short hu hw h2 h1 h))

#print axioms facial_shortest

/-- Every physical three-cycle bounds a physical face. Take a shortest
side and inspect the sector between the other two rays. -/
theorem triangle_facial {x y z : V} (hxy : M.Adj x y) (hyz : M.Adj y z) (hzx : M.Adj z x) :
    M.Facial x y z := by
  let a := ds (M.coord y) (M.coord z)
  let b := ds (M.coord z) (M.coord x)
  let c := ds (M.coord x) (M.coord y)
  have ha (h1 : a ≤ b) (h2 : a ≤ c) : M.Facial x y z := by
    apply L.facial_shortest H hxy (M.adj_symm hzx) hyz h2
    rw [ds_symm (M.coord x)];exact h1
  have hb (h1 : b ≤ a) (h2 : b ≤ c) : M.Facial x y z := by
    apply M.facial_rot
    apply M.facial_rot
    apply L.facial_shortest H hyz (M.adj_symm hxy) hzx h1
    rw [ds_symm (M.coord y)];exact h2
  have hc (h1 : c ≤ a) (h2 : c ≤ b) : M.Facial x y z := by
    apply M.facial_rot
    apply L.facial_shortest H hzx (M.adj_symm hyz) hxy h2
    rw [ds_symm (M.coord z)];exact h1
  rcases le_total a b with h|h
  · rcases le_total a c with k|k
    · exact ha h k
    · exact hc k (k.trans h)
  · rcases le_total b c with k|k
    · exact hb h k
    · exact hc (k.trans h) k

#print axioms triangle_facial
end Walls


namespace Walls
variable {V T I W : Type*} {M : Mesh V T I W} [Fintype V] [Fintype T] [Fintype I]
  [Fintype W] [DecidableEq V] {L : Walls M} (H : L.Tight)
include H

lemma edge_unique {i j : I}
    (he : (M.src (M.left i) = M.src (M.left j) ∧ M.dst (M.left i) = M.dst (M.left j)) ∨
          (M.src (M.left i) = M.dst (M.left j) ∧ M.dst (M.left i) = M.src (M.left j))) :
    i = j := by
  have hi : ∀ {b}, M.left i = M.e.symm (.inl (j,b)) → i = j := by
    intro b h
    have hz := M.e.symm.injective h
    exact (Prod.mk.inj (Sum.inl.inj hz)).1
  rcases he with ⟨hs,hd⟩|⟨hs,hd⟩
  · exact hi (b := true) (L.directed_unique H hs hd)
  · exact hi (b := false) (L.directed_unique H
      (hs.trans (M.src_right j).symm) (hd.trans (M.dst_right j).symm))

#print axioms edge_unique

/-- An unsupported edge has no common marked neighbor. -/
theorem unsupported_no_triangle {X : Finset V} {i : I} (hi : i ∈ M.unsupported X)
    {z : V} (hz : z ∈ X) (hs : M.Adj z (M.src (M.left i)))
    (hd : M.Adj z (M.dst (M.left i))) : False := by
  obtain ⟨_,_,hn,hn'⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨c,rfl,⟨h1,h2⟩|⟨h1,h2⟩⟩ := L.triangle_facial H hs (M.adj_side _) (M.adj_symm hd)
  · exact hn (L.directed_unique H h1 h2 ▸ hz)
  · have he : c = M.right i :=
      L.directed_unique H (h1.trans (M.src_right i).symm) (h2.trans (M.dst_right i).symm)
    exact hn' (he ▸ hz)

#print axioms unsupported_no_triangle

theorem unsupported_pair (x y : V) : (M.unsupported {x,y}).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi1,hi2,_,_⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨hj1,hj2,_,_⟩ := (Finset.mem_filter.mp hj).2
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi1 hi2 hj1 hj2
  have hi' := M.src_ne_dst (M.left i)
  have hj' := M.src_ne_dst (M.left j)
  apply L.edge_unique H
  grind

#print axioms unsupported_pair

theorem pair_bound {x y : V} (hxy : x ≠ y) : L.defect x + L.defect y ≤ 3 := by
  have hm := L.indicator_bound H {x,y}
  rw [Finset.sum_pair hxy] at hm
  have := L.unsupported_pair H x y
  omega

#print axioms pair_bound

theorem defect_upper (x : V) : L.defect x ≤ 3 := by
  have hm := L.indicator_bound H {x}
  rw [Finset.sum_singleton] at hm
  have hs : (M.unsupported {x}).card ≤ 1 := by
    simpa using L.unsupported_pair H x x
  omega

#print axioms defect_upper

/-- The endpoints of an unsupported edge in a marked triangle plus one
extra vertex must include the extra vertex. -/
lemma unsupported_extra {x y z u : V} (hxy : M.Adj x y) (hyz : M.Adj y z) (hzx : M.Adj z x)
    {i : I} (hi : i ∈ M.unsupported {u,x,y,z}) :
    ∃ v ∈ ({x,y,z} : Finset V),
      (M.src (M.left i) = u ∧ M.dst (M.left i) = v) ∨
      (M.src (M.left i) = v ∧ M.dst (M.left i) = u) := by
  have hs := (Finset.mem_filter.mp hi).2.1
  have hd := (Finset.mem_filter.mp hi).2.2.1
  rw [Finset.mem_insert] at hs hd
  have hn := M.src_ne_dst (M.left i)
  rcases hs with hs|hs <;> rcases hd with hd|hd
  · exact (hn (hs.trans hd.symm)).elim
  · exact ⟨_,hd,.inl ⟨hs,rfl⟩⟩
  · exact ⟨_,hs,.inr ⟨rfl,hd⟩⟩
  · have h1 := L.unsupported_no_triangle H hi (show x ∈ ({u,x,y,z} : Finset V) by simp)
    have h2 := L.unsupported_no_triangle H hi (show y ∈ ({u,x,y,z} : Finset V) by simp)
    have h3 := L.unsupported_no_triangle H hi (show z ∈ ({u,x,y,z} : Finset V) by simp)
    have h4 := M.adj_symm hxy
    have h5 := M.adj_symm hyz
    have h6 := M.adj_symm hzx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs hd
    exfalso
    grind

#print axioms unsupported_extra

theorem unsupported_triangle {x y z : V} (hxy : M.Adj x y) (hyz : M.Adj y z) (hzx : M.Adj z x)
    (u : V) : (M.unsupported {u,x,y,z}).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨v,hv,he⟩ := L.unsupported_extra H hxy hyz hzx hi
  obtain ⟨w,hw,hf⟩ := L.unsupported_extra H hxy hyz hzx hj
  by_cases hvw : v = w
  · apply L.edge_unique H
    grind
  have hwu : M.Adj w u := by
    exact ⟨M.left j,hf.symm⟩
  have hwv : M.Adj w v := by
    have h4 := M.adj_symm hxy
    have h5 := M.adj_symm hyz
    have h6 := M.adj_symm hzx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv hw
    grind
  exfalso
  apply L.unsupported_no_triangle H hi (Finset.mem_insert_of_mem hw)
  · rcases he with h|h <;> rw [h.1] <;> assumption
  · rcases he with h|h <;> rw [h.2] <;> assumption

#print axioms unsupported_triangle

theorem marked_triangle {x y z : V} (hxy : M.Adj x y) (hyz : M.Adj y z) (hzx : M.Adj z x)
    (u : V) : ∑ v ∈ ({u,x,y,z} : Finset V), L.defect v ≤ 3 := by
  have h1 := L.unsupported_triangle H hxy hyz hzx u
  have h2 := L.indicator_bound H {u,x,y,z}
  omega

#print axioms marked_triangle
end Walls


namespace Walls
variable {V T I W : Type*} {M : Mesh V T I W} [Fintype V] [Fintype T] [Fintype I]
  [Fintype W] [DecidableEq V] {L : Walls M} (H : L.Tight)

omit [Fintype I] [Fintype W] in
lemma positive_outside {X : Finset V} (hp : 4 ≤ posExcess L.defect)
    (hx : ∀ v ∈ X, 0 < L.defect v) (hs : ∑ v ∈ X, L.defect v ≤ 3) :
    ∃ v, v ∉ X ∧ 0 < L.defect v := by
  by_contra! h
  have he : ∑ v ∈ X, L.defect v = posExcess L.defect := by
    calc
      _ = ∑ v ∈ X, max (L.defect v) 0 := Finset.sum_congr rfl fun v hv =>
        (max_eq_left (hx v hv).le).symm
      _ = _ := Finset.sum_subset (Finset.subset_univ X) fun v _ hv => max_eq_right (h v hv)
  omega

#print axioms positive_outside

include H

theorem no_triple (hp : 4 ≤ posExcess L.defect) (x : V) : L.defect x ≤ 2 := by
  by_contra! h
  have h3 := L.defect_upper H x
  obtain ⟨y,hy,hy'⟩ := positive_outside (X := {x}) hp
    (by simpa using (show 0 < L.defect x by omega)) (by simpa using h3)
  have hn : y ≠ x := by simpa using hy
  have hpair := L.pair_bound H hn
  omega

#print axioms no_triple

theorem double_unique {x y : V} (hx : 2 ≤ L.defect x) (hy : 2 ≤ L.defect y) : x = y := by
  by_contra h
  have := L.pair_bound H h
  omega

#print axioms double_unique

/-- Corollary 4.2. With at least four units of excess the positive
vertices cannot contain a triangle. -/
theorem triangle_free (hp : 4 ≤ posExcess L.defect) {x y z : V}
    (hx : 0 < L.defect x) (hy : 0 < L.defect y) (hz : 0 < L.defect z)
    (hxy : M.Adj x y) (hyz : M.Adj y z) (hzx : M.Adj z x) : False := by
  have h0 : ∑ v ∈ ({x,y,z} : Finset V), L.defect v ≤ 3 := by
    simpa using L.marked_triangle H hxy hyz hzx x
  have hpos : ∀ v ∈ ({x,y,z} : Finset V), 0 < L.defect v := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  obtain ⟨u,hu,hu'⟩ := positive_outside hp hpos h0
  have hb := L.marked_triangle H hxy hyz hzx u
  have hn : x ≠ y := by rintro rfl; exact M.adj_irrefl _ hxy
  have hn' : y ≠ z := by rintro rfl; exact M.adj_irrefl _ hyz
  have hn'' : x ≠ z := by rintro rfl; exact M.adj_irrefl _ hzx
  rw [Finset.sum_insert hu,Finset.sum_insert (by simp [hn,hn'']),Finset.sum_pair hn'] at hb
  omega

#print axioms triangle_free
end Walls

namespace Mesh
variable {V T I W : Type*} (M : Mesh V T I W)

lemma adj_wall (i : W) : M.Adj (M.w i) (M.w (M.s i)) := by
  rw [← M.src_link,← M.dst_link]
  exact M.adj_side _

#print axioms adj_wall

lemma adj_prev (i : W) : M.Adj (M.w i) (M.w (M.s.symm i)) := by
  have h := M.adj_symm (M.adj_wall (M.s.symm i))
  rwa [Equiv.apply_symm_apply] at h

#print axioms adj_prev

variable [DecidableEq V]

/-- Signed marking, used to test an independent set against a separated
set of negative vertices. -/
def signedMark (X Y : Finset V) (v : V) := mark X v - mark Y v

lemma signed_range (X Y : Finset V) (v : V) : -1 ≤ signedMark X Y v ∧ signedMark X Y v ≤ 1 := by
  unfold signedMark
  constructor <;> linarith [(mark_range X v).1,(mark_range X v).2,
    (mark_range Y v).1,(mark_range Y v).2]

#print axioms signed_range

lemma signed_positive {X Y : Finset V} {v : V} (hv : 0 < signedMark X Y v) : v ∈ X := by
  by_contra h
  simp [signedMark,mark,h] at hv
  split at hv <;> linarith

#print axioms signed_positive

lemma signed_negative {X Y : Finset V} {v : V} (hv : signedMark X Y v < 0) : v ∈ Y := by
  by_contra h
  simp [signedMark,mark,h] at hv
  split at hv <;> linarith

#print axioms signed_negative

lemma signed_tests {X Y : Finset V}
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ M.Adj x y)
    (sep : ∀ x ∈ X, ∀ y ∈ Y, ¬ M.Adj x y)
    (opp : ∀ i, M.p (M.left i) ∈ Y → M.p (M.right i) ∉ Y) :
    M.testFace (signedMark X Y) ∧ M.testEdge (signedMark X Y) ∧
    ∀ x y, M.Adj x y → max 0 (signedMark X Y x - signedMark X Y y) ≤ 1 := by
  let a := signedMark X Y
  have ha (v : V) : -1 ≤ a v ∧ a v ≤ 1 := signed_range _ _ _
  have hn {v w : V} (h : 0 < a v) (had : M.Adj v w) : a w = 0 := by
    have h1 := signed_positive h
    rcases lt_trichotomy (a w) 0 with h2|h2|h2
    · exact (sep v h1 w (signed_negative h2) had).elim
    · exact h2
    · exact (ind v h1 w (signed_positive h2) had).elim
  have hdrop (x y : V) (had : M.Adj x y) : max 0 (a x-a y) ≤ 1 := by
    apply max_le (by norm_num)
    rcases le_or_gt (a x) 0 with h|h
    · linarith [(ha y).1]
    · rw [hn h had,sub_zero];exact (ha x).2
  refine ⟨?_,?_,hdrop⟩
  · intro c
    have h1 := le_max_right (0:ℝ) (a (M.src c)-a (M.p c))
    have h2 := le_max_right (0:ℝ) (a (M.dst c)-a (M.p c))
    change a (M.src c)+a (M.dst c)-2*a (M.p c) ≤ 2
    linarith only [h1,h2,hdrop _ _ (M.adj_symm (M.adj_src c)),
      hdrop _ _ (M.adj_symm (M.adj_dst c))]
  · intro i
    let s := M.src (M.left i)
    let t := M.dst (M.left i)
    let l := M.p (M.left i)
    let r := M.p (M.right i)
    have hsl : M.Adj s l := M.adj_symm (M.adj_src _)
    have htl : M.Adj t l := M.adj_symm (M.adj_dst _)
    have hsr : M.Adj s r := by
      unfold s r
      rw [← M.dst_right]
      exact M.adj_symm (M.adj_dst _)
    have htr : M.Adj t r := by
      unfold t r
      rw [← M.src_right]
      exact M.adj_symm (M.adj_src _)
    have hst : M.Adj s t := M.adj_side _
    change a s + a t - a l - a r ≤ 1
    rcases le_or_gt (a s) 0 with hs|hs
    · rcases le_or_gt (a t) 0 with ht|ht
      · rcases le_or_gt 0 (a l) with hl|hl
        · linarith only [hs,ht,hl,(ha r).1]
        · have hr : 0 ≤ a r := by
            by_contra! h
            exact opp i (signed_negative hl) (signed_negative h)
          linarith only [hs,ht,hr,(ha l).1]
      · linarith only [(ha t).2,hs,hn ht htl,hn ht htr]
    · linarith only [(ha s).2,hn hs hst,hn hs hsl,hn hs hsr]

#print axioms signed_tests
end Mesh

namespace Walls
variable {V T I W : Type*} {M : Mesh V T I W} [Fintype V] [Fintype T] [Fintype I]
  [Fintype W] [DecidableEq V] {L : Walls M} (H : L.Tight)
include H

/-- Lemma 4.3 for the actual incidences. The opposite-pair hypothesis
is explicit and is needed when both ends have weight zero. -/
theorem independent_negative {X Y : Finset V}
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ M.Adj x y)
    (sep : ∀ x ∈ X, ∀ y ∈ Y, ¬ M.Adj x y)
    (opp : ∀ i, M.p (M.left i) ∈ Y → M.p (M.right i) ∉ Y) :
    (∑ v ∈ X, L.defect v) - (∑ v ∈ Y, L.defect v) ≤ 3 := by
  obtain ⟨hf,he,hd⟩ := M.signed_tests ind sep opp
  have hw : L.testWall (Mesh.signedMark X Y) := by
    intro i _
    linarith only [hd _ _ (M.adj_wall i),hd _ _ (M.adj_prev i)]
  have h := L.eq41 H hf he hw
  have hv : (∑ v ∈ X, (L.defect v:ℝ)) - (∑ v ∈ Y, (L.defect v:ℝ)) < 10/3 := by
    simpa [Mesh.signedMark,Mesh.mark,sub_mul,Finset.sum_sub_distrib,Finset.sum_filter] using h
  have hi : (∑ v ∈ X, L.defect v) - (∑ v ∈ Y, L.defect v) < 4 := by
    exact_mod_cast (show (∑ v ∈ X, (L.defect v:ℝ)) - (∑ v ∈ Y, (L.defect v:ℝ)) < 4
      by linarith)
  omega

#print axioms independent_negative

theorem negative_neighbor {X : Finset V} (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ M.Adj x y)
    (hs : 3 ≤ ∑ v ∈ X, L.defect v) {z : V} (hz : L.defect z < 0) :
    ∃ v ∈ X, M.Adj v z := by
  by_contra! h
  have hh := L.independent_negative H (Y := {z}) ind (by simpa using h)
    (by
      intro i hi hj
      simp only [Finset.mem_singleton] at hi hj
      exact M.opposite_ne i (hi.trans hj.symm))
  rw [Finset.sum_singleton] at hh
  omega

#print axioms negative_neighbor
end Walls

end
end ErdosOlerCore.Delaunay
