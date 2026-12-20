import EarScalar
import DiskMetricBridge

/-!
# Interior estimates in Propositions 9.2 and 9.3

A physical pair is a pair of metric triangles with a common diagonal and
the Delaunay opposite-angle inequality. The constructors from disk faces
supply these data in either orientation. Length coordinates x, y, z are
squared, t is four times ordinary area, and all angles are in degrees.
The zigzag and fan estimates use the weighted deviations of their actual
vertex angle sums, including the center of the fan.
-/

namespace ErdosOlerCore.Delaunay.Triangle

open Real

variable {x y z t : ℝ} (h : Triangle x y z t)

include h

theorem ear_angle_lower : 30 ≤ deg x y z := by
  unfold deg
  rw [le_div_iff₀ pi_pos]
  linarith only [h.rad_bounds.1]

#print axioms ear_angle_lower

theorem ear_area : bConst * earSin (deg x y z) * (√y * √z) = t / √3 := by
  have hy : 0 < y := by linarith [h.hy]
  have hz : 0 < z := by linarith [h.hz]
  unfold bConst earSin
  rw [show deg x y z * π / 180 = rad x y z by unfold deg; field_simp,
    h.trig.2,sqrt_mul hy.le]
  field_simp

#print axioms ear_area

theorem ear_radius : √x ≤ 2*earSin (deg x y z) := by
  have hx : 0 < x := by linarith [h.hx]
  have hy : 0 < y := by linarith [h.hy]
  have hz : 0 < z := by linarith [h.hz]
  have ht := h.ht
  unfold earSin
  rw [show deg x y z * π / 180 = rad x y z by unfold deg; field_simp,
    h.trig.2,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hsq : (√x * √(y*z))^2 ≤ t^2 := by
    rw [mul_pow,sq_sqrt hx.le,sq_sqrt (by positivity)]
    linarith only [h.radius]
  linarith only [le_of_sq_le_sq hsq ht.le]

#print axioms ear_radius

theorem ear_law : (√x)^2 = (√y)^2+(√z)^2-2*√y*√z*earCos (deg x y z) := by
  rw [sq_sqrt (by linarith [h.hx]),sq_sqrt (by linarith [h.hy]),
    sq_sqrt (by linarith [h.hz])]
  unfold earCos
  linarith only [h.angle_cos]

#print axioms ear_law

theorem ear_acute (ha : deg x y z ≤ 90) : (√x)^2 ≤ (√y)^2+(√z)^2 := by
  have hc := Ear.cos_nonneg (by linarith [h.ear_angle_lower]) ha
  rw [h.ear_law]
  exact sub_le_self _ (by positivity)

#print axioms ear_acute

theorem ear_triangle :
    EarTriangle (√x) (√y) (√z) (deg x y z) (deg y x z) (deg z x y) (t / √3) := by
  have hh := h.flip.swap
  refine ⟨by simpa using sqrt_le_sqrt h.hx,by simpa using sqrt_le_sqrt h.hy,
    by simpa using sqrt_le_sqrt h.hz,h.ear_angle_lower,h.swap.ear_angle_lower,hh.ear_angle_lower,
    ?_,h.ear_area.symm,h.swap.ear_area.symm,hh.ear_area.symm,h.ear_acute,h.swap.ear_acute,
    hh.ear_acute,?_⟩
  · unfold deg
    rw [← add_div,← add_div,div_eq_iff pi_pos.ne']
    linarith only [h.rad_sum]
  · unfold heron3
    rw [div_pow,sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),sq_sqrt (by linarith [h.hx]),
      sq_sqrt (by linarith [h.hy]),sq_sqrt (by linarith [h.hz])]
    linarith only [h.area]

#print axioms ear_triangle

end ErdosOlerCore.Delaunay.Triangle

namespace ErdosOlerCore.Patch
open Delaunay Real
noncomputable section

/-- One triangle along a diagonal of squared length z. The sides of
squared lengths x and y meet the first and second endpoints respectively. -/
structure Bank where
  x : ℝ
  y : ℝ
  z : ℝ
  t : ℝ
  metric : Delaunay.Triangle z x y t

namespace Bank

def ofFace {K S : Set Point} {F : Finset Face} (D : Disk K S F) {f : Face} (hf : f ∈ F) :
    Bank := ⟨ds f.a f.c,ds f.b f.c,ds f.a f.b,turn f.a f.b f.c,D.triangle hf⟩

variable (b : Bank)

def flip : Bank := ⟨b.y,b.x,b.z,b.t,b.metric.flip⟩

def apex := deg b.z b.x b.y
def first := deg b.x b.z b.y
def second := deg b.y b.z b.x
def U := b.t/√3 - 1
def px := pFn b.x b.first
def py := pFn b.y b.second

theorem flip_apex : b.flip.apex = b.apex := deg_flip _ _ _

#print axioms flip_apex

theorem excess : earExcess b.apex (√b.x) (√b.y) = b.U := by
  unfold U earExcess apex
  rw [b.metric.ear_area]

#print axioms excess

theorem triangle :
    EarTriangle (√b.x) (√b.y) (√b.z) b.first b.second b.apex
      (earExcess b.apex (√b.x) (√b.y)+1) := by
  rw [b.excess]
  unfold U
  rw [sub_add_cancel]
  exact b.metric.ear_triangle.swap.flip

#print axioms triangle

theorem sum : b.apex + b.first + b.second = 180 := b.metric.ear_triangle.sum

#print axioms sum

theorem angle_cap : b.apex ≤ 120 := by
  linarith [b.sum,b.triangle.ha,b.triangle.hb]

#print axioms angle_cap

theorem x_sq : (√b.x)^2 = b.x := sq_sqrt (by linarith [b.metric.hy])

#print axioms x_sq

theorem y_sq : (√b.y)^2 = b.y := sq_sqrt (by linarith [b.metric.hz])

#print axioms y_sq

end Bank

/-- Quadrilateral ABCD with diagonal BD. On the left x=AB² and y=AD²,
on the right x=CD² and y=BC². -/
structure PhysicalPair where
  left : Bank
  right : Bank
  shared : left.z = right.z
  delaunay : left.apex + right.apex ≤ 180

namespace PhysicalPair

def ofDisk {K S : Set Point} {F : Finset Face} (D : Disk K S F)
    {f g : Face} (hf : f ∈ F) (hg : g ∈ F) (ha : g.a=f.b) (hb : g.b=f.a) :
    PhysicalPair where
  left := Bank.ofFace D hf
  right := Bank.ofFace D hg
  shared := by
    change ds f.a f.b = ds g.a g.b
    rw [ha,hb,ds_symm]
  delaunay := D.opposite_angles hf hg ha hb

variable (p : PhysicalPair)

def mirror : PhysicalPair where
  left := p.left.flip
  right := p.right.flip
  shared := p.shared
  delaunay := by rw [Bank.flip_apex,Bank.flip_apex]; exact p.delaunay

def a := p.left.apex
def b := p.left.second + p.right.first
def c := p.right.apex
def d := p.left.first + p.right.second
def slope := earSlope p.a p.c
def U := p.left.U + p.right.U
def R := p.left.px - Hsq p.left.x + p.right.py + p.right.px

theorem sum : p.a+p.b+p.c+p.d = 360 := by
  unfold a b c d
  linarith only [p.left.sum,p.right.sum]

#print axioms sum

theorem interior :
    5/3*(p.c-60)+p.slope*(p.b-120)+p.R ≤ 100*p.U := by
  have hr := p.right.triangle
  have hl := p.left.metric.ear_law
  have hrl := p.right.metric.ear_law
  rw [← p.shared] at hr
  change (√p.right.z)^2 = (√p.right.x)^2 + (√p.right.y)^2 -
      2*√p.right.x*√p.right.y*earCos p.right.apex at hrl
  rw [← p.shared] at hrl
  have h := lemma_9_1 p.left.triangle hr p.delaunay p.left.metric.ear_radius hl hrl
  unfold EarBound at h
  rw [p.left.excess,p.right.excess,p.left.x_sq,p.right.x_sq,p.right.y_sq] at h
  unfold slope U R a b c Bank.px Bank.py
  linarith only [h]

#print axioms interior

end PhysicalPair

namespace Bank

variable (b : Bank)

def mixedSlope := if 60 < b.apex then (2/3 : ℝ) else 0
def mixedLength := √b.z - 1

theorem mixedLength_nonneg : 0 ≤ b.mixedLength :=
  sub_nonneg.mpr b.triangle.hz

#print axioms mixedLength_nonneg

theorem mixed_chord (hc : 60 ≤ b.apex) :
    4/3*(b.apex-60) ≤ 110*b.mixedLength := by
  have hc' := b.angle_cap
  have h := Ear.sin_mix (by norm_num : (0 : ℝ) ≤ 30) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 60) (by norm_num)
    (by linarith : 0 ≤ (120-b.apex)/60) (by linarith : 0 ≤ (b.apex-60)/60) (by ring)
  rw [show (120-b.apex)/60*30+(b.apex-60)/60*60=b.apex/2 by ring,
    Ear.sin_thirty,Ear.sin_sixty] at h
  have hs : 19/11 ≤ √3 := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),sqrt_nonneg 3]
  have hd := (ear_diagonal b.triangle.hx b.triangle.hy b.triangle.hz hc hc'
    b.metric.ear_law).2
  unfold mixedLength
  linarith only [h,hd,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hc)]

#print axioms mixed_chord

/-- Equation (9.8), for a physical BCO next to a virtual ABO. -/
theorem mixed_interior :
    5/3*(b.apex-60) + b.mixedSlope*(b.first-60) + b.py + b.px ≤
      100*b.U + 110*b.mixedLength := by
  have ht := b.triangle
  unfold mixedSlope px py
  split
  next hc =>
    have h := ear_9_4 hc.le ht.ha ht.hb ht.sum ht.hx ht.hy ht.sine_rule
      (by norm_num : (0 : ℝ) ≤ 2/3) le_rfl
    rw [b.excess,b.x_sq,b.y_sq] at h
    linarith only [h,b.mixed_chord hc.le,ear_sin_lower hc.le b.angle_cap]
  next hc =>
    have h := ht.double
    rw [b.excess,b.x_sq,b.y_sq] at h
    linarith only [h,hc,b.mixedLength_nonneg]

#print axioms mixed_interior

end Bank

/-- The three possibilities for a pair ABCO in a fan. -/
inductive Block where
  | physical (p : PhysicalPair)
  | mixed (right : Bank)
  | virtual

namespace Block

def a : Block → ℝ
  | .physical p => p.a
  | .mixed _ | .virtual => 60

def b : Block → ℝ
  | .physical p => p.b
  | .mixed r => 60 + r.first
  | .virtual => 120

def c : Block → ℝ
  | .physical p => p.c
  | .mixed r => r.apex
  | .virtual => 60

def d : Block → ℝ
  | .physical p => p.d
  | .mixed r => 60 + r.second
  | .virtual => 120

def slope : Block → ℝ
  | .physical p => p.slope
  | .mixed r => r.mixedSlope
  | .virtual => 2/3

def U : Block → ℝ
  | .physical p => p.U
  | .mixed r => r.U
  | .virtual => 0

def R : Block → ℝ
  | .physical p => p.R
  | .mixed r => r.py + r.px
  | .virtual => 0

def J : Block → ℝ
  | .mixed r => r.mixedLength
  | _ => 0

variable (p : Block)

theorem sum : p.a+p.b+p.c+p.d = 360 := by
  cases p with
  | physical q => exact q.sum
  | mixed r =>
    simp only [a,b,c,d]
    linarith only [r.sum]
  | virtual => norm_num [a,b,c,d]

#print axioms sum

theorem interior :
    5/3*(p.c-60)+p.slope*(p.b-120)+p.R ≤ 100*p.U + 110*p.J := by
  cases p with
  | physical q => simpa only [c,slope,b,R,U,J,mul_zero,add_zero] using q.interior
  | mixed r =>
    simp only [c,slope,b,R,U,J]
    linarith only [r.mixed_interior]
  | virtual => norm_num [c,slope,b,R,U,J]

#print axioms interior

theorem slope_cases : p.slope = 0 ∨ p.slope = 2/3 := by
  cases p with
  | physical q =>
    simp only [slope,PhysicalPair.slope,earSlope]
    split <;> simp
  | mixed r =>
    simp only [slope,Bank.mixedSlope]
    split <;> simp
  | virtual => simp [slope]

#print axioms slope_cases

theorem J_nonneg : 0 ≤ p.J := by
  cases p with
  | physical _ | virtual => exact le_rfl
  | mixed r => exact r.mixedLength_nonneg

#print axioms J_nonneg

end Block

/-- The two quadrilaterals ABCD and DEFA of a zigzag. Their boundaries
are read in the same cyclic order. No convexity at the shared ends is required. -/
structure Zigzag where
  p : PhysicalPair
  q : PhysicalPair

namespace Zigzag

variable (X : Zigzag)

def U := X.p.U + X.q.U
def R := X.p.R + X.q.R
def weight : Fin 6 → ℝ := ![5/3,5/3-X.p.slope,0,5/3,5/3-X.q.slope,0]
def nu : Fin 6 → ℝ :=
  ![X.p.a+X.q.d, X.p.b, X.p.c, X.q.a+X.p.d, X.q.b, X.q.c]
def Sext := ∑ i, X.weight i * (X.nu i - 120)

theorem total_angles : ∑ i, X.nu i = 720 := by
  simp [Fin.sum_univ_succ,nu]
  linarith only [X.p.sum,X.q.sum]

#print axioms total_angles

theorem Sext_eq : X.Sext =
    5/3*(120-X.p.c)+X.p.slope*(120-X.p.b) +
    (5/3*(120-X.q.c)+X.q.slope*(120-X.q.b)) := by
  simp [Sext,Fin.sum_univ_succ,weight,nu]
  linarith only [X.p.sum,X.q.sum]

#print axioms Sext_eq

/-- The patch side of Proposition 9.2, with all four triangle surpluses. -/
theorem interior : 200 - X.Sext + X.R ≤ 100*X.U := by
  rw [X.Sext_eq]
  unfold U R
  linarith only [X.p.interior,X.q.interior]

#print axioms interior

theorem contradiction {E₀ Wstar : ℝ} (hsplit : E₀ = X.U + Wstar) (hE : E₀ < 2)
    (hext : X.Sext ≤ 100*Wstar+X.R) : False :=
  prop_9_2_zigzag_contradiction hsplit hE hext X.interior

#print axioms contradiction

end Zigzag

/-- Read the link as C₀, Bp, A₀, Bq, C₁, Br, A₁, Bs. The proof works
for any choice of physical, mixed, and virtual blocks. -/
structure Fan where
  p : Block
  q : Block
  r : Block
  s : Block

namespace Fan

def full (p q r s : PhysicalPair) : Fan :=
  ⟨.physical p,.physical q,.physical r,.physical s⟩

/-- Figure 9: physical upper arc, virtual lower-right pair, mixed lower-left pair. -/
def wall (p q : PhysicalPair) (b : Bank) : Fan :=
  ⟨.physical p,.physical q,.virtual,.mixed b⟩

variable (X : Fan)

def U := X.p.U + X.q.U + X.r.U + X.s.U
def R := X.p.R + X.q.R + X.r.R + X.s.R
def J := X.p.J + X.q.J + X.r.J + X.s.J
def center := X.p.d + X.q.d + X.r.d + X.s.d
def weight : Fin 8 → ℝ :=
  ![0,5/3-X.p.slope,5/3,5/3-X.q.slope,0,5/3-X.r.slope,5/3,5/3-X.s.slope]
def mu : Fin 8 → ℝ := ![180,120,120,120,180,120,120,120]
def nu : Fin 8 → ℝ :=
  ![X.p.c+X.s.c, X.p.b, X.p.a+X.q.a, X.q.b, X.q.c+X.r.c, X.r.b, X.r.a+X.s.a, X.s.b]
def Sext := (∑ i, X.weight i * (X.nu i - mu i)) + 5/3*(X.center-360)

theorem full_J (p q r s : PhysicalPair) : (full p q r s).J = 0 := by
  simp [J,full,Block.J]

#print axioms full_J

theorem wall_J (p q : PhysicalPair) (b : Bank) : (wall p q b).J = √b.z-1 := by
  simp [J,wall,Block.J,Bank.mixedLength]

#print axioms wall_J

theorem J_nonneg : 0 ≤ X.J := by
  unfold J
  linarith only [X.p.J_nonneg,X.q.J_nonneg,X.r.J_nonneg,X.s.J_nonneg]

#print axioms J_nonneg

theorem total_deviation : (∑ i, (X.nu i - mu i)) + (X.center-360) = 0 := by
  simp [Fin.sum_univ_succ,nu,mu,center]
  linarith only [X.p.sum,X.q.sum,X.r.sum,X.s.sum]

#print axioms total_deviation

/-- The common 5/3 can be subtracted from every weight. The center
term cancels without an independent zero-inclination assumption. -/
theorem Sext_eq : X.Sext =
    5/3*((180-(X.p.c+X.s.c))+(180-(X.q.c+X.r.c))) +
      X.p.slope*(120-X.p.b) + X.q.slope*(120-X.q.b) +
      X.r.slope*(120-X.r.b) + X.s.slope*(120-X.s.b) := by
  have h := X.total_deviation
  simp [Sext,Fin.sum_univ_succ,nu,mu,weight] at h ⊢
  linarith only [h]

#print axioms Sext_eq

/-- Equation (9.9), including the mixed spoke allowance on a wall. -/
theorem interior : 200 - X.Sext + X.R ≤ 100*X.U + 110*X.J := by
  rw [X.Sext_eq]
  unfold U R J
  linarith only [X.p.interior,X.q.interior,X.r.interior,X.s.interior]

#print axioms interior

theorem contradiction {E₀ Wstar : ℝ} (hsplit : E₀ = X.U + Wstar) (hE : E₀ < 2)
    (hext : X.Sext ≤ 100*Wstar-110*X.J+X.R) : False :=
  prop_9_3_fan_contradiction hsplit hE hext X.interior

#print axioms contradiction

end Fan

end
end ErdosOlerCore.Patch

namespace ErdosOlerCore.Patch
open Delaunay Real
noncomputable section

namespace Bank

/-- At a physical CO spoke shared by two right banks the opposite
angles are the two B angles, and the two x sides coincide. -/
structure Opposed (p q : Bank) : Prop where
  shared : p.x = q.x
  angles : p.first + q.first ≤ 180

theorem Opposed.symm {p q : Bank} (h : Opposed p q) : Opposed q p :=
  ⟨h.shared.symm,by linarith only [h.angles]⟩

#print axioms Opposed.symm

theorem first_cap (p : Bank) : p.first ≤ 120 := by
  linarith only [p.sum,p.triangle.hb,p.triangle.hg]

#print axioms first_cap

theorem second_cap (p : Bank) : p.second ≤ 120 := by
  linarith only [p.sum,p.triangle.ha,p.triangle.hg]

#print axioms second_cap

theorem first_cosine (p : Bank) (h : p.first > 90) :
    2+2*sin ((p.first-90)*π/180) ≤ p.x := p.metric.swap.cosine h

#print axioms first_cosine

theorem second_cosine (p : Bank) (h : p.second > 90) :
    2+2*sin ((p.second-90)*π/180) ≤ p.y := p.metric.flip.swap.cosine h

#print axioms second_cosine

theorem Opposed.nonneg {p q : Bank} (h : Opposed p q) : 0 ≤ p.px + q.px := by
  unfold px
  rw [h.shared]
  exact p_pair_nonneg p.first_cap q.first_cap h.angles
    (fun hh => h.shared ▸ p.first_cosine hh) q.first_cosine

#print axioms Opposed.nonneg

theorem opposed_of_disk {K S : Set Point} {F : Finset Face} (D : Disk K S F)
    {f g : Face} (hf : f ∈ F) (hg : g ∈ F) (ho : g.b=f.a) (hc : g.c=f.c) :
    Opposed (ofFace D hf) (ofFace D hg).flip := by
  constructor
  · change ds f.a f.c = ds g.b g.c
    rw [ho,hc]
  · have h := D.opposite_angles (D.rotate _ (D.rotate _ hf)) (D.rotate _ hg) ho hc
    change deg (ds f.c f.a) (ds f.c f.b) (ds f.a f.b) +
      deg (ds g.b g.c) (ds g.b g.a) (ds g.c g.a) ≤ 180 at h
    rw [ds_symm f.c f.a,ds_symm f.c f.b,deg_flip _ (ds f.b f.c),
      ds_symm g.b g.a,ds_symm g.c g.a] at h
    exact h

#print axioms opposed_of_disk

end Bank

/-- Contribution of the two link edges AB and BC. -/
def PhysicalPair.linkCost (p : PhysicalPair) := p.left.px - Hsq p.left.x + p.right.py

theorem Zigzag.rim_eq (X : Zigzag) :
    X.R = X.p.linkCost + X.p.right.px + X.q.linkCost + X.q.right.px := by
  unfold R PhysicalPair.R PhysicalPair.linkCost
  ring

#print axioms Zigzag.rim_eq

namespace Fan

/-- For an interior fan all four CO incidences cancel in pairs. -/
theorem full_rim (p q r s : PhysicalPair)
    (h₁ : p.right.Opposed s.right) (h₂ : q.right.Opposed r.right) :
    p.linkCost + q.linkCost + r.linkCost + s.linkCost ≤ (full p q r s).R := by
  simp only [full,R,Block.R,PhysicalPair.R,PhysicalPair.linkCost]
  linarith only [h₁.nonneg,h₂.nonneg]

#print axioms full_rim

/-- At a wall the mixed bank b retains BC. Its CO spoke is paired with
the left physical pair. The remaining CO on q is a separate wall edge. -/
theorem wall_rim (p q : PhysicalPair) (b : Bank) (h : p.right.Opposed b) :
    p.linkCost + q.linkCost + b.py + q.right.px ≤ (wall p q b).R := by
  simp only [wall,R,Block.R,PhysicalPair.R,PhysicalPair.linkCost]
  linarith only [h.nonneg]

#print axioms wall_rim

theorem full_interior (p q r s : PhysicalPair)
    (h₁ : p.right.Opposed s.right) (h₂ : q.right.Opposed r.right) :
    200 - (full p q r s).Sext + (p.linkCost + q.linkCost + r.linkCost + s.linkCost) ≤
      100*(full p q r s).U := by
  have h := (full p q r s).interior
  rw [full_J] at h
  linarith only [h,full_rim p q r s h₁ h₂]

#print axioms full_interior

theorem wall_interior (p q : PhysicalPair) (b : Bank) (h : p.right.Opposed b) :
    200 - (wall p q b).Sext + (p.linkCost + q.linkCost + b.py + q.right.px) ≤
      100*(wall p q b).U + 110*(√b.z - 1) := by
  have h' := (wall p q b).interior
  rw [wall_J] at h'
  linarith only [h',wall_rim p q b h]

#print axioms wall_interior

end Fan

end
end ErdosOlerCore.Patch
