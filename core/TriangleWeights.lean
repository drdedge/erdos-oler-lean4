import DiskEdges

/-!
# The local angle estimate of Wang–Yue–Zeng, Appendix E

Angles are in degrees, sides are squared lengths, and B is area in units
of a unit equilateral triangle. The input faces are ordered by side.

* `lemma_3_2_sine_rule` uses positive circumradius at most one, ordered
  positive angles summing to 180°, and a shortest side at least one.
* `lemma_3_2` takes metric identities and weak endpoint bounds.
* `lemma_3_1_metric` sums the local estimate on a disk with paired edges.

The short-side case uses separate concavity with explicit second
derivatives. The mixed case uses two chords through 18° and polynomial
bounds on the capped area, avoiding the derivatives in (E.5)–(E.6).
-/
namespace ErdosOlerCore

noncomputable section

/-- The weighted left side L in (3.5), before the edge corrections. -/
def faceL (a b c α β γ x y z : ℝ) : ℝ :=
  a * (60 - α) + b * (60 - β) + c * (60 - γ) +
  (1 - max 0 (b + c - 2*a)) * Hsq x +
  (1 - max 0 (a + c - 2*b)) * Hsq y +
  (1 - max 0 (a + b - 2*c)) * Hsq z

/-- Face constraints (3.2), indexed by the opposite vertex. -/
def FaceAdmissible (a b c : ℝ) : Prop :=
  b + c - 2*a ≤ 2 ∧ a + c - 2*b ≤ 2 ∧ a + b - 2*c ≤ 2

variable {a b c α β γ x y z M : ℝ}

/-- The four potentially active nonzero tests in (E.1) suffice for ordered angles. -/
theorem faceL_le_of_tests (hw : FaceAdmissible a b c)
    (hs : α + β + γ = 180) (hab : α ≤ β) (hbc : β ≤ γ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (h0 : 0 ≤ M)
    (hba : 2*(β - α)/3 - 2*Hsq y ≤ M)
    (hca : 2*(γ - α)/3 - 2*Hsq z ≤ M)
    (ha : 2*(60 - α) - 2*(Hsq y + Hsq z) ≤ M)
    (hb : 2*(60 - β) - 2*(Hsq x + Hsq z) ≤ M) :
    faceL a b c α β γ x y z ≤ Hsq x + Hsq y + Hsq z + M := by
  obtain ⟨h1,h2,h3⟩ := hw
  have nn : ∀ {u : ℝ}, 1 ≤ u → 0 ≤ Hsq u := by
    intro u hu
    exact mul_nonneg (by norm_num) (le_min (by linarith) (by norm_num))
  have hX := nn hx
  have hY := nn hy
  have hZ := nn hz
  have h := extreme_weight_reduction (t1 := α) (t2 := β) (t3 := γ)
    (H1 := Hsq x) (H2 := Hsq y) (H3 := Hsq z) (by ring) h1 h2 h3
  dsimp only at h
  have h' := le_trans h (show _ ≤ M from by
    simp only [max_le_iff]
    norm_num only [max_def, ite_true, ite_false]
    repeat' apply And.intro
    all_goals linarith only [hs,hab,hbc,h0,hba,hca,ha,hb,hX,hY,hZ])
  unfold faceL
  linarith only [h', congrArg (fun t => (a+b+c)*t) hs]

#print axioms faceL_le_of_tests

lemma bConst_bounds : 1154/1000 ≤ bConst ∧ bConst ≤ 1155/1000 := by
  have h : 0 < Real.sqrt 3 := by positivity
  unfold bConst
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

#print axioms bConst_bounds

lemma gPlus_zero : gPlus 0 = 0 := by
  unfold gPlus gFn
  simp only [zero_mul, zero_div, Real.cos_zero, mul_one, add_zero]
  exact max_eq_left (by linarith [bConst_bounds.1])

#print axioms gPlus_zero

lemma pFn_le (x θ : ℝ) : pFn x θ ≤ 45 * min 1 (max 0 (x-2)) := by
  let v := min 1 (max 0 (x-2))
  have h0 : 0 ≤ v := le_min (by norm_num) (le_max_left _ _)
  have h1 : v ≤ 1 := min_le_left _ _
  change pFn x θ ≤ 45*v
  unfold pFn
  split
  · linarith [gPlus_nonneg (θ-90)]
  next ht =>
    let u := Real.arcsin ((1/2)*v)
    have hp := Real.pi_pos
    have hu : 0 ≤ u := Real.arcsin_nonneg.mpr (by positivity)
    have hu' : u ≤ Real.pi/6 := by
      rw [← Real.arcsin_sin (show -(Real.pi/2) ≤ Real.pi/6 by linarith)
        (show Real.pi/6 ≤ Real.pi/2 by linarith), Real.sin_pi_div_six]
      exact Real.arcsin_le_arcsin (by linarith)
    have hd : u*180/Real.pi ≤ 30 := by rw [div_le_iff₀ hp]; linarith
    refine le_trans (gPlus_mono_on (le_min (by linarith) (by positivity))
      (min_le_right _ _) hd) ?_
    apply le_trans (gPlus_chord (by positivity) hd)
    rw [show u*180/Real.pi*Real.pi/180 = u by field_simp]
    unfold u
    rw [Real.sin_arcsin (by linarith) (by linarith)]
    linarith

#print axioms pFn_le

lemma pFn_le_zero (hx : x ≤ 2) (θ : ℝ) : pFn x θ ≤ 0 := by
  have h := pFn_le x θ
  rwa [max_eq_left (by linarith), min_eq_right (by norm_num), mul_zero] at h

#print axioms pFn_le_zero

lemma pFn_obtuse (hg : 90 ≤ γ) (z : ℝ) : pFn z γ = -gPlus (γ-90) := by
  rcases hg.eq_or_lt with rfl | h
  · have h : 0 ≤ Real.arcsin ((1/2)*min 1 (max 0 (z-2))) := by
      apply Real.arcsin_nonneg.mpr
      exact mul_nonneg (by norm_num) (le_min (by norm_num) (le_max_left _ _))
    simp only [pFn, gt_iff_lt, lt_self_iff_false, ite_false, sub_self, neg_zero, min_eq_left (show 0 ≤ Real.arcsin ((1/2)*min 1 (max 0 (z-2))) *
      180 / Real.pi by positivity), gPlus_zero]
  · exact ite_eq_left h

#print axioms pFn_obtuse

/-- The two-sided estimate needed on boundary edges. -/
theorem abs_pFn_le {θ : ℝ} (ht : θ ≤ 120)
    (hcos : θ > 90 → 2 + 2*Real.sin ((θ-90)*Real.pi/180) ≤ x) :
    |pFn x θ| ≤ 45 * min 1 (max 0 (x-2)) := by
  refine abs_le.mpr ⟨?_,pFn_le _ _⟩
  by_cases h : θ > 90
  · rw [pFn_obtuse h.le, neg_le_neg_iff]
    have hp := Real.pi_pos
    have hu : 0 ≤ (θ-90)*Real.pi/180 := by
      have : 0 ≤ θ-90 := by linarith
      positivity
    have hv : (θ-90)*Real.pi/180 ≤ Real.pi/6 := by nlinarith
    have hs := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ hv
    rw [Real.sin_pi_div_six] at hs
    have hv' : 2 * Real.sin ((θ-90)*Real.pi/180) ≤ min 1 (max 0 (x-2)) :=
      le_min (by linarith) (le_max_of_le_right (by linarith [hcos h]))
    linarith [gPlus_chord (show 0 ≤ θ-90 by linarith) (by linarith)]
  · unfold pFn
    rw [ite_eq_right h]
    exact le_trans (neg_nonpos.mpr (mul_nonneg (by norm_num)
      (le_min (by norm_num) (le_max_left _ _)))) (gPlus_nonneg _)

#print axioms abs_pFn_le

/-- Difference of angles from the two smaller sides via the sine rule.
The coarse coefficient 30 suffices, including for (E.2). -/
lemma angle_spread_of_sine_rule (hs : α+β+γ = 180) (ha : 30 ≤ α)
    (hab : α ≤ β) (hg : 90 ≤ γ) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hsin : Real.sqrt x * Real.sin (β*Real.pi/180) =
      Real.sqrt y * Real.sin (α*Real.pi/180)) :
    β-α ≤ 30*(y-1) := by
  let d := (β*Real.pi/180-α*Real.pi/180)/2
  let m := (β*Real.pi/180+α*Real.pi/180)/2
  have hp := Real.pi_gt_three
  have hd : 0 ≤ d := by unfold d; nlinarith
  have hd' : d < Real.pi/2 := by unfold d; nlinarith
  have hm : 0 ≤ m := by unfold m; nlinarith
  have hm' : m ≤ Real.pi/4 := by unfold m; nlinarith
  have htm := Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith, by linarith⟩ ⟨by linarith,by linarith⟩ hm'
  rw [Real.tan_pi_div_four, Real.tan_eq_sin_div_cos,
    div_le_iff₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩),one_mul] at htm
  have hcd : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith,hd'⟩
  have hcm : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hs' : (Real.sqrt y + Real.sqrt x) * (Real.sin (β*Real.pi/180) -
      Real.sin (α*Real.pi/180)) = (Real.sqrt y - Real.sqrt x) *
      (Real.sin (β*Real.pi/180) + Real.sin (α*Real.pi/180)) := by linarith
  rw [Real.sin_sub_sin, Real.sin_add_sin] at hs'
  have hr : 0 ≤ Real.sqrt y - Real.sqrt x := sub_nonneg.mpr (Real.sqrt_le_sqrt hxy)
  have ht : Real.tan d * (Real.sqrt y + Real.sqrt x) ≤ Real.sqrt y - Real.sqrt x := by
    rw [Real.tan_eq_sin_div_cos,div_mul_eq_mul_div,div_le_iff₀ hcd]
    apply le_of_mul_le_mul_right _ hcm
    change (Real.sqrt y + Real.sqrt x) * (2 * Real.sin d * Real.cos m) =
      (Real.sqrt y - Real.sqrt x) * (2 * Real.sin m * Real.cos d) at hs'
    linarith only [hs',mul_le_mul_of_nonneg_left htm (mul_nonneg hr hcd.le)]
  have hX : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hY : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt (hx.trans hxy)
  have hu : 2*d ≤ Real.sqrt y - Real.sqrt x := by
    nlinarith only [ht,Real.le_tan hd hd',hd,hX,hY]
  have hX' := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hY' := Real.sq_sqrt (show 0 ≤ y by linarith)
  have hv : 4*d ≤ y-1 := by
    nlinarith only [hu,hX',hY',hx,mul_nonneg hr (show 0 ≤ Real.sqrt y+Real.sqrt x-2 by linarith)]
  unfold d at hv
  nlinarith only [hv,hp,hab]

#print axioms angle_spread_of_sine_rule

lemma sqrt_growth (hx : 1 ≤ x) (hx' : x ≤ 2) :
    1 + 413/1000*(x-1) ≤ Real.sqrt x := by
  apply (Real.le_sqrt (by linarith) (by linarith)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')]

#print axioms sqrt_growth

lemma sqrt_product_growth (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    1 + 413/1000*(x+y-2) ≤ Real.sqrt x * Real.sqrt y := by
  have hX := sqrt_growth hx (hxy.trans hy)
  have hY := sqrt_growth (hx.trans hxy) hy
  nlinarith [mul_nonneg (show 0 ≤ Real.sqrt x - 1 by linarith)
    (show 0 ≤ Real.sqrt y - 1 by linarith)]

#print axioms sqrt_product_growth

lemma faceL_obtuse_short (hw : FaceAdmissible a b c)
    (hs : α+β+γ = 180) (ha : 30 ≤ α) (hab : α ≤ β) (hg : 90 ≤ γ)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) (hz : 2 ≤ z)
    (hsin : Real.sqrt x * Real.sin (β*Real.pi/180) =
      Real.sqrt y * Real.sin (α*Real.pi/180)) :
    faceL a b c α β γ x y z ≤ 15 + (γ-90) + 25*(x+y-2) := by
  have hX : Hsq x = 15*(x-1) := by unfold Hsq; rw [min_eq_left (by linarith)]
  have hY : Hsq y = 15*(y-1) := by unfold Hsq; rw [min_eq_left (by linarith)]
  have hZ : Hsq z = 15 := by unfold Hsq; rw [min_eq_right (by linarith),mul_one]
  have hd := angle_spread_of_sine_rule hs ha hab hg hx hxy hsin
  apply le_trans (faceL_le_of_tests (M := (γ-90)+(β-α)/3) hw hs hab
    (by linarith) hx (hx.trans hxy) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith))
  linarith

#print axioms faceL_obtuse_short

/-- The right endpoint of the nonobtuse interpolation, including virtual sides. -/
theorem right_margin (hw : FaceAdmissible a b c)
    (hs : α+β+90 = 180) (ha : 30 ≤ α) (hab : α ≤ β)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2)
    (hsin : Real.sqrt x * Real.sin (β*Real.pi/180) =
      Real.sqrt y * Real.sin (α*Real.pi/180)) :
    45/2*(x+y-2) ≤ 100*(bConst*Real.sqrt x*Real.sqrt y - 1)
      - faceL a b c α β 90 x y (x+y) := by
  have h := faceL_obtuse_short hw hs ha hab le_rfl hx hxy hy
    (show 2 ≤ x+y by linarith) hsin
  have hB := mul_le_mul_of_nonneg_right bConst_bounds.1
    (show 0 ≤ Real.sqrt x * Real.sqrt y by positivity)
  linarith only [h,hB,sqrt_product_growth hx hxy hy,hx,hxy]

#print axioms right_margin

variable {B : ℝ}

/-- Lower area estimate with the correction at the largest angle absorbed. -/
lemma obtuse_area (hg : 90 ≤ γ) (hg' : γ ≤ 120)
    (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hB : B = bConst * Real.sqrt x * Real.sqrt y * Real.sin (γ*Real.pi/180)) :
    15 + (γ-90) + 100*(Real.sqrt x * Real.sqrt y - 1)
      ≤ 100*(B-1) + gPlus (γ-90) := by
  let t := (γ-90)*Real.pi/180
  have hp := Real.pi_pos
  have ht : 0 ≤ t := by unfold t; nlinarith
  have ht' : t ≤ Real.pi/6 := by unfold t; nlinarith
  have hcos := Real.strictAntiOn_cos.antitoneOn
    ⟨ht,by linarith⟩ ⟨by linarith,by linarith⟩ ht'
  rw [Real.cos_pi_div_six] at hcos
  have hbc : 1 ≤ bConst * Real.cos t := by
    unfold bConst
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  have hX : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hY : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy
  have hxy := one_le_mul_of_one_le_of_one_le hX hY
  have hs : Real.sin (γ*Real.pi/180) = Real.cos t := by
    rw [show γ*Real.pi/180 = Real.pi/2 + t by unfold t; ring,Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul, add_zero]
  rw [hB,hs]
  have hg0 : 115 + (γ-90) - 100*bConst*Real.cos t ≤ gPlus (γ-90) := le_max_right _ _
  linarith only [hg0,mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hxy)]

#print axioms obtuse_area

lemma sqrt_product_long (hx : 1 ≤ x) (hx' : x ≤ 2) (hy : 2 ≤ y) (hy' : y ≤ 3) :
    25 + 15*(x-1) + 45*(y-2) ≤ 100*(Real.sqrt x * Real.sqrt y - 1) := by
  have hX := sqrt_growth hx hx'
  have hY : 14/10+3/10*(y-2) ≤ Real.sqrt y := by
    apply (Real.le_sqrt (by linarith) (by linarith)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')]
  linarith [mul_nonneg (show 0 ≤ Real.sqrt x - 1 by linarith)
    (show 0 ≤ Real.sqrt y - 1 by linarith)]

#print axioms sqrt_product_long

/-- Lemma 3.2 for all obtuse and right triangles. The conditions on z express
the cosine rule inequality and the diameter bound. -/
theorem lemma_3_2_obtuse (hw : FaceAdmissible a b c)
    (hs : α+β+γ = 180) (ha : 30 ≤ α) (hab : α ≤ β) (hg : 90 ≤ γ)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hz : x+y ≤ z) (hz' : z ≤ 4)
    (hsin : Real.sqrt x * Real.sin (β*Real.pi/180) =
      Real.sqrt y * Real.sin (α*Real.pi/180))
    (hB : B = bConst * Real.sqrt x * Real.sqrt y * Real.sin (γ*Real.pi/180)) :
    faceL a b c α β γ x y z + pFn x α + pFn y β + pFn z γ ≤ 100*(B-1) := by
  have harea := obtuse_area hg (by linarith) hx (hx.trans hxy) hB
  have hpx := pFn_le_zero (show x ≤ 2 by linarith) α
  rw [pFn_obtuse hg]
  rcases le_total y 2 with hy|hy
  · have hL := faceL_obtuse_short hw hs ha hab hg hx hxy hy (by linarith : 2 ≤ z) hsin
    linarith only [harea,hpx,hL,pFn_le_zero hy β,sqrt_product_growth hx hxy hy,hx,hxy]
  · have hX : Hsq x = 15*(x-1) := by unfold Hsq; rw [min_eq_left (by linarith)]
    have hY : Hsq y = 15 := by unfold Hsq; rw [min_eq_right (by linarith),mul_one]
    have hZ : Hsq z = 15 := by unfold Hsq; rw [min_eq_right (by linarith),mul_one]
    have hL := faceL_le_of_tests (M := γ-90+10) hw hs hab
      (by linarith) hx (hx.trans hxy) (show 1 ≤ z by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hpy := pFn_le y β
    rw [max_eq_right (by linarith),min_eq_right (by linarith)] at hpy
    have hlow := sqrt_product_long hx (by linarith) hy (by linarith)
    linarith only [harea,hpx,hpy,hL,hX,hY,hZ,hlow]

#print axioms lemma_3_2_obtuse

/-- Appendix E, (E.3). -/
lemma faceL_nonobtuse_long (hw : FaceAdmissible a b c)
    (hs : α+β+γ = 180) (ha : 30 ≤ α) (hab : α ≤ β) (hbc : β ≤ γ) (hg : γ ≤ 90)
    (hx : 1 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) :
    faceL a b c α β γ x y z ≤ Hsq x + 30 + max 0 (10-2*(90-γ)/3) := by
  have hX : 0 ≤ Hsq x := mul_nonneg (by norm_num) (le_min (by linarith) (by norm_num))
  have hY : Hsq y = 15 := by unfold Hsq; rw [min_eq_right (by linarith),mul_one]
  have hZ : Hsq z = 15 := by unfold Hsq; rw [min_eq_right (by linarith),mul_one]
  have hm := le_max_right (0:ℝ) (10-2*(90-γ)/3)
  have hm' := le_max_left (0:ℝ) (10-2*(90-γ)/3)
  have hL := faceL_le_of_tests hw hs hab hbc hx (by linarith : 1 ≤ y)
    (by linarith : 1 ≤ z) hm' (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

#print axioms faceL_nonobtuse_long

/-- Heron's quadratic, in units of 3B². -/
def heron3 (x y z : ℝ) := 4*x*y - (x+y-z)^2

/-- Comparing two nonobtuse triples coordinatewise compares their areas.
Polarization avoids separate differential arguments at the capped sides. -/
lemma heron3_mono {X Y Z : ℝ}
    (hx : X ≤ x) (hy : Y ≤ y) (hz : Z ≤ z)
    (h1 : x ≤ y+z) (h2 : y ≤ x+z) (h3 : z ≤ x+y)
    (h4 : X ≤ Y+Z) (h5 : Y ≤ X+Z) (h6 : Z ≤ X+Y) :
    heron3 X Y Z ≤ heron3 x y z := by
  unfold heron3
  linarith only [
    mul_nonneg (sub_nonneg.mpr hx) (add_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h4)),
    mul_nonneg (sub_nonneg.mpr hy) (add_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h5)),
    mul_nonneg (sub_nonneg.mpr hz) (add_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h6))]

#print axioms heron3_mono

/-- On [2,3]³, bound Heron's quadratic by the sum and spread of the sides.
This gives the desired affine lower bound without an interpolation argument. -/
lemma heron3_large_cube (hx : 2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ 3) :
    3*((45*(x+y+z)-115)/100)^2 ≤ heron3 x y z := by
  have hd : (x-y)^2 + (y-z)^2 + (z-x)^2 ≤ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz),
      mul_nonneg (show 0 ≤ z-x by linarith) (show 0 ≤ 1-(z-x) by linarith)]
  have hu : (x+y+z)^2 - 4 ≥ 9*((45*(x+y+z)-115)/100)^2 := by
    nlinarith only [hx,hxy,hyz,hz, mul_nonneg (show 0 ≤ x+y+z-6 by linarith)
      (show 0 ≤ 9-(x+y+z) by linarith)]
  unfold heron3
  linarith only [hu,hd]

#print axioms heron3_large_cube

lemma pFn_le_cap (hx : 2 ≤ x) (θ : ℝ) : pFn x θ ≤ 45*(min x 3-2) := by
  have h := pFn_le x θ
  rw [max_eq_right (by linarith)] at h
  rcases le_total x 3 with h'|h'
  · rw [min_eq_left h']
    linarith [min_le_right (1:ℝ) (x-2)]
  · rw [min_eq_right h']
    linarith [min_le_left (1:ℝ) (x-2)]

#print axioms pFn_le_cap

/-- Lemma 3.2 on the nonobtuse sector with all squared sides at least two. -/
theorem lemma_3_2_large (hw : FaceAdmissible a b c)
    (hs : α+β+γ = 180) (ha : 30 ≤ α) (hab : α ≤ β) (hbc : β ≤ γ) (hg : γ ≤ 90)
    (hx : 2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x+y)
    (hB : 0 ≤ B) (harea : 3*B^2 = heron3 x y z) :
    faceL a b c α β γ x y z + pFn x α + pFn y β + pFn z γ ≤ 100*(B-1) := by
  have hL := faceL_nonobtuse_long hw hs ha hab hbc hg
    (show 1 ≤ x by linarith) (hx.trans hxy) (hx.trans (hxy.trans hyz))
  have hX : Hsq x = 15 := by unfold Hsq; rw [min_eq_right (by linarith),mul_one]
  have hm : max 0 (10-2*(90-γ)/3) ≤ 10 := max_le (by norm_num) (by linarith)
  have hu : 2 ≤ min x 3 := le_min hx (by norm_num)
  have huv := min_le_min_right (3:ℝ) hxy
  have hvw := min_le_min_right (3:ℝ) hyz
  have hw' := min_le_right z (3:ℝ)
  have hmono := heron3_mono (min_le_left x (3:ℝ)) (min_le_left y (3:ℝ))
    (min_le_left z (3:ℝ)) (by linarith) (by linarith) hz
    (by linarith) (by linarith) (by linarith)
  have hlow := (heron3_large_cube hu huv hvw hw').trans hmono
  have hsq : (45*(min x 3 + min y 3 + min z 3)-115)/100 ≤ B := by
    nlinarith only [hlow,harea,hB]
  linarith only [hL,hX,hm,hsq,pFn_le_cap hx α,pFn_le_cap (hx.trans hxy) β,
    pFn_le_cap (hx.trans (hxy.trans hyz)) γ]

#print axioms lemma_3_2_large

namespace Interp

/-- Metric nonobtuse region. -/
structure Region (x y z : ℝ) : Prop where
  hx : 1 ≤ x
  hy : 1 ≤ y
  hz : 1 ≤ z
  xle : x ≤ y+z
  yle : y ≤ x+z
  zle : z ≤ x+y

def C (x y z : ℝ) := Real.sqrt (heron3 x y z)

/-- Cotangent coordinates avoid differentiating inverse cosine at endpoints.
The argument of arctangent is the cotangent of the angle opposite x. -/
def angle (x y z : ℝ) := 90 - (180 / Real.pi) * Real.arctan ((y+z-x)/C x y z)

lemma C_swap (x y z : ℝ) : C x y z = C y x z := by
  unfold C heron3
  congr 1
  ring

#print axioms C_swap

lemma C_flip (x y z : ℝ) : C x y z = C x z y := by
  unfold C heron3
  congr 1
  ring

#print axioms C_flip

lemma angle_flip (x y z : ℝ) : angle x y z = angle x z y := by
  unfold angle
  rw [C_flip x,add_comm y z]

#print axioms angle_flip

lemma Region.swap (h : Region x y z) : Region y x z := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  constructor <;> linarith

#print axioms Region.swap

lemma Region.flip (h : Region x y z) : Region x z y := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  constructor <;> linarith

#print axioms Region.flip

lemma Region.pos (h : Region x y z) : 0 < heron3 x y z := by
  have hmono := heron3_mono h.hx h.hy h.hz h.xle h.yle h.zle
    (by norm_num) (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (by norm_num [heron3]) hmono

#print axioms Region.pos

lemma Region.Cpos (h : Region x y z) : 0 < C x y z := Real.sqrt_pos.mpr h.pos

#print axioms Region.Cpos

lemma Region.Csq (h : Region x y z) : C x y z ^ 2 = 4*y*z - (y+z-x)^2 := by
  unfold C
  rw [Real.sq_sqrt h.pos.le]
  unfold heron3
  ring

#print axioms Region.Csq

lemma Region.Cderiv (h : Region x y z) :
    HasDerivAt (fun v => C v y z) ((y+z-x)/C x y z) x := by
  have hp : HasDerivAt (fun v => heron3 v y z) (2*(y+z-x)) x := by
    unfold heron3
    convert ((((hasDerivAt_id' x).const_mul 4).mul_const y).sub
      ((((hasDerivAt_id' x).add_const y).sub_const z).pow 2)) using 1
    ring
  convert hp.sqrt h.pos.ne' using 1 <;> try rfl
  unfold C
  ring

#print axioms Region.Cderiv

lemma Region.angle_deriv (h : Region x y z) :
    HasDerivAt (fun v => angle v y z) ((180 / Real.pi)/C x y z) x := by
  have hq := (((hasDerivAt_id' x).const_sub (y+z)).div h.Cderiv h.Cpos.ne')
  have hq' := (((Real.hasDerivAt_arctan _).comp x hq).const_mul (180/Real.pi)).const_sub 90
  convert hq' using 1 <;> try rfl
  simp only [Pi.div_apply]
  have hc := h.Cpos
  have hp : 0 < 1 + ((y+z-x)/C x y z)^2 := by positivity
  field_simp
  ring

#print axioms Region.angle_deriv

lemma Region.angle_deriv_other (h : Region x y z) :
    HasDerivAt (fun v => angle y v z)
      (-(180 / Real.pi)*(1+(y-z)/x)/(2*C x y z)) x := by
  have hq := ((((hasDerivAt_id' x).add_const z).sub_const y).div h.Cderiv h.Cpos.ne')
  have hq' := (((Real.hasDerivAt_arctan _).comp x hq).const_mul (180/Real.pi)).const_sub 90
  unfold angle
  simp_rw [C_swap y]
  convert hq' using 1 <;> try rfl
  simp only [Pi.div_apply]
  have hc := h.Cpos
  have hx : 0 < x := by linarith [h.hx]
  have hp : 0 < 1 + ((x+z-y)/C x y z)^2 := by positivity
  field_simp
  rw [h.Csq]
  ring

#print axioms Region.angle_deriv_other

def slope (d e x y z : ℝ) :=
  (100/Real.sqrt 3*(y+z-x) - 180/Real.pi*(d+e/x)) / C x y z

def curvature (d e x y z : ℝ) :=
  (-400/Real.sqrt 3*y*z + 180/Real.pi*((d+e/x)*(y+z-x) + e/x*(C x y z^2/x))) /
    C x y z^3

lemma Region.slope_deriv (h : Region x y z) (d e : ℝ) :
    HasDerivAt (fun v => slope d e v y z) (curvature d e x y z) x := by
  have hx : 0 < x := by linarith [h.hx]
  have hc := h.Cpos
  have h1 := (((hasDerivAt_id' x).const_sub (y+z)).const_mul (100/Real.sqrt 3))
  have h2 := ((((hasDerivAt_const x e).div (hasDerivAt_id' x) hx.ne').const_add d).const_mul
    (180/Real.pi))
  convert (h1.sub h2).div h.Cderiv hc.ne' using 1 <;> try rfl
  simp only [Pi.div_apply, Pi.sub_apply, curvature]
  field_simp
  rw [h.Csq]
  ring

#print axioms Region.slope_deriv

lemma Region.curvature_bound (h : Region x y z) :
    (1+(y-z)/x)*(y+z-x) + (y-z)/x*(C x y z^2/x) ≤ 4*y*z := by
  obtain ⟨hx,hy,hz,h1,h2,h3⟩ := h
  have hx' : 0 < x := by linarith
  let w := (y-z)/x
  have hw : w*x = y-z := div_mul_cancel₀ _ hx'.ne'
  have hw' : w ≤ 1 := (div_le_iff₀ hx').mpr (by linarith)
  change (1+w)*(y+z-x)+w*(C x y z^2/x) ≤ _
  rcases le_total w 0 with hn|hp
  · have hu : y+z-x ≤ y*z := by nlinarith
    have hv : 0 ≤ C x y z^2/x := by positivity
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hv]
  · have hC := (show Region x y z from ⟨hx,hy,hz,h1,h2,h3⟩).Csq
    have hu : y+z-x ≤ 2*z := by linarith
    have hv : C x y z^2/x ≤ 4*z := by
      apply (div_le_iff₀ hx').mpr
      nlinarith [sq_nonneg (x+z-y)]
    have hy' : 1+w ≤ y := by nlinarith
    calc
      _ ≤ (1+w)*(2*z)+w*(4*z) :=
        add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
          (mul_le_mul_of_nonneg_left hv hp)
      _ ≤ 4*y*z := by nlinarith [mul_le_mul_of_nonneg_right hy' (show 0 ≤ z by linarith)]

#print axioms Region.curvature_bound

lemma Region.curvature_nonpos (h : Region x y z) {d e : ℝ}
    (hde : (d = -2 ∧ e = 0) ∨ (d = 1 ∧ e = y-z)) :
    curvature d e x y z ≤ 0 := by
  have hy : 0 < y := by linarith [h.hy]
  have hz : 0 < z := by linarith [h.hz]
  have hu : (d+e/x)*(y+z-x) + e/x*(C x y z^2/x) ≤ 4*y*z := by
    rcases hde with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp only [zero_div, add_zero, zero_mul]
      linarith [h.xle, mul_pos hy hz]
    · exact h.curvature_bound
  have hk : 180/Real.pi*4 ≤ 400/Real.sqrt 3 := by
    have hk' : 180/Real.pi ≤ 115/2 := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_d2]
    have hb := bConst_bounds.1
    unfold bConst at hb
    rw [div_eq_mul_inv 2] at hb
    rw [div_eq_mul_inv 400]
    linarith
  unfold curvature
  rw [neg_div]
  apply div_nonpos_of_nonpos_of_nonneg _ (pow_nonneg h.Cpos.le _)
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 180/Real.pi by positivity),
    mul_le_mul_of_nonneg_right hk (mul_pos hy hz).le]

#print axioms Region.curvature_nonpos

variable {l r : ℝ}

/-- The three possible single-vertex choices of normalized weights give
concave functions on every coordinate segment in the nonobtuse region. -/
lemma concave_component (hreg : ∀ u ∈ Set.Icc l r, Region u y z) {f : ℝ → ℝ} {d e : ℝ}
    (hde : (d = -2 ∧ e = 0) ∨ (d = 1 ∧ e = y-z))
    (hf : ∀ u ∈ Set.Icc l r, HasDerivAt f (slope d e u y z) u) :
    ConcaveOn ℝ (Set.Icc l r) f := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc l r)
    (f' := fun u => slope d e u y z) (f'' := fun u => curvature d e u y z)
  · exact fun u hu => (hf u hu).continuousAt.continuousWithinAt
  · exact fun u hu => (hf u (interior_subset hu)).hasDerivWithinAt
  · exact fun u hu => ((hreg u (interior_subset hu)).slope_deriv d e).hasDerivWithinAt
  · exact fun u hu => (hreg u (interior_subset hu)).curvature_nonpos hde

#print axioms concave_component

lemma concave_first (hreg : ∀ u ∈ Set.Icc l r, Region u y z) :
    ConcaveOn ℝ (Set.Icc l r)
      (fun u => 100/Real.sqrt 3*C u y z + 2*angle u y z) := by
  apply concave_component hreg (d := -2) (e := 0) (.inl ⟨rfl,rfl⟩)
  intro u hu
  have h := hreg u hu
  convert (h.Cderiv.const_mul (100/Real.sqrt 3)).add (h.angle_deriv.const_mul 2)
    using 1
  unfold slope
  ring

#print axioms concave_first

lemma concave_second (hreg : ∀ u ∈ Set.Icc l r, Region u y z) :
    ConcaveOn ℝ (Set.Icc l r)
      (fun u => 100/Real.sqrt 3*C u y z + 2*angle y u z) := by
  apply concave_component hreg (d := 1) (e := y-z) (.inr ⟨rfl,rfl⟩)
  intro u hu
  have h := hreg u hu
  convert (h.Cderiv.const_mul (100/Real.sqrt 3)).add (h.angle_deriv_other.const_mul 2)
    using 1
  unfold slope
  ring

#print axioms concave_second

def gap (a b c x y z : ℝ) :=
  100/Real.sqrt 3*C x y z - 100 -
    faceL a b c (angle x y z) (angle y x z) (angle z x y) x y z

/-- A uniform lower bound on 100(B−1)−L for weights normalized to sum to two. -/
def cert (x y z m : ℝ) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c = 2 → m ≤ gap a b c x y z

lemma cert.swap (h : cert x y z M) : cert y x z M := by
  intro a b c ha hb hc hs
  have h' := h b a c hb ha hc (by linarith)
  unfold gap faceL at *
  rw [C_swap y,angle_flip z,add_comm a b]
  linarith only [h']

#print axioms cert.swap

lemma cert.flip (h : cert x y z M) : cert x z y M := by
  intro a b c ha hb hc hs
  have h' := h a c b ha hc hb (by linarith)
  unfold gap faceL at *
  rw [C_flip x,angle_flip x,add_comm b c]
  linarith only [h']

#print axioms cert.flip

lemma gap_chord (hreg : ∀ u ∈ Set.Icc l r, Region u y z)
    (hlr : l ≤ r) (hh : r ≤ 2 ∨ 2 ≤ l)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a+b+c = 2) :
    s*gap a b c l y z + t*gap a b c r y z ≤ gap a b c (s*l+t*r) y z := by
  have hl : l ∈ Set.Icc l r := ⟨le_rfl,hlr⟩
  have hr : r ∈ Set.Icc l r := ⟨hlr,le_rfl⟩
  have h1 := (concave_first hreg).2 hl hr hs ht hst
  have h2 := (concave_second hreg).2 hl hr hs ht hst
  have h3 := (concave_second (y := z) (z := y)
    (fun u hu => (hreg u hu).flip)).2 hl hr hs ht hst
  simp only [smul_eq_mul] at h1 h2 h3
  simp only [C_flip _ z y] at h3
  have hl' : l ≤ s*l+t*r := by linarith only [congrArg (fun v => v*l) hst, mul_le_mul_of_nonneg_left hlr ht]
  have hr' : s*l+t*r ≤ r := by linarith only [congrArg (fun v => v*r) hst, mul_le_mul_of_nonneg_left hlr hs]
  have haff : Hsq (s*l+t*r) = s*Hsq l+t*Hsq r := by
    unfold Hsq
    rcases hh with hh|hh
    · rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith)]
      linarith
  unfold gap faceL
  rw [haff]
  have hk := congrArg (fun v => v * (100/Real.sqrt 3*C (s*l+t*r) y z -
      (s*(100/Real.sqrt 3*C l y z)+t*(100/Real.sqrt 3*C r y z)))) habc
  have hm := congrArg (fun v => v * (100 + a*(60-angle l y z) + b*(60-angle y l z) +
      c*(60-angle z l y) + (1-max 0 (a+c-2*b))*Hsq y + (1-max 0 (a+b-2*c))*Hsq z +
      a*angle l y z+b*angle y l z+c*angle z l y)) hst
  linarith only [hk,hm,mul_le_mul_of_nonneg_left h1 ha,
    mul_le_mul_of_nonneg_left h2 hb,mul_le_mul_of_nonneg_left h3 hc]

#print axioms gap_chord

lemma cert_interp (hreg : ∀ u ∈ Set.Icc l r, Region u y z)
    (hxl : l ≤ x) (hxr : x ≤ r) (hh : r ≤ 2 ∨ 2 ≤ l)
    {k m : ℝ} (hl : cert l y z (k*l+m)) (hr : cert r y z (k*r+m)) :
    cert x y z (k*x+m) := by
  have hx : x ∈ segment ℝ l r := by
    rw [segment_eq_Icc (hxl.trans hxr)]
    exact ⟨hxl,hxr⟩
  obtain ⟨s,t,hs,ht,hst,he⟩ := hx
  simp only [smul_eq_mul] at he
  intro a b c ha hb hc habc
  rw [← he]
  apply le_trans _ (gap_chord hreg (hxl.trans hxr) hh hs ht hst ha hb hc habc)
  linarith only [mul_le_mul_of_nonneg_left (hl a b c ha hb hc habc) hs,
    mul_le_mul_of_nonneg_left (hr a b c ha hb hc habc) ht,congrArg (fun v => v*m) hst]

#print axioms cert_interp

lemma cert_of_tests (hs : angle x y z + angle y x z + angle z x y = 180)
    (hab : angle x y z ≤ angle y x z) (hbc : angle y x z ≤ angle z x y)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hba : 2*(angle y x z - angle x y z)/3 ≤ 2*Hsq y)
    (hca : 2*(angle z x y - angle x y z)/3 ≤ 2*Hsq z)
    (ha : 2*(60 - angle x y z) ≤ 2*(Hsq y + Hsq z))
    (hb : 2*(60 - angle y x z) ≤ 2*(Hsq x + Hsq z))
    (harea : M + Hsq x + Hsq y + Hsq z ≤ 100/Real.sqrt 3*C x y z - 100) :
    cert x y z M := by
  intro a b c h1 h2 h3 hsum
  have hw : FaceAdmissible a b c := by unfold FaceAdmissible; constructor <;> [linarith; constructor <;> linarith]
  have hL := faceL_le_of_tests hw hs hab hbc hx hy hz (M := 0) le_rfl
    (sub_nonpos.mpr hba) (sub_nonpos.mpr hca) (sub_nonpos.mpr ha) (sub_nonpos.mpr hb)
  unfold gap
  linarith only [hL,harea]

#print axioms cert_of_tests

lemma cert_diag (hx : 1 ≤ x) (hm : M + 3*Hsq x ≤ 100*x - 100) : cert x x x M := by
  have hx' : 0 < x := by linarith
  have hc : C x x x = Real.sqrt 3*x := by
    unfold C heron3
    rw [show 4*x*x-(x+x-x)^2 = 3*x^2 by ring,Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hx'.le]
  have hang : angle x x x = 60 := by
    unfold angle
    rw [hc,show (x+x-x)/(Real.sqrt 3*x) = (Real.sqrt 3)⁻¹ by field_simp; ring,
      Real.arctan_inv_sqrt_three]
    field_simp
    ring
  have hH : 0 ≤ Hsq x := mul_nonneg (by norm_num) (le_min (by linarith) (by norm_num))
  apply cert_of_tests (by linarith) le_rfl le_rfl hx hx hx
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hc,show 100/Real.sqrt 3*(Real.sqrt 3*x) = 100*x by field_simp]
  linarith

#print axioms cert_diag

lemma C_right (hx : 0 < x) (_hy : 0 < y) :
    C x y (x+y) = 2*Real.sqrt x*Real.sqrt y := by
  unfold C heron3
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero,Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by norm_num)]
  norm_num

#print axioms C_right

lemma angle_right (hx : 0 < x) (hy : 0 < y) :
    angle x y (x+y) = 90 - 180/Real.pi*Real.arctan (Real.sqrt y / Real.sqrt x) := by
  unfold angle
  rw [C_right hx hy]
  congr 3
  field_simp
  nlinarith [Real.sq_sqrt hy.le]

#print axioms angle_right

lemma sin_right (hx : 0 < x) (hy : 0 < y) :
    Real.sin (angle x y (x+y)*Real.pi/180) = Real.sqrt x / Real.sqrt (x+y) := by
  rw [angle_right hx hy]
  have hr : (90-180/Real.pi*Real.arctan (Real.sqrt y / Real.sqrt x))*Real.pi/180 =
      Real.pi/2 - Real.arctan (Real.sqrt y / Real.sqrt x) := by field_simp; ring
  rw [hr,Real.sin_pi_div_two_sub,Real.cos_arctan,div_pow,Real.sq_sqrt hy.le,
    Real.sq_sqrt hx.le, show 1+y/x = (x+y)/x by field_simp,Real.sqrt_div (by positivity)]
  field_simp

#print axioms sin_right

lemma cert_right (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    cert x y (x+y) (45/2*(x+y-2)) := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hX : 0 < Real.sqrt x := by positivity
  have hY : 0 < Real.sqrt y := by positivity
  have hg : angle (x+y) x y = 90 := by simp [angle]
  have hb : angle y x (x+y) = 90 - 180/Real.pi*Real.arctan (Real.sqrt x / Real.sqrt y) := by
    rw [add_comm x y,angle_right hy' hx']
  have hs : angle x y (x+y) + angle y x (x+y) + 90 = 180 := by
    rw [hb,angle_right hx' hy', ← inv_div (Real.sqrt x) (Real.sqrt y),Real.arctan_inv_of_pos (by positivity)]
    field_simp
    ring
  have ha : 30 ≤ angle x y (x+y) := by
    have hu : Real.sqrt y / Real.sqrt x ≤ Real.sqrt 3 := by
      rw [div_le_iff₀ hX,← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hv := Real.arctan_le_arctan_iff.mpr hu
    rw [Real.arctan_sqrt_three] at hv
    rw [angle_right hx' hy',mul_comm (180/Real.pi),← mul_div_assoc]
    field_simp
    linarith
  have hab : angle x y (x+y) ≤ angle y x (x+y) := by
    rw [hb,angle_right hx' hy']
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.arctan_le_arctan_iff.mpr
    rw [div_le_div_iff₀ hY hX]
    simpa [← sq, Real.sq_sqrt hx'.le,Real.sq_sqrt hy'.le] using hxy
  have hsin : Real.sqrt x * Real.sin (angle y x (x+y)*Real.pi/180) =
      Real.sqrt y * Real.sin (angle x y (x+y)*Real.pi/180) := by
    rw [sin_right hx' hy',add_comm x y,sin_right hy' hx',add_comm y x]
    ring
  intro a b c h1 h2 h3 hsum
  have hw : FaceAdmissible a b c := by
    unfold FaceAdmissible
    exact ⟨by linarith,by linarith,by linarith⟩
  have hL := right_margin hw hs ha hab hx hxy hy hsin
  unfold gap
  rw [hg,C_right hx' hy']
  unfold bConst at hL
  convert hL using 1
  ring

#print axioms cert_right

lemma cert_122 : cert 1 2 2 (45/2) := by
  have hC : C 1 2 2 = Real.sqrt 7 := by norm_num [C,heron3]
  have hA : angle 1 2 2 = 90 - 180/Real.pi*Real.arctan (3 / Real.sqrt 7) := by
    unfold angle
    rw [hC]; norm_num
  have hB : angle 2 1 2 = 90 - 180/Real.pi*Real.arctan (1 / Real.sqrt 7) := by
    unfold angle
    rw [C_swap 2,hC]; norm_num
  have h7 : 0 < Real.sqrt 7 := by positivity
  have hs7 := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  have hs : angle 1 2 2 + angle 2 1 2 + angle 2 1 2 = 180 := by
    have hmul : 1/Real.sqrt 7 * (1/Real.sqrt 7) < 1 := by field_simp; linarith
    have ha := Real.arctan_add hmul
    rw [show (1/Real.sqrt 7 + 1/Real.sqrt 7)/(1 - 1/Real.sqrt 7*(1/Real.sqrt 7)) =
        (3/Real.sqrt 7)⁻¹ by field_simp; rw [hs7]; norm_num, Real.arctan_inv_of_pos (by positivity)] at ha
    rw [hA,hB]
    field_simp
    linarith
  have hd : angle 1 2 2 ≤ angle 2 1 2 := by
    rw [hA,hB]
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_left (Real.arctan_le_arctan_iff.mpr
      (div_le_div_of_nonneg_right (by norm_num) h7.le)) (by positivity)
  have hα : 30 ≤ angle 1 2 2 := by
    have ht : 3 / Real.sqrt 7 ≤ Real.sqrt 3 := by
      rw [div_le_iff₀ h7,← Real.sqrt_mul (by norm_num)]
      exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hu := Real.arctan_le_arctan_iff.mpr ht
    rw [Real.arctan_sqrt_three] at hu
    rw [hA]
    field_simp
    linarith
  have h1 : Hsq 1 = 0 := by norm_num [Hsq]
  have h2 : Hsq 2 = 15 := by norm_num [Hsq]
  apply cert_of_tests hs hd le_rfl le_rfl (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [h1,h2,hC,div_mul_eq_mul_div]
  have h3 : 0 < Real.sqrt 3 := by positivity
  rw [le_sub_iff_add_le,le_div_iff₀ h3]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

#print axioms cert_122

lemma cert.weaken (h : cert x y z M) {m : ℝ} (hm : m ≤ M) : cert x y z m :=
  fun a b c ha hb hc hs => hm.trans (h a b c ha hb hc hs)

#print axioms cert.weaken

variable {k : ℝ}

lemma cert_corner (hk : 0 ≤ k) (hk' : k ≤ 45/2)
    (hx : x = 1 ∨ x = 2) (hy : y = 1 ∨ y = 2) (hz : z = 1 ∨ z = 2) :
    cert x y z (k*(x+y+z-4)) := by
  have h112 : cert 1 1 2 0 := by
    have h := cert_right (x := 1) (y := 1) le_rfl le_rfl (by norm_num)
    norm_num at h
    exact h
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl
  · apply cert_diag le_rfl
    norm_num [Hsq]
    linarith
  · exact h112.weaken (by linarith)
  · exact h112.flip.weaken (by linarith)
  · exact cert_122.weaken (by linarith)
  · exact h112.flip.swap.weaken (by linarith)
  · exact cert_122.swap.weaken (by linarith)
  · exact cert_122.swap.flip.weaken (by linarith)
  · apply cert_diag (by norm_num)
    norm_num [Hsq]
    linarith

#print axioms cert_corner

lemma cert_step (hx : x ∈ Set.Icc (1:ℝ) 2) (hy : y ∈ Set.Icc (1:ℝ) 2)
    (hz : z ∈ Set.Icc (1:ℝ) 2)
    (h : ∀ u : ℝ, u = 1 ∨ u = 2 → cert u y z (k*(u+y+z-4))) :
    cert x y z (k*(x+y+z-4)) := by
  have hreg : ∀ u ∈ Set.Icc (1:ℝ) 2, Region u y z := by
    intro u hu
    obtain ⟨_,_⟩ := hu
    obtain ⟨_,_⟩ := hy
    obtain ⟨_,_⟩ := hz
    constructor <;> linarith
  rw [show k*(x+y+z-4) = k*x+k*(y+z-4) by ring]
  apply cert_interp hreg hx.1 hx.2 (.inl le_rfl)
  · exact (h 1 (.inl rfl)).weaken (by linarith)
  · exact (h 2 (.inr rfl)).weaken (by linarith)

#print axioms cert_step

theorem cert_cube (hk : 0 ≤ k) (hk' : k ≤ 45/2)
    (hx : x ∈ Set.Icc (1:ℝ) 2) (hy : y ∈ Set.Icc (1:ℝ) 2)
    (hz : z ∈ Set.Icc (1:ℝ) 2) : cert x y z (k*(x+y+z-4)) := by
  have hc : ∀ u : ℝ, u = 1 ∨ u = 2 → u ∈ Set.Icc (1:ℝ) 2 := by
    rintro u (rfl|rfl) <;> norm_num
  apply cert_step hx hy hz
  intro u hu
  apply cert.swap
  rw [add_comm u y]
  apply cert_step hy (hc u hu) hz
  intro v hv
  apply cert.flip
  apply cert.swap
  rw [show v+u+z = z+v+u by ring]
  apply cert_step hz (hc v hv) (hc u hu)
  intro w hw
  exact cert_corner hk hk' hw hv hu

#print axioms cert_cube

theorem cert_strip (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2)
    (hz : 2 ≤ z) (hz' : z ≤ x+y) : cert x y z (45/2*(x+y-2)) := by
  have hr : ∀ u ∈ Set.Icc 2 (x+y), Region u x y := by
    intro u hu
    obtain ⟨_,_⟩ := hu
    constructor <;> linarith
  have hl := cert_cube (k := 45/2) (by norm_num) le_rfl
    (show x ∈ Set.Icc (1:ℝ) 2 from ⟨hx,hxy.trans hy⟩)
    (show y ∈ Set.Icc (1:ℝ) 2 from ⟨hx.trans hxy,hy⟩)
    (show (2:ℝ) ∈ Set.Icc (1:ℝ) 2 by norm_num)
  have hc := cert_interp hr hz hz' (.inr le_rfl) (k := 0) (m := 45/2*(x+y-2))
    (hl.flip.swap.weaken (by linarith)) ((cert_right hx hxy hy).flip.swap.weaken (by linarith))
  exact hc.swap.flip.weaken (by linarith)

#print axioms cert_strip

lemma angle_of_laws (ha : 0 < α) (ha' : α < 180) (hc : 0 < C x y z)
    (hs : 2*Real.sqrt y*Real.sqrt z*Real.sin (α*Real.pi/180) = C x y z)
    (hcos : 2*Real.sqrt y*Real.sqrt z*Real.cos (α*Real.pi/180) = y+z-x) :
    angle x y z = α := by
  have hp := Real.pi_pos
  have htan : (y+z-x)/C x y z = Real.tan (Real.pi/2-α*Real.pi/180) := by
    rw [Real.tan_eq_sin_div_cos,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub]
    have hs' : 0 < Real.sin (α*Real.pi/180) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    rw [div_eq_div_iff hc.ne' hs'.ne',← hs,← hcos]
    ring
  unfold angle
  rw [htan,Real.arctan_tan (by nlinarith) (by nlinarith)]
  field_simp
  ring

#print axioms angle_of_laws

/-- Translate the weights to the simplex a+b+c=2 without changing L. -/
lemma cert.apply (h : cert x y z M) (hw : FaceAdmissible a b c)
    (hs : α+β+γ = 180) (hα : angle x y z = α) (hβ : angle y x z = β)
    (hγ : angle z x y = γ) (hB : B = C x y z / Real.sqrt 3) :
    M + faceL a b c α β γ x y z ≤ 100*(B-1) := by
  obtain ⟨h1,h2,h3⟩ := hw
  let t := (2-a-b-c)/3
  have ht := h (a+t) (b+t) (c+t) (by unfold t; linarith)
    (by unfold t; linarith) (by unfold t; linarith) (by unfold t; ring)
  unfold gap faceL at ht
  rw [hα,hβ,hγ,
      show b+t+(c+t)-2*(a+t) = b+c-2*a by ring,
      show a+t+(c+t)-2*(b+t) = a+c-2*b by ring,
      show a+t+(b+t)-2*(c+t) = a+b-2*c by ring] at ht
  unfold faceL
  rw [hB,div_eq_mul_inv]
  rw [div_eq_mul_inv] at ht
  linarith only [ht,congrArg (fun v => t*v) hs]

#print axioms cert.apply

lemma pFn_cos (hg : 60 ≤ γ) (hg' : γ ≤ 90) (z : ℝ) :
    pFn z γ ≤ 90*Real.cos (γ*Real.pi/180) := by
  have hu : 0 ≤ Real.arcsin ((1/2)*min 1 (max 0 (z-2))) := by
    apply Real.arcsin_nonneg.mpr
    exact mul_nonneg (by norm_num) (le_min (by norm_num) (le_max_left _ _))
  have h0 : 0 ≤ 90-γ := by linarith
  have h1 : 90-γ ≤ 30 := by linarith
  unfold pFn
  rw [ite_eq_right (by linarith)]
  apply le_trans (gPlus_mono_on (le_min h0 (by positivity)) (min_le_left _ _) h1)
  have h := gPlus_chord h0 h1
  rwa [show (90-γ)*Real.pi/180 = Real.pi/2-γ*Real.pi/180 by ring,
    Real.sin_pi_div_two_sub] at h

#print axioms pFn_cos

lemma pFn_strip (hg : 60 ≤ γ) (hg' : γ ≤ 90) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 2 ≤ z)
    (hcos : 2*Real.sqrt x*Real.sqrt y*Real.cos (γ*Real.pi/180) = x+y-z) :
    pFn z γ ≤ 45/2*(x+y-2) := by
  have hp := Real.pi_pos
  have hc := Real.cos_nonneg_of_mem_Icc (show γ*Real.pi/180 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)
    from ⟨by nlinarith,by nlinarith⟩)
  have hX : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hY : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy
  have hz' := pFn_le z γ
  rw [max_eq_right (by linarith)] at hz'
  linarith only [hz',min_le_right (1:ℝ) (z-2),pFn_cos hg hg' z,hcos,
    mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hX hY) hc]

#print axioms pFn_strip

end Interp

open Interp

/-- The sorted metric inputs to (3.5). The side variables are squared
lengths, the area variable is 4A/√3 and the angles are in degrees. -/
structure FaceMetric (x y z α β γ B : ℝ) : Prop where
  hx : 1 ≤ x
  xy : x ≤ y
  yz : y ≤ z
  hz : z ≤ 4
  ha : 30 ≤ α
  ab : α ≤ β
  bc : β ≤ γ
  sum : α+β+γ = 180
  pos : 0 < B
  heron : 3*B^2 = heron3 x y z
  cosA : 2*Real.sqrt y*Real.sqrt z*Real.cos (α*Real.pi/180) = y+z-x
  cosB : 2*Real.sqrt x*Real.sqrt z*Real.cos (β*Real.pi/180) = x+z-y
  cosC : 2*Real.sqrt x*Real.sqrt y*Real.cos (γ*Real.pi/180) = x+y-z

lemma FaceMetric.area (h : FaceMetric x y z α β γ B) : C x y z = Real.sqrt 3*B := by
  unfold C
  rw [← h.heron,Real.sqrt_mul (by norm_num),Real.sqrt_sq h.pos.le]

#print axioms FaceMetric.area

lemma sine_of_metric (hx : 1 ≤ x) (hy : 1 ≤ y) (hg : 0 < γ) (hg' : γ < 180)
    (hcos : 2*Real.sqrt x*Real.sqrt y*Real.cos (γ*Real.pi/180) = x+y-z) :
    2*Real.sqrt x*Real.sqrt y*Real.sin (γ*Real.pi/180) = C x y z := by
  have hp := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < γ*Real.pi/180 by positivity)
    (by nlinarith)
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  unfold C heron3
  rw [← hcos]
  symm
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
  have he : (2*Real.sqrt x*Real.sqrt y)^2 = 4*x*y := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)]
    ring
  linarith only [he, congrArg (fun u => (2*Real.sqrt x*Real.sqrt y)^2*u)
    (Real.sin_sq_add_cos_sq (γ*Real.pi/180))]

#print axioms sine_of_metric

lemma FaceMetric.sinA (h : FaceMetric x y z α β γ B) :
    2*Real.sqrt y*Real.sqrt z*Real.sin (α*Real.pi/180) = C x y z := by
  rw [C_swap x,C_flip y]
  exact sine_of_metric (h.hx.trans h.xy) (h.hx.trans (h.xy.trans h.yz))
    (by linarith [h.ha]) (by linarith [h.sum,h.ha,h.ab,h.bc]) h.cosA

#print axioms FaceMetric.sinA

lemma FaceMetric.sinB (h : FaceMetric x y z α β γ B) :
    2*Real.sqrt x*Real.sqrt z*Real.sin (β*Real.pi/180) = C x y z := by
  rw [C_flip x]
  exact sine_of_metric h.hx (h.hx.trans (h.xy.trans h.yz))
    (by linarith [h.ha,h.ab]) (by linarith [h.sum,h.ha,h.ab,h.bc]) h.cosB

#print axioms FaceMetric.sinB

lemma FaceMetric.sinC (h : FaceMetric x y z α β γ B) :
    2*Real.sqrt x*Real.sqrt y*Real.sin (γ*Real.pi/180) = C x y z :=
  sine_of_metric h.hx (h.hx.trans h.xy) (by linarith [h.ha,h.ab,h.bc])
    (by linarith [h.sum,h.ha,h.ab]) h.cosC

#print axioms FaceMetric.sinC

lemma FaceMetric.transfer (h : FaceMetric x y z α β γ B)
    (hw : FaceAdmissible a b c) (hc : cert x y z M) :
    M + faceL a b c α β γ x y z ≤ 100*(B-1) := by
  have hp : 0 < C x y z := by rw [h.area]; have := h.pos; positivity
  have ha := h.ha
  have hab := h.ab
  have hbc := h.bc
  have hs := h.sum
  apply hc.apply hw hs
  · exact angle_of_laws (by linarith) (by linarith) hp h.sinA h.cosA
  · apply angle_of_laws (by linarith) (by linarith) _ _ h.cosB
    · rwa [C_swap y]
    · rw [C_swap y,h.sinB]
  · apply angle_of_laws (by linarith) (by linarith) _ _ h.cosC
    · rwa [C_swap z,C_flip x]
    · rw [C_swap z,C_flip x,h.sinC]
  · rw [h.area]; field_simp

#print axioms FaceMetric.transfer

lemma FaceMetric.nonobtuse (h : FaceMetric x y z α β γ B) (hg : γ ≤ 90) : z ≤ x+y := by
  have hp := Real.pi_pos
  have hγ : 0 ≤ γ := by linarith [h.ha,h.ab,h.bc]
  have hc := Real.cos_nonneg_of_mem_Icc (show γ*Real.pi/180 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)
    from ⟨by nlinarith,by nlinarith⟩)
  exact sub_nonneg.mp (h.cosC ▸ (show 0 ≤ 2*Real.sqrt x*Real.sqrt y*Real.cos (γ*Real.pi/180)
    by positivity))

#print axioms FaceMetric.nonobtuse

lemma FaceMetric.obtuse (h : FaceMetric x y z α β γ B) (hg : 90 ≤ γ) :
    x+y ≤ z := by
  have hp := Real.pi_pos
  have hγ : γ ≤ 120 := by linarith [h.ha,h.ab,h.sum]
  have hc := Real.strictAntiOn_cos.antitoneOn
    (show Real.pi/2 ∈ Set.Icc 0 Real.pi from ⟨by linarith,by linarith⟩)
    (show γ*Real.pi/180 ∈ Set.Icc 0 Real.pi from ⟨by nlinarith,by nlinarith⟩)
    (by nlinarith)
  rw [Real.cos_pi_div_two] at hc
  have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*Real.sqrt x*Real.sqrt y by positivity) hc
  linarith only [hn,h.cosC]

#print axioms FaceMetric.obtuse

/-- Lemma 3.2 through the full cube and the strip abutting the right triangles. -/
theorem lemma_3_2_short (h : FaceMetric x y z α β γ B) (hw : FaceAdmissible a b c)
    (hg : γ ≤ 90) (hy : y ≤ 2) :
    faceL a b c α β γ x y z + pFn x α + pFn y β + pFn z γ ≤ 100*(B-1) := by
  have hp := pFn_le_zero (h.xy.trans hy) α
  have hq := pFn_le_zero hy β
  rcases le_total z 2 with hz|hz
  · have hc := cert_cube (k := 0) le_rfl (by norm_num)
      (show x ∈ Set.Icc (1:ℝ) 2 from ⟨h.hx,h.xy.trans hy⟩)
      (show y ∈ Set.Icc (1:ℝ) 2 from ⟨h.hx.trans h.xy,hy⟩)
      (show z ∈ Set.Icc (1:ℝ) 2 from ⟨h.hx.trans (h.xy.trans h.yz),hz⟩)
    linarith only [hp,hq,pFn_le_zero hz γ,h.transfer hw hc]
  · have hc := cert_strip h.hx h.xy hy hz (h.nonobtuse hg)
    have hr := pFn_strip (by linarith [h.sum,h.ab,h.bc]) hg h.hx (h.hx.trans h.xy) hz h.cosC
    linarith only [hp,hq,hr,h.transfer hw hc]

#print axioms lemma_3_2_short

theorem lemma_3_2_right_or_obtuse (h : FaceMetric x y z α β γ B) (hw : FaceAdmissible a b c)
    (hg : 90 ≤ γ) :
    faceL a b c α β γ x y z + pFn x α + pFn y β + pFn z γ ≤ 100*(B-1) := by
  apply lemma_3_2_obtuse hw h.sum h.ha h.ab hg h.hx h.xy (h.obtuse hg) h.hz
  · have hz : 0 < z := by linarith [h.hx,h.xy,h.yz]
    apply mul_left_cancel₀ (show 2*Real.sqrt z ≠ 0 by positivity)
    linarith only [h.sinA,h.sinB]
  · have hc := h.sinC.trans h.area
    unfold bConst
    field_simp
    linarith only [hc]

#print axioms lemma_3_2_right_or_obtuse

namespace Mixed

/-- The two linear pieces used to cover the difficult mixed sector meet near 18°. -/
lemma at_eighteen :
    0.618 ≤ 2*Real.sin (Real.pi/10) ∧ 2*Real.sin (Real.pi/10) ≤ 0.619 ∧
    gFn 18 ≤ 23.22 := by
  have hp := Real.pi_pos
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ Real.pi/10 by linarith) (by linarith)
  have hc := Real.cos_nonneg_of_mem_Icc
    (show Real.pi/10 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,by linarith⟩)
  have hu := Real.cos_two_mul (Real.pi/10)
  rw [show 2*(Real.pi/10) = Real.pi/5 by ring, Real.cos_pi_div_five] at hu
  have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h5' := Real.sqrt_nonneg 5
  have hl : 2.236 ≤ Real.sqrt 5 := by nlinarith
  have hr : Real.sqrt 5 ≤ 2.2361 := by nlinarith
  have ht := Real.sin_sq_add_cos_sq (Real.pi/10)
  have hc' : 0.951 ≤ Real.cos (Real.pi/10) := by nlinarith
  have hb : 1.1546 ≤ bConst := by
    unfold bConst
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  unfold gFn
  rw [show 18*Real.pi/180 = Real.pi/10 by ring]
  linarith only [mul_le_mul hb hc' (by norm_num) (by linarith)]

#print axioms at_eighteen

lemma g_chord {l r t m k : ℝ} (hl : 0 ≤ l) (hr : r ≤ 30)
    (hlt : l ≤ t) (htr : t ≤ r) (hm : 0 ≤ m)
    (ha : gFn l ≤ m*(2*Real.sin (l*Real.pi/180))+k)
    (hb : gFn r ≤ m*(2*Real.sin (r*Real.pi/180))+k) :
    gFn t ≤ m*(2*Real.sin (t*Real.pi/180))+k := by
  have ht : t ∈ segment ℝ l r := by
    rw [segment_eq_Icc (hlt.trans htr)]
    exact ⟨hlt,htr⟩
  obtain ⟨a,b,ha',hb',hab,he⟩ := ht
  simp only [smul_eq_mul] at he
  have hp := Real.pi_pos
  have hs := strictConcaveOn_sin_Icc.concaveOn.2
    (show l*Real.pi/180 ∈ Set.Icc 0 Real.pi from ⟨by positivity,by nlinarith⟩)
    (show r*Real.pi/180 ∈ Set.Icc 0 Real.pi from ⟨by nlinarith,by nlinarith⟩) ha' hb' hab
  have hc := strictConcaveOn_cos_Icc.concaveOn.2
    (show l*Real.pi/180 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by nlinarith,by nlinarith⟩)
    (show r*Real.pi/180 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by nlinarith,by nlinarith⟩)
    ha' hb' hab
  have he' : a*(l*Real.pi/180)+b*(r*Real.pi/180) = t*Real.pi/180 := by rw [← he];ring
  simp only [smul_eq_mul,he'] at hs hc
  unfold gFn at ha hb ⊢
  linarith only [he,hab,congrArg (fun v => v*k) hab,
    mul_le_mul_of_nonneg_left ha ha',mul_le_mul_of_nonneg_left hb hb',
    mul_le_mul_of_nonneg_left hs hm,
    mul_le_mul_of_nonneg_left hc (show 0 ≤ bConst by linarith [bConst_bounds.1])]

#print axioms g_chord

lemma g_bounds {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 30) :
    let s := 2*Real.sin (t*Real.pi/180)
    (gPlus t ≤ 37.6*s ∧ gPlus t + max 0 (10-2*t/3) ≤ 10+21.5*s) ∨
    (gPlus t ≤ 57*s-12 ∧ gPlus t + max 0 (10-2*t/3) ≤ 57*s-12) := by
  dsimp only
  have hp := Real.pi_pos
  have hu := at_eighteen
  have hs : 18*Real.pi/180 = Real.pi/10 := by ring
  have h0 : 0 ≤ t*Real.pi/180 := by positivity
  rcases le_total t 18 with h|h
  · left
    have ht1 : t*Real.pi/180 ≤ Real.pi/10 := by nlinarith
    have ht2 := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ ht1
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have hb := g_chord (l := 0) (r := 18) (m := 37.6) (k := 0)
      le_rfl (by norm_num) ht h (by norm_num)
      (by simp only [zero_mul,zero_div,Real.sin_zero,mul_zero,add_zero]
          exact le_trans (le_max_right _ _) gPlus_zero.le)
      (by rw [hs]; linarith [hu.1,hu.2.2])
    have hg : gPlus t ≤ 37.6*(2*Real.sin (t*Real.pi/180)) :=
      max_le (by positivity) (by linarith)
    refine ⟨hg,?_⟩
    have hs' := Real.sin_le h0
    rcases le_total (10-2*t/3) 0 with h'|h'
    · rw [max_eq_left h'];linarith [hu.2.1]
    · rw [max_eq_right h'];linarith [mul_le_mul_of_nonneg_left Real.pi_lt_d2.le ht]
  · right
    have ht1 : Real.pi/10 ≤ t*Real.pi/180 := by nlinarith
    have ht2 := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith,by linarith⟩ ⟨by linarith,by nlinarith⟩ ht1
    have he : gFn 30 ≤ 57*(2*Real.sin (30*Real.pi/180))-12 := by
      unfold gFn bConst
      rw [show 30*Real.pi/180 = Real.pi/6 by ring,Real.sin_pi_div_six,Real.cos_pi_div_six]
      field_simp
      linarith
    have hb := g_chord (l := 18) (r := 30) (m := 57) (k := -12)
      (by norm_num) le_rfl h ht' (by norm_num)
      (by rw [hs];linarith [hu.1,hu.2.2]) (by linarith)
    rw [max_eq_left (show 10-2*t/3 ≤ 0 by linarith),add_zero]
    have hg : gPlus t ≤ 57*(2*Real.sin (t*Real.pi/180))-12 :=
      max_le (by linarith [hu.1]) (by linarith)
    exact ⟨hg,hg⟩

#print axioms g_bounds

variable {u w s t P Q : ℝ}

lemma correction (hy : 2 ≤ y) (hb : 45 ≤ β) (hb' : β ≤ 90) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ min y 3 - 2 ∧ s ≤ 2*Real.cos (β*Real.pi/180) ∧
      ((pFn y β ≤ 37.6*s ∧ pFn y β + max 0 (10-2*(90-β)/3) ≤ 10+21.5*s) ∨
      (pFn y β ≤ 57*s-12 ∧ pFn y β + max 0 (10-2*(90-β)/3) ≤ 57*s-12)) := by
  let v := min 1 (max 0 (y-2))
  let a := Real.arcsin ((1/2)*v)
  let d := min (90-β) (a*180/Real.pi)
  have hp := Real.pi_pos
  have hv : v = min y 3 - 2 := by
    unfold v
    rw [max_eq_right (by linarith)]
    rcases le_total y 3 with h|h
    · rw [min_eq_left h,min_eq_right (by linarith)]
    · rw [min_eq_right h,min_eq_left (by linarith)]; ring
  have hv0 : 0 ≤ v := le_min (by norm_num) (le_max_left _ _)
  have hv1 : v ≤ 1 := min_le_left _ _
  have ha : 0 ≤ a := Real.arcsin_nonneg.mpr (by positivity)
  have ha' : a ≤ Real.pi/6 := by
    rw [← Real.arcsin_sin (show -(Real.pi/2) ≤ Real.pi/6 by linarith)
      (show Real.pi/6 ≤ Real.pi/2 by linarith), Real.sin_pi_div_six]
    exact Real.arcsin_le_arcsin (by linarith)
  have hd0 : 0 ≤ d := le_min (by linarith) (by positivity)
  have hd1 : d ≤ 90-β := min_le_left _ _
  have hd2 : d*Real.pi/180 ≤ a := by
    have h := (le_div_iff₀ hp).mp (show d ≤ a*180/Real.pi from min_le_right _ _)
    linarith
  have hd3 : d ≤ 30 := by nlinarith
  have hd4 : 0 ≤ d*Real.pi/180 := by positivity
  refine ⟨2*Real.sin (d*Real.pi/180),
    mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hd4 (by linarith)), ?_, ?_, ?_⟩
  · have h := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ hd2
    have hs : Real.sin a = (1/2)*v := Real.sin_arcsin (by linarith) (by linarith)
    linarith
  · have h := Real.strictMonoOn_sin.monotoneOn
      (show d*Real.pi/180 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,by linarith⟩)
      (show Real.pi/2-β*Real.pi/180 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)
        from ⟨by nlinarith,by nlinarith⟩) (by nlinarith)
    rw [Real.sin_pi_div_two_sub] at h
    linarith
  · have he : pFn y β = gPlus d := ite_eq_right (by linarith : ¬ β > 90)
    rw [he]
    have hh : max 0 (10-2*(90-β)/3) ≤ max 0 (10-2*d/3) := max_le_max le_rfl (by linarith)
    rcases g_bounds hd0 hd3 with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact .inl ⟨h1,by linarith only [hh,h2]⟩
    · exact .inr ⟨h1,by linarith only [hh,h2]⟩

#print axioms correction

lemma bound_low (hx : 1 ≤ x) (hu : 0 ≤ u) (hu' : u ≤ 0.62) :
    Real.sqrt x/Real.sqrt (2+u) ≤ 0.708-0.125*u+0.354*(x-1) := by
  have hx' : 0 < x := by linarith
  have h0 : 0 ≤ 0.708-0.125*u := by linarith
  have hd : 0 < Real.sqrt (2+u) := by positivity
  have h1 : 1 ≤ (0.708-0.125*u)^2*(2+u) := by
    linarith only [hu,mul_nonneg hu (sub_nonneg.mpr hu'),pow_nonneg hu 3]
  have h2 : 1 ≤ (0.708-0.125*u)*Real.sqrt (2+u) := by
    have he : ((0.708-0.125*u)*Real.sqrt (2+u))^2 = (0.708-0.125*u)^2*(2+u) := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg h0 hd.le]
  rw [div_le_iff₀ hd]
  have hs : Real.sqrt x ≤ 1+(x-1)/2 := by
    nlinarith [Real.sq_sqrt hx'.le,sq_nonneg (Real.sqrt x-1)]
  have hb : 1 ≤ 0.708*Real.sqrt (2+u) := by nlinarith
  linarith only [hs,h2,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hx)]

#print axioms bound_low

lemma bound_high (hx : 1 ≤ x) (hu : 0.62 ≤ u) :
    Real.sqrt x/Real.sqrt (2+u) ≤ 0.619+0.31*(x-1) := by
  have hx' : 0 < x := by linarith
  have hy : 0 < 2+u := by linarith
  have hd : 0 < Real.sqrt (2+u) := by positivity
  have h1 : 1 ≤ 0.619*Real.sqrt (2+u) := by nlinarith [Real.sq_sqrt hy.le]
  have hs : Real.sqrt x ≤ 1+(x-1)/2 := by
    nlinarith [Real.sq_sqrt hx'.le,sq_nonneg (Real.sqrt x-1)]
  rw [div_le_iff₀ hd]
  linarith only [hs,h1,hx,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hx)]

#print axioms bound_high

lemma low_square (hx : 1 ≤ x) (hx' : x ≤ 2) (hu : 0 ≤ u) (hu' : u ≤ 0.62)
    (hw : u ≤ w) (hw' : w ≤ 1) :
    3*((100+15*(x+1)+22.73+40*u+18*(x-1)+8*(w-u))/100)^2 ≤
      heron3 x (2+u) (2+w) := by
  unfold heron3
  have h0 := sub_nonneg.mpr hx
  have h1 := sub_nonneg.mpr hx'
  have h2 := sub_nonneg.mpr hu'
  have h3 := sub_nonneg.mpr hw
  have h4 : 0 ≤ 1-(w-u) := by linarith
  linarith only [h0,hu,h3,mul_nonneg h0 h1,mul_nonneg hu h2,mul_nonneg h3 h4,
    mul_nonneg h0 hu,mul_nonneg h0 h3,mul_nonneg h2 h3]

#print axioms low_square

lemma high_square (hx : 1 ≤ x) (hx' : x ≤ 2) (hu : 0.62 ≤ u)
    (hw : u ≤ w) (hw' : w ≤ 1) :
    3*((100+15*(x+1)+47.5+35.5*(u-0.62)+36*(x-1)+8*(w-u))/100)^2 ≤
      heron3 x (2+u) (2+w) := by
  unfold heron3
  have h0 := sub_nonneg.mpr hx
  have h1 := sub_nonneg.mpr hx'
  have h2 := sub_nonneg.mpr (hw.trans hw')
  have h3 := sub_nonneg.mpr hw
  have h4 : 0 ≤ 1-(w-u) := by linarith
  have h5 := sub_nonneg.mpr hu
  linarith only [h0,h5,h3,mul_nonneg h0 h1,mul_nonneg h5 h2,mul_nonneg h3 h4,
    mul_nonneg h0 h5,mul_nonneg h0 h3,mul_nonneg h2 h3]

#print axioms high_square

lemma low_linear (hx : 1 ≤ x) (hu : 0 ≤ u) (hu' : u ≤ 0.62)
    (hs : s ≤ u) (ht : t ≤ w) (ht' : t ≤ Real.sqrt x/Real.sqrt (2+u))
    (hP : P ≤ 37.6*s ∨ P ≤ 57*s-12) (hQ : Q ≤ 10+21.5*t ∨ Q ≤ 57*t-12) :
    P+Q ≤ 22.73+40*u+18*(x-1)+8*(w-u) := by
  have hb := bound_low hx hu hu'
  rcases hP with hP|hP <;> rcases hQ with hQ|hQ <;> linarith

#print axioms low_linear

lemma high_linear (hx : 1 ≤ x) (hu : 0.62 ≤ u) (hw : u ≤ w)
    (hs : s ≤ u) (ht : t ≤ Real.sqrt x/Real.sqrt (2+u))
    (hst : s+t ≤ 2*(Real.sqrt x/Real.sqrt (2+u)))
    (hP : P ≤ 37.6*s ∨ P ≤ 57*s-12) (hQ : Q ≤ 10+21.5*t ∨ Q ≤ 57*t-12) :
    P+Q ≤ 47.5+35.5*(u-0.62)+36*(x-1)+8*(w-u) := by
  have hb := bound_high hx hu
  rcases hP with hP|hP <;> rcases hQ with hQ|hQ <;> linarith

#print axioms high_linear

lemma cosine_caps (h : FaceMetric x y z α β γ B)
    (hu : 2+u = min y 3) (hu0 : 0 ≤ u)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : s ≤ 2*Real.cos (β*Real.pi/180)) (ht' : t ≤ 2*Real.cos (γ*Real.pi/180)) :
    t ≤ Real.sqrt x/Real.sqrt (2+u) ∧ s+t ≤ 2*(Real.sqrt x/Real.sqrt (2+u)) := by
  have hx : 0 < x := by linarith [h.hx]
  have hy : 0 < 2+u := by linarith
  have hX : 0 < Real.sqrt x := by positivity
  have hY : 0 < Real.sqrt (2+u) := by positivity
  have hu' : 2+u ≤ y := by rw [hu]; exact min_le_left _ _
  have h1 : s*Real.sqrt (2+u)*Real.sqrt x ≤ x+z-y := by
    have hA := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hu'.trans h.yz)) hs
    have hB := mul_le_mul_of_nonneg_right hs' (Real.sqrt_nonneg z)
    linarith only [mul_le_mul_of_nonneg_right (hA.trans hB) hX.le,h.cosB]
  have h2 : t*Real.sqrt (2+u)*Real.sqrt x ≤ x+y-z := by
    have hA := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu') ht
    have hB := mul_le_mul_of_nonneg_right ht' (Real.sqrt_nonneg y)
    linarith only [mul_le_mul_of_nonneg_right (hA.trans hB) hX.le,h.cosC]
  constructor
  · rw [le_div_iff₀ hY]
    apply le_of_mul_le_mul_right _ hX
    linarith only [h2,Real.sq_sqrt hx.le,h.yz]
  · rw [← mul_div_assoc,le_div_iff₀ hY]
    apply le_of_mul_le_mul_right _ hX
    linarith only [h1,h2,Real.sq_sqrt hx.le]

#print axioms cosine_caps

/-- A pair of piecewise affine bounds replaces the endpoint comparisons
(E.5)–(E.6). All products in the squared area comparison have fixed signs
on the two boxes split at u = 0.62. -/
lemma mixed_bound (hx : 1 ≤ x) (hx' : x ≤ 2) (hu : 0 ≤ u) (hw : u ≤ w) (hw' : w ≤ 1)
    (hs : s ≤ u) (ht : t ≤ w)
    (ht' : t ≤ Real.sqrt x/Real.sqrt (2+u))
    (hst : s+t ≤ 2*(Real.sqrt x/Real.sqrt (2+u)))
    (hP : P ≤ 37.6*s ∨ P ≤ 57*s-12) (hQ : Q ≤ 10+21.5*t ∨ Q ≤ 57*t-12)
    (hB : 0 < B) (harea : heron3 x (2+u) (2+w) ≤ 3*B^2) :
    15*(x+1)+P+Q ≤ 100*(B-1) := by
  rcases le_total u 0.62 with h|h
  · have hsquare := (low_square hx hx' hu h hw hw').trans harea
    have hl : (100+15*(x+1)+22.73+40*u+18*(x-1)+8*(w-u))/100 ≤ B := by
      nlinarith only [hsquare,hB]
    linarith only [hl,low_linear hx hu h hs ht ht' hP hQ]
  · have hsquare := (high_square hx hx' h hw hw').trans harea
    have hl : (100+15*(x+1)+47.5+35.5*(u-0.62)+36*(x-1)+8*(w-u))/100 ≤ B := by
      nlinarith only [hsquare,hB]
    linarith only [hl,high_linear hx h hw hs ht' hst hP hQ]

#print axioms mixed_bound

end Mixed

theorem lemma_3_2_mixed (h : FaceMetric x y z α β γ B) (hw : FaceAdmissible a b c)
    (hg : γ ≤ 90) (hx : x ≤ 2) (hy : 2 ≤ y) :
    faceL a b c α β γ x y z + pFn x α + pFn y β + pFn z γ ≤ 100*(B-1) := by
  have hβ : 45 ≤ β := by linarith [h.sum,h.ab]
  obtain ⟨s,hs,hsu,hs',hP⟩ := Mixed.correction hy hβ (h.bc.trans hg)
  obtain ⟨t,ht,htw,ht',hQ⟩ := Mixed.correction (hy.trans h.yz) (hβ.trans h.bc) hg
  let u := min y 3 - 2
  let w := min z 3 - 2
  have hu : 0 ≤ u := hs.trans hsu
  have huw : u ≤ w := by unfold u w; linarith [min_le_min_right (3:ℝ) h.yz]
  have hw' : w ≤ 1 := by unfold w; linarith [min_le_right z (3:ℝ)]
  have hU : 2+u = min y 3 := by unfold u;ring
  have hW : 2+w = min z 3 := by unfold w;ring
  obtain ⟨htV,hst⟩ := Mixed.cosine_caps h hU hu hs ht hs' ht'
  have harea : heron3 x (2+u) (2+w) ≤ 3*B^2 := by
    rw [h.heron]
    have hx' := h.hx
    apply heron3_mono le_rfl (hU.le.trans (min_le_left _ _)) (hW.le.trans (min_le_left _ _))
      (by linarith [h.xy,h.yz]) (by linarith [h.yz]) (h.nonobtuse hg)
      (by linarith) (by linarith) (by linarith)
  have hb := Mixed.mixed_bound h.hx hx hu huw hw' hsu htw htV hst
    (P := pFn y β) (Q := pFn z γ + max 0 (10-2*(90-γ)/3))
    (hP.imp And.left And.left) (hQ.imp And.right And.right) h.pos harea
  have hL := faceL_nonobtuse_long hw h.sum h.ha h.ab h.bc hg h.hx hy (hy.trans h.yz)
  have hX : Hsq x = 15*(x-1) := by unfold Hsq;rw [min_eq_left (by linarith)]
  linarith only [hb,hL,hX,pFn_le_zero hx α]

#print axioms lemma_3_2_mixed

/-- Wang–Yue–Zeng, Lemma 3.2, in sorted metric coordinates. -/
theorem lemma_3_2 (h : FaceMetric x y z α β γ B) (hw : FaceAdmissible a b c) :
    faceL a b c α β γ x y z + pFn x α + pFn y β + pFn z γ ≤ 100*(B-1) := by
  rcases le_total γ 90 with hg|hg
  · rcases le_total y 2 with hy|hy
    · exact lemma_3_2_short h hw hg hy
    rcases le_total x 2 with hx|hx
    · exact lemma_3_2_mixed h hw hg hx hy
    · exact lemma_3_2_large hw h.sum h.ha h.ab h.bc hg hx h.xy h.yz (h.nonobtuse hg)
        h.pos.le h.heron
  · exact lemma_3_2_right_or_obtuse h hw hg

#print axioms lemma_3_2

section SineLaw

variable {R : ℝ}

/-- Squared side from the sine rule, with angle measured in degrees. -/
def sideSq (R t : ℝ) := (2*R*Real.sin (t*Real.pi/180))^2

lemma sqrt_sideSq (hR : 0 < R) (ha : 0 < α) (ha' : α < 180) :
    Real.sqrt (sideSq R α) = 2*R*Real.sin (α*Real.pi/180) := by
  have hp := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < α*Real.pi/180 by positivity)
    (by nlinarith)
  exact Real.sqrt_sq (by positivity)

#print axioms sqrt_sideSq

lemma sideSq_order (hR : 0 < R) (ha : 0 < α) (hab : α ≤ β) (hs : α+β < 180) :
    sideSq R α ≤ sideSq R β := by
  have hp := Real.pi_pos
  have hsin : Real.sin (α*Real.pi/180) ≤ Real.sin (β*Real.pi/180) := by
    apply sub_nonneg.mp
    rw [Real.sin_sub_sin]
    have hu : 0 ≤ (β*Real.pi/180 - α*Real.pi/180)/2 := by nlinarith
    have hv : (β*Real.pi/180 - α*Real.pi/180)/2 ≤ Real.pi := by nlinarith
    have hc := Real.cos_nonneg_of_mem_Icc
      (show (β*Real.pi/180 + α*Real.pi/180)/2 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)
        from ⟨by nlinarith,by nlinarith⟩)
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hu hv)) hc
  have h0 := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ α*Real.pi/180 by positivity) (by nlinarith)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsin (by positivity)) _

#print axioms sideSq_order

lemma sideSq_cos (hR : 0 < R) (ha : 0 < α) (hb : 0 < β) (hg : 0 < γ)
    (hs : α+β+γ = 180) :
    2*Real.sqrt (sideSq R α)*Real.sqrt (sideSq R β)*Real.cos (γ*Real.pi/180) =
      sideSq R α + sideSq R β - sideSq R γ := by
  rw [sqrt_sideSq hR ha (by linarith),sqrt_sideSq hR hb (by linarith)]
  unfold sideSq
  rw [show γ*Real.pi/180 = Real.pi-(α*Real.pi/180+β*Real.pi/180) by
      rw [show γ = 180-(α+β) by linarith];ring, Real.cos_pi_sub,Real.sin_pi_sub,
      Real.sin_add,Real.cos_add]
  have h1 := Real.sin_sq_add_cos_sq (α*Real.pi/180)
  have h2 := Real.sin_sq_add_cos_sq (β*Real.pi/180)
  linarith only [congrArg (fun v => R^2*Real.sin (β*Real.pi/180)^2*v) h1,
    congrArg (fun v => R^2*Real.sin (α*Real.pi/180)^2*v) h2]

#print axioms sideSq_cos

/-- Derive all metric hypotheses using only the radius, ordered angles,
and the lower bound on the shortest side. -/
theorem metric_of_sine_rule (hR : 0 < R) (hR' : R ≤ 1)
    (ha : 0 < α) (hab : α ≤ β) (hbc : β ≤ γ) (hs : α+β+γ = 180)
    (hx : 1 ≤ sideSq R α) :
    FaceMetric (sideSq R α) (sideSq R β) (sideSq R γ) α β γ
      (bConst*Real.sqrt (sideSq R α)*Real.sqrt (sideSq R β)*Real.sin (γ*Real.pi/180)) := by
  have hp := Real.pi_pos
  have hb := ha.trans_le hab
  have hg := hb.trans_le hbc
  have hxy := sideSq_order hR ha hab (by linarith)
  have hyz := sideSq_order hR hb hbc (by linarith)
  have hy := hx.trans hxy
  have hγ := Real.sin_pos_of_pos_of_lt_pi (show 0 < γ*Real.pi/180 by positivity)
    (by nlinarith)
  have hz : sideSq R γ ≤ 4 := by
    have hu := mul_le_mul_of_nonneg_left (Real.sin_le_one (γ*Real.pi/180)) hR.le
    unfold sideSq
    nlinarith [mul_pos hR hγ]
  have hα : 30 ≤ α := by
    by_contra! h
    have hu := Real.strictMonoOn_sin
      (show α*Real.pi/180 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)
        from ⟨by nlinarith,by nlinarith⟩)
      (show Real.pi/6 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)
        from ⟨by linarith,by linarith⟩) (by nlinarith)
    rw [Real.sin_pi_div_six] at hu
    have hv : 1 ≤ Real.sqrt (sideSq R α) := by simpa using Real.sqrt_le_sqrt hx
    rw [sqrt_sideSq hR ha (by linarith)] at hv
    nlinarith
  have hcos := sideSq_cos hR ha hb hg hs
  have hx' : 0 < sideSq R α := by linarith
  have hy' : 0 < sideSq R β := by linarith
  refine ⟨hx,hxy,hyz,hz,hα,hab,hbc,hs,by unfold bConst;positivity,?_,
    sideSq_cos hR hb hg ha (by linarith),sideSq_cos hR ha hg hb (by linarith),hcos⟩
  unfold heron3 bConst
  rw [← hcos]
  have hsq : (2/Real.sqrt 3)^2 = 4/3 := by
    rw [div_pow,Real.sq_sqrt (by norm_num)];norm_num
  simp only [mul_pow,hsq,Real.sq_sqrt hx'.le,Real.sq_sqrt hy'.le]
  linarith only [congrArg (fun u => sideSq R α * sideSq R β * u)
    (Real.sin_sq_add_cos_sq (γ*Real.pi/180))]

#print axioms metric_of_sine_rule

/-- The same local inequality from the sine-rule parametrization, with no
separate angle bounds, cosine equations or normalized-area hypotheses. -/
theorem lemma_3_2_sine_rule (hR : 0 < R) (hR' : R ≤ 1)
    (ha : 0 < α) (hab : α ≤ β) (hbc : β ≤ γ) (hs : α+β+γ = 180)
    (hx : 1 ≤ sideSq R α) (hw : FaceAdmissible a b c) :
    let x := sideSq R α
    let y := sideSq R β
    let z := sideSq R γ
    faceL a b c α β γ x y z + pFn x α + pFn y β + pFn z γ ≤
      100*(bConst*Real.sqrt x*Real.sqrt y*Real.sin (γ*Real.pi/180)-1) :=
  lemma_3_2 (metric_of_sine_rule hR hR' ha hab hbc hs hx) hw

#print axioms lemma_3_2_sine_rule

end SineLaw

section Disk

variable {F I W : Type*}

/-- Weight q at the side opposite the given vertex occurrence. -/
def oppositeWeight (a : F × Fin 3 → ℝ) (p : F × Fin 3) : ℝ :=
  (∑ j, a (p.1,j)) - 3*a p

/-- Metric face hypotheses for a disk. Each face is indexed locally in
increasing side order, independently of its neighbors. -/
def DiskMetric (x θ : F × Fin 3 → ℝ) (area : F → ℝ) : Prop :=
  ∀ f, FaceMetric (x (f,0)) (x (f,1)) (x (f,2)) (θ (f,0)) (θ (f,1)) (θ (f,2)) (area f)

lemma FaceMetric.obtuse_cos (h : FaceMetric x y z α β γ B) (hg : γ > 90) :
    2 + 2*Real.sin ((γ-90)*Real.pi/180) ≤ z := by
  have hx := h.hx
  have hy := hx.trans h.xy
  have hX : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hY : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy
  have hp := Real.pi_pos
  have ht : γ ≤ 120 := by linarith [h.ha,h.ab,h.sum]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ (γ-90)*Real.pi/180 by nlinarith) (by nlinarith)
  have he : Real.sin ((γ-90)*Real.pi/180) = -Real.cos (γ*Real.pi/180) := by
    rw [show (γ-90)*Real.pi/180 = γ*Real.pi/180-Real.pi/2 by ring,
      Real.sin_sub,Real.sin_pi_div_two,Real.cos_pi_div_two]
    ring
  rw [he] at hs ⊢
  linarith only [h.cosC,hx,hy,mul_le_mul_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le hX hY) hs]

#print axioms FaceMetric.obtuse_cos

variable {X θ : F × Fin 3 → ℝ} {area : F → ℝ}

lemma DiskMetric.side (h : DiskMetric X θ area) (p : F × Fin 3) :
    1 ≤ X p ∧ θ p ≤ 120 ∧ (θ p > 90 → 2+2*Real.sin ((θ p-90)*Real.pi/180) ≤ X p) := by
  obtain ⟨f,j⟩ := p
  have hf := h f
  have hx := hf.hx
  have hxy := hf.xy
  have hyz := hf.yz
  have ha := hf.ha
  have hab := hf.ab
  have hbc := hf.bc
  have hs := hf.sum
  have h0 : θ (f,0) ≤ 90 := by linarith
  have h1 : θ (f,1) ≤ 90 := by linarith
  have h2 : θ (f,2) ≤ 120 := by linarith
  fin_cases j
  · exact ⟨hx,hab.trans (hbc.trans h2),fun ht => (h0.not_gt ht).elim⟩
  · exact ⟨hx.trans hxy,hbc.trans h2,fun ht => (h1.not_gt ht).elim⟩
  · exact ⟨hx.trans (hxy.trans hyz),h2,hf.obtuse_cos⟩

#print axioms DiskMetric.side

lemma DiskMetric.local_bound (h : DiskMetric X θ area) {A : F × Fin 3 → ℝ}
    (hw : ∀ p, oppositeWeight A p ≤ 2) (f : F) :
    (∑ j, A (f,j) * (60 - θ (f,j))) +
      ∑ j, edgeCharge (X (f,j)) (θ (f,j)) (oppositeWeight A (f,j)) ≤
      100*(area f - 1) := by
  have he0 : oppositeWeight A (f,0) = A (f,1)+A (f,2)-2*A (f,0) := by
    unfold oppositeWeight
    rw [Fin.sum_univ_three]
    dsimp
    ring
  have he1 : oppositeWeight A (f,1) = A (f,0)+A (f,2)-2*A (f,1) := by
    unfold oppositeWeight
    rw [Fin.sum_univ_three]
    dsimp
    ring
  have he2 : oppositeWeight A (f,2) = A (f,0)+A (f,1)-2*A (f,2) := by
    unfold oppositeWeight
    rw [Fin.sum_univ_three]
    dsimp
    ring
  have hw' : FaceAdmissible (A (f,0)) (A (f,1)) (A (f,2)) :=
    ⟨he0 ▸ hw (f,0),he1 ▸ hw (f,1),he2 ▸ hw (f,2)⟩
  have hl := lemma_3_2 (h f) hw'
  rw [Fin.sum_univ_three,Fin.sum_univ_three,he0,he1,he2]
  unfold faceL at hl
  unfold edgeCharge
  linarith only [hl]

#print axioms DiskMetric.local_bound

/-- Equation (3.3) with the local estimate proved rather than assumed. The
incidence bijection records both occurrences of every interior edge. -/
theorem lemma_3_1_metric [Fintype F] [Fintype I] [Fintype W]
    (e : (F × Fin 3) ≃ ((I × Bool) ⊕ W))
    (h : DiskMetric X θ area) (A : F × Fin 3 → ℝ) (len : W → ℝ)
    (hw : ∀ p, oppositeWeight A p ≤ 2)
    (shared : ∀ i, X (e.symm (.inl (i,true))) = X (e.symm (.inl (i,false))))
    (delaunay : ∀ i, θ (e.symm (.inl (i,true))) + θ (e.symm (.inl (i,false))) ≤ 180)
    (weights : ∀ i, oppositeWeight A (e.symm (.inl (i,true))) +
      oppositeWeight A (e.symm (.inl (i,false))) ≤ 2)
    (lengths : ∀ w, X (e.symm (.inr w)) = len w ^ 2) (hl : ∀ w, 1 ≤ len w) :
    (∑ f, ∑ j, A (f,j)*(60-θ (f,j))) ≤
      100*((∑ f, (area f-1)) + ∑ w, (len w-1)) := by
  apply disk_sum e (fun p => edgeCharge (X (e.symm p)) (θ (e.symm p))
    (oppositeWeight A (e.symm p))) (fun f => ∑ j, A (f,j)*(60-θ (f,j))) area len
  · intro f
    simp only [Equiv.symm_apply_apply]
    exact h.local_bound hw f
  · intro i
    obtain ⟨hx,ha,hca⟩ := h.side (e.symm (.inl (i,true)))
    obtain ⟨_,hb,hcb⟩ := h.side (e.symm (.inl (i,false)))
    rw [← shared i] at hcb ⊢
    exact interior_charge hx ha hb (delaunay i) hca hcb (hw _) (hw _) (weights i)
  · intro w
    obtain ⟨_,ha,hca⟩ := h.side (e.symm (.inr w))
    rw [lengths w] at hca ⊢
    exact boundary_charge (hl w) ha hca (hw _)

#print axioms lemma_3_1_metric

end Disk

end
end ErdosOlerCore
