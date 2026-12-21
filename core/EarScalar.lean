import EarPair

/-!
# Final scalar estimate for Lemma 9.1

Fix a and interpolate in c. The height √(d² − sin² a) is concave as a
function of d = 2 sin(c/2), by the two-dimensional Cauchy inequality.
For a > 60 split at c = 90. On the left, control the loss in the
principal angle by the increase in height. On the right it suffices to
use the minimum angle, a/2. Both resulting expressions are concave in c.
-/

namespace ErdosOlerCore.Ear
open Real
noncomputable section

def diag (c : ℝ) := 2*earSin (c/2)
def height (a c : ℝ) := √(diag c ^ 2 - earSin a ^ 2)
def angle (a c : ℝ) := earPrincipal (diag c) a

/-- Three choices of k, m, n give lower bounds on the scalar expression. -/
def test (a k m n c : ℝ) :=
  100*bConst*(earSin c + earSin a) + k*(height a c - 1 + earCos a) + m*c+n

variable {a c x y u v k m n : ℝ}

theorem sin_mix (hx : 0 ≤ x) (hx' : x ≤ 180) (hy : 0 ≤ y) (hy' : y ≤ 180)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v = 1) :
    u*earSin x + v*earSin y ≤ earSin (u*x + v*y) := by
  have hp := pi_pos
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show x*π/180 ∈ Set.Icc 0 π from ⟨by positivity,by nlinarith⟩)
    (show y*π/180 ∈ Set.Icc 0 π from ⟨by positivity,by nlinarith⟩) hu hv huv
  unfold earSin
  rw [show (u*x+v*y)*π/180 = u*(x*π/180)+v*(y*π/180) by ring]
  exact h

#print axioms sin_mix

theorem diag_mono (hx : 60 ≤ x) (hxy : x ≤ y) (hy : y ≤ 120) :
    diag x ≤ diag y := by
  unfold diag
  linarith only [ear_sin_mono (by linarith : (0 : ℝ) ≤ x/2)
    (show x/2 ≤ y/2 by linarith) (by linarith)]

#print axioms diag_mono

theorem diag_sixty : diag 60 = 1 := by
  unfold diag earSin
  rw [show 60/2*π/180 = π/6 by ring,sin_pi_div_six]
  norm_num

#print axioms diag_sixty

theorem diag_lower (hc : 60 ≤ c) (hc' : c ≤ 120) : 1 ≤ diag c :=
  diag_sixty ▸ diag_mono le_rfl hc hc'

#print axioms diag_lower

theorem height_sq (hc : 60 ≤ c) (hc' : c ≤ 120) (a : ℝ) :
    height a c ^ 2 = diag c ^ 2 - earSin a ^ 2 := by
  have hs : earSin a ^ 2 + earCos a ^ 2 = 1 := sin_sq_add_cos_sq _
  exact sq_sqrt (by nlinarith [diag_lower hc hc'])

#print axioms height_sq

/-- Cauchy for (sin a, height a x) and (sin a, height a y). -/
theorem height_product (hx : 60 ≤ x) (hx' : x ≤ 120) (hy : 60 ≤ y) (hy' : y ≤ 120)
    (a : ℝ) : earSin a ^ 2 + height a x * height a y ≤ diag x * diag y := by
  have h₁ := height_sq hx hx' a
  have h₂ := height_sq hy hy' a
  have hp : 0 ≤ diag x * diag y := by nlinarith [diag_lower hx hx',diag_lower hy hy']
  have he : (diag x*diag y)^2 - (earSin a^2 + height a x*height a y)^2 =
      (earSin a*(height a x-height a y))^2 := by
    rw [mul_pow,show diag x^2 = height a x^2 + earSin a^2 by linarith,
      show diag y^2 = height a y^2 + earSin a^2 by linarith]
    ring
  exact le_of_sq_le_sq (by linarith only [he,sq_nonneg (earSin a*(height a x-height a y))]) hp

#print axioms height_product

theorem height_mix (hx : 60 ≤ x) (hx' : x ≤ 120) (hy : 60 ≤ y) (hy' : y ≤ 120)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v = 1) (a : ℝ) :
    u*height a x + v*height a y ≤ height a (u*x+v*y) := by
  have hd : u*diag x + v*diag y ≤ diag (u*x+v*y) := by
    have h := sin_mix (by linarith : 0 ≤ x/2) (by linarith)
      (by linarith : 0 ≤ y/2) (by linarith) hu hv huv
    unfold diag
    rw [show (u*x+v*y)/2 = u*(x/2)+v*(y/2) by ring]
    linarith only [h]
  have hd₀ : 0 ≤ u*diag x + v*diag y := by
    have hi : 0 ≤ diag x := by linarith [diag_lower hx hx']
    have hj : 0 ≤ diag y := by linarith [diag_lower hy hy']
    positivity
  apply le_trans _ (Real.le_sqrt_of_sq_le (show
    (u*height a x + v*height a y)^2 ≤ diag (u*x+v*y)^2 - earSin a^2 from ?_))
  · exact le_rfl
  linarith only [pow_le_pow_left₀ hd₀ hd 2,
    congrArg (fun z : ℝ => u^2*z) (height_sq hx hx' a),
    congrArg (fun z : ℝ => v^2*z) (height_sq hy hy' a),
    congrArg (fun z : ℝ => z^2*earSin a^2) huv,
    mul_le_mul_of_nonneg_left (height_product hx hx' hy hy' a) (mul_nonneg hu hv)]

#print axioms height_mix

theorem test_nonneg (hx : 60 ≤ x) (hxc : x ≤ c) (hcy : c ≤ y) (hy : y ≤ 120)
    (hk : 0 ≤ k) (h₁ : 0 ≤ test a k m n x) (h₂ : 0 ≤ test a k m n y) :
    0 ≤ test a k m n c := by
  rcases eq_or_lt_of_le (hxc.trans hcy) with h|h
  · rw [show c=x by linarith]
    exact h₁
  let u := (y-c)/(y-x)
  let v := (c-x)/(y-x)
  have hu : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hv : 0 ≤ v := div_nonneg (by linarith) (by linarith)
  have huv : u+v=1 := by
    unfold u v
    rw [← add_div,show y-c+(c-x) = y-x by ring,div_self (by linarith)]
  have hc : c = u*x+v*y := by
    unfold u v
    have hne : y-x ≠ 0 := by linarith
    field_simp
    ring
  have hs := sin_mix (by linarith : 0 ≤ x) (by linarith)
    (by linarith : 0 ≤ y) (by linarith) hu hv huv
  have ht := height_mix hx (by linarith) (by linarith) hy hu hv huv a
  rw [hc]
  unfold test at *
  have hb : 0 ≤ bConst := by linarith [bConst_bounds.1]
  linarith only [mul_nonneg hu h₁,mul_nonneg hv h₂,
    mul_le_mul_of_nonneg_left hs hb,mul_le_mul_of_nonneg_left ht hk,
    congrArg (fun z : ℝ => z*(100*bConst*earSin a + k*(-1+earCos a) + n)) huv]

#print axioms test_nonneg

theorem sin_sixty : earSin 60 = √3/2 := by
  unfold earSin
  rw [show 60*π/180 = π/3 by ring,sin_pi_div_three]

#print axioms sin_sixty

theorem sin_ninety : earSin 90 = 1 := by
  unfold earSin
  rw [show 90*π/180 = π/2 by ring,sin_pi_div_two]

#print axioms sin_ninety

theorem sin_thirty : earSin 30 = 1/2 := by
  unfold earSin
  rw [show 30*π/180 = π/6 by ring,sin_pi_div_six]

#print axioms sin_thirty

theorem sin_double (a : ℝ) : earSin (2*a) = 2*earSin a*earCos a := by
  unfold earSin earCos
  rw [show 2*a*π/180 = 2*(a*π/180) by ring,sin_two_mul]

#print axioms sin_double

theorem sin_supp (a : ℝ) : earSin (180-a) = earSin a := by
  unfold earSin
  rw [show (180-a)*π/180 = π-a*π/180 by ring,sin_pi_sub]

#print axioms sin_supp

theorem sin_nonneg (ha : 0 ≤ a) (ha' : a ≤ 180) : 0 ≤ earSin a := by
  have hp := pi_pos
  exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)

#print axioms sin_nonneg

theorem cos_nonneg (ha : 0 ≤ a) (ha' : a ≤ 90) : 0 ≤ earCos a := by
  have hp := pi_pos
  exact cos_nonneg_of_mem_Icc ⟨by nlinarith,by nlinarith⟩

#print axioms cos_nonneg

theorem diag_sq (a : ℝ) : diag a ^ 2 = 2-2*earCos a := by
  unfold diag earCos earSin
  rw [show a*π/180 = 2*(a/2*π/180) by ring,cos_two_mul_eq_one_sub]
  ring

#print axioms diag_sq

theorem b_sqrt : bConst*√3 = 2 := by
  unfold bConst
  field_simp

#print axioms b_sqrt

theorem b_sq : 3*bConst = 2*√3 := by
  have h := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  linarith only [congrArg (fun z : ℝ => z*√3) b_sqrt,congrArg (fun z : ℝ => z*bConst) h]

#print axioms b_sq

theorem sin_low_chord (hx : 30 ≤ x) (hx' : x ≤ 90) :
    100 + 5/3*(x-30) ≤ 200*earSin x := by
  have h := sin_mix (by norm_num : (0 : ℝ) ≤ 30) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 90) (by norm_num)
    (by linarith : 0 ≤ (90-x)/60) (by linarith : 0 ≤ (x-30)/60) (by ring)
  rw [show (90-x)/60*30+(x-30)/60*90=x by ring,sin_thirty,sin_ninety] at h
  linarith

#print axioms sin_low_chord

theorem low_left (ha : 30 ≤ a) (ha' : a ≤ 60) :
    0 ≤ test a (100*bConst*earSin a) (-5/3) (-100) 60 := by
  have hs : earSin a^2+earCos a^2=1 := sin_sq_add_cos_sq _
  have ht : height a 60 = earCos a := by
    unfold height
    rw [diag_sixty,show (1:ℝ)^2-earSin a^2=earCos a^2 by linarith,
      sqrt_sq (cos_nonneg (by linarith) (by linarith))]
  have h := ear_sin_lower (show 60 ≤ 2*a by linarith) (by linarith)
  rw [sin_double] at h
  unfold test
  rw [ht,sin_sixty]
  linarith only [h,b_sqrt]

#print axioms low_left

theorem low_right (ha : 30 ≤ a) (ha' : a ≤ 60) :
    0 ≤ test a (100*bConst*earSin a) (-5/3) (-100) (2*a) := by
  have ht : height a (2*a) = √3 * earSin a := by
    have h : diag (2*a) = 2*earSin a := by unfold diag; rw [show 2*a/2=a by ring]
    have he : (2*earSin a)^2 - earSin a^2 = (√3 * earSin a)^2 := by
      rw [mul_pow (√3),sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    unfold height
    rw [h,he,sqrt_sq (mul_nonneg (by positivity) (sin_nonneg (by linarith) (by linarith)))]
  have he : earSin (2*a-30) = √3*earSin a*earCos a - 1/2 + earSin a^2 := by
    unfold earSin earCos
    rw [show (2*a-30)*π/180 = 2*(a*π/180)-π/6 by ring,sin_sub,sin_two_mul,
      cos_two_mul_eq_one_sub,cos_pi_div_six,sin_pi_div_six]
    ring
  have h := sin_low_chord (show 30 ≤ 2*a-30 by linarith) (by linarith)
  rw [he] at h
  unfold test
  rw [ht,sin_double]
  linarith only [h,congrArg (fun z : ℝ => z*earSin a*earCos a) b_sq,
    congrArg (fun z : ℝ => z*earSin a^2) b_sqrt]

#print axioms low_right

theorem low (ha : 30 ≤ a) (ha' : a ≤ 60) (hc : 60 ≤ c) (hc' : c ≤ 2*a) :
    EarScalar a c (diag c) (angle a c) := by
  have hs := sin_nonneg (by linarith : 0 ≤ a) (by linarith)
  have hb : 0 ≤ bConst := by linarith [bConst_bounds.1]
  have h := test_nonneg le_rfl hc hc' (by linarith) (by positivity)
    (low_left ha ha') (low_right ha ha')
  unfold EarScalar earSlope
  rw [ite_eq_right (not_lt.mpr ((min_le_left a c).trans ha'))]
  unfold test height at h
  unfold earM
  linarith only [h]

#print axioms low

theorem height_left (a : ℝ) : height a a = 1-earCos a := by
  have hs : earSin a^2+earCos a^2=1 := sin_sq_add_cos_sq _
  unfold height
  rw [diag_sq,show 2-2*earCos a-earSin a^2=(1-earCos a)^2 by linarith,
    sqrt_sq (sub_nonneg.mpr (show earCos a ≤ 1 from cos_le_one _))]

#print axioms height_left

theorem height_right (ha : 60 ≤ a) (ha' : a ≤ 90) :
    height a (180-a) = 1+earCos a := by
  have hs : earSin a^2+earCos a^2=1 := sin_sq_add_cos_sq _
  have ht : earCos (180-a) = -earCos a := by
    unfold earCos
    rw [show (180-a)*π/180 = π-a*π/180 by ring,cos_pi_sub]
  unfold height
  rw [diag_sq,ht,show 2-2*(-earCos a)-earSin a^2=(1+earCos a)^2 by linarith,
    sqrt_sq (by linarith [cos_nonneg (by linarith) ha'])]

#print axioms height_right

theorem height_ninety (a : ℝ) : 1 ≤ height a 90 := by
  have ht : earCos 90 = 0 := by
    unfold earCos
    rw [show 90*π/180 = π/2 by ring,cos_pi_div_two]
  have hs : earSin a^2+earCos a^2=1 := sin_sq_add_cos_sq _
  unfold height
  rw [diag_sq,ht]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

#print axioms height_ninety

theorem sin_small_chord (hx : 0 ≤ x) (hx' : x ≤ 60) :
    x/60 ≤ bConst*earSin x := by
  have h := sin_mix (le_refl 0) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 60) (by norm_num)
    (by linarith : 0 ≤ (60-x)/60) (by linarith : 0 ≤ x/60) (by ring)
  rw [show (60-x)/60*0+x/60*60=x by ring,
    show earSin 0 = 0 by simp [earSin],sin_sixty] at h
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ bConst by linarith [bConst_bounds.1]),
    congrArg (fun z : ℝ => x*z) b_sqrt]

#print axioms sin_small_chord

theorem cos_high_chord (ha : 60 ≤ a) (ha' : a ≤ 90) :
    (90-a)/60 ≤ earCos a := by
  have h := sin_mix (le_refl 0) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 30) (by norm_num)
    (by linarith : 0 ≤ (a-60)/30) (by linarith : 0 ≤ (90-a)/30) (by ring)
  rw [show (a-60)/30*0+(90-a)/30*30=90-a by ring,
    show earSin 0 = 0 by simp [earSin],sin_thirty,
    show earSin (90-a) = earCos a by
      unfold earSin earCos
      rw [show (90-a)*π/180=π/2-a*π/180 by ring,sin_pi_div_two_sub]] at h
  linarith

#print axioms cos_high_chord

theorem high_left (ha : 60 ≤ a) (ha' : a ≤ 90) (k : ℝ) :
    0 ≤ test a k (-4/3) (a/3-140) a := by
  unfold test
  rw [height_left]
  linarith only [ear_sin_chord ha ha']

#print axioms high_left

theorem high_right (ha : 60 ≤ a) (ha' : a ≤ 90) :
    0 ≤ test a (100*bConst*earSin a) (-4/3) (a-200) (180-a) := by
  have h := sin_small_chord (show 0 ≤ 180-2*a by linarith) (by linarith)
  rw [sin_supp,sin_double] at h
  unfold test
  rw [height_right ha ha',sin_supp]
  linarith only [h,ear_sin_chord ha ha']

#print axioms high_right

theorem high_middle (ha : 60 ≤ a) (ha' : a ≤ 90) {K : ℝ} (hK : 0 ≤ K) (hk : K ≤ k)
    (hn : 0 ≤ 115 + 100 + (a-60)/2 + K*((90-a)/60) -120 + n) :
    0 ≤ test a k (-4/3) n 90 := by
  have hcos := cos_high_chord ha ha'
  have h₁ : (90-a)/60 ≤ height a 90 - 1 + earCos a := by
    linarith [height_ninety a]
  have h₂ := mul_le_mul hk h₁ (by linarith) (hK.trans hk)
  unfold test
  rw [sin_ninety]
  linarith only [hn,h₂,ear_sin_chord ha ha',bConst_bounds.1]

#print axioms high_middle

theorem high_first (ha : 60 ≤ a) (ha' : a ≤ 90) (hac : a ≤ c) (hc : c ≤ 90) :
    0 ≤ test a ((100*bConst-40)*earSin a) (-4/3) (a/3-140) c := by
  have hk : 60 ≤ (100*bConst-40)*earSin a := by
    linarith [ear_sin_lower ha (by linarith : a ≤ 120),show earSin a ≤ 1 from sin_le_one _]
  exact test_nonneg ha hac hc (by norm_num) (by linarith)
    (high_left ha ha' _) (high_middle ha ha' (by norm_num) hk (by linarith))

#print axioms high_first

theorem high_second (ha : 60 ≤ a) (ha' : a ≤ 90) (hc : 90 ≤ c) (hac : c ≤ 180-a) :
    0 ≤ test a (100*bConst*earSin a) (-4/3) (a-200) c := by
  have hk : 100 ≤ 100*bConst*earSin a := by linarith [ear_sin_lower ha (by linarith)]
  exact test_nonneg (by norm_num) hc hac (by linarith) (by linarith)
    (high_middle ha ha' (by norm_num) hk (by linarith)) (high_right ha ha')

#print axioms high_second

theorem sin_compl (a : ℝ) : earSin (90-a) = earCos a := by
  unfold earSin earCos
  rw [show (90-a)*π/180=π/2-a*π/180 by ring,sin_pi_div_two_sub]

#print axioms sin_compl

theorem angle_bounds (ha : 60 ≤ a) (ha' : a ≤ 90) (hac : a ≤ c) (hca : c ≤ 180-a) :
    a/2 ≤ angle a c ∧ angle a c ≤ 90-a/2 := by
  have hd := diag_lower (ha.trans hac) (by linarith)
  obtain ⟨h₁,h₂,he⟩ := ear_principal_spec hd (by linarith) ha'
  change 0 ≤ angle a c at h₁
  change angle a c ≤ 90 at h₂
  change diag c * earSin (angle a c) = earSin a at he
  have hbase : diag a * earSin (90-a/2) = earSin a := by
    unfold diag
    rw [sin_compl,← sin_double,show 2*(a/2)=a by ring]
  have htop : diag (180-a) * earSin (a/2) = earSin a := by
    unfold diag
    rw [show (180-a)/2=90-a/2 by ring]
    unfold diag at hbase
    linarith only [hbase]
  constructor
  · by_contra! hn
    have hi := ear_sin_strict h₁ hn (by linarith)
    have hlo := mul_lt_mul_of_pos_left hi (by linarith : 0 < diag c)
    have hhi := mul_le_mul_of_nonneg_right
      (diag_mono (ha.trans hac) hca (by linarith))
      (sin_nonneg (by linarith : 0 ≤ a/2) (by linarith))
    linarith only [hlo,hhi,he,htop]
  · by_contra! hn
    have hi := ear_sin_strict (by linarith) hn h₂
    have hlo := mul_lt_mul_of_pos_left hi (by linarith : 0 < diag c)
    have hhi := mul_le_mul_of_nonneg_right (diag_mono ha hac (by linarith))
      (sin_nonneg (by linarith : 0 ≤ 90-a/2) (by linarith))
    linarith only [hlo,hhi,he,hbase]

#print axioms angle_bounds

theorem sin_gap (hx : 0 ≤ x) (hx' : x ≤ 30) : x ≤ 60*earSin x := by
  have h := sin_mix (le_refl 0) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 30) (by norm_num)
    (by linarith : 0 ≤ (30-x)/30) (by linarith : 0 ≤ x/30) (by ring)
  rw [show (30-x)/30*0+x/30*30=x by ring,
    show earSin 0 = 0 by simp [earSin],sin_thirty] at h
  linarith

#print axioms sin_gap

theorem height_angle (ha : 60 ≤ a) (ha' : a ≤ 90) (hac : a ≤ c) (hca : c ≤ 180-a) :
    90-a/2-angle a c ≤ 60*earSin a*(height a c - 1 + earCos a) := by
  have hd := diag_lower (ha.trans hac) (by linarith)
  have hd' := diag_lower ha (by linarith)
  have hbase : diag a * earSin (90-a/2) = earSin a := by
    unfold diag
    rw [sin_compl,← sin_double,show 2*(a/2)=a by ring]
  have htop : diag c * earSin (angle a c) = earSin a :=
    (ear_principal_spec hd (by linarith) ha').2.2
  obtain ⟨hδ,hδ'⟩ := angle_bounds ha ha' hac hca
  have h₁ : height a a = diag a * earCos (90-a/2) :=
    add_left_cancel (ear_m_cos hd' (by linarith) (by linarith) hbase)
  have h₂ : height a c = diag c * earCos (angle a c) :=
    add_left_cancel (ear_m_cos hd (by linarith) (by linarith) htop)
  have he : diag a * diag c * earSin (90-a/2-angle a c) =
      earSin a * (height a c - height a a) := by
    rw [h₁,h₂,show earSin (90-a/2-angle a c) =
        earSin (90-a/2)*earCos (angle a c)-earCos (90-a/2)*earSin (angle a c) by
      unfold earSin earCos
      rw [show (90-a/2-angle a c)*π/180 = (90-a/2)*π/180 - angle a c*π/180 by ring,sin_sub]]
    linarith only [congrArg (fun z : ℝ => z*diag c*earCos (angle a c)) hbase,
      congrArg (fun z : ℝ => z*diag a*earCos (90-a/2)) htop]
  rw [height_left] at he
  have h₃ := sin_gap (show 0 ≤ 90-a/2-angle a c by linarith) (by linarith)
  have h₄ := mul_le_mul_of_nonneg_right (show 1 ≤ diag a * diag c by nlinarith)
    (show 0 ≤ earSin (90-a/2-angle a c) by linarith)
  linarith only [he,h₃,h₄]

#print axioms height_angle

theorem high (ha : 60 < a) (ha' : a ≤ 90) (hac : a ≤ c) (hca : c ≤ 180-a) :
    EarScalar a c (diag c) (angle a c) := by
  unfold EarScalar earSlope
  rw [ite_eq_left (lt_min ha (ha.trans_le hac))]
  change 0 ≤ 100*bConst*(earSin c + (earCos a + height a c)*earSin a)
    - 200 - 5/3*(c-60) + 2/3*(a+angle a c+c/2-150)
  rcases le_total c 90 with h|h
  · have h₁ := high_first ha.le ha' hac h
    have h₂ := height_angle ha.le ha' hac hca
    unfold test at h₁
    linarith only [h₁,h₂]
  · have h₁ := high_second ha.le ha' h hca
    have h₂ := (angle_bounds ha.le ha' hac hca).1
    unfold test at h₁
    linarith only [h₁,h₂]

#print axioms high

end
end ErdosOlerCore.Ear

namespace ErdosOlerCore

theorem ear_scalar_goal : EarScalarGoal := by
  intro a c hc _ hca hac hd
  rcases le_or_gt a 60 with h|h
  · exact Ear.low (by linarith) h hc.le (by linarith)
  · exact Ear.high h (by linarith) hac.le (by linarith)

#print axioms ear_scalar_goal

/-- Wang–Yue–Zeng Lemma 9.1, inequality (9.2), for the two sets of triangle
metrics. The shared diagonal d satisfies both cosine laws. The Delaunay
condition and the circumradius bound supply hd and hrad respectively. -/
theorem lemma_9_1 {u v d ψ φ a r s β γ c : ℝ}
    (h : EarTriangle u v d ψ φ a (earExcess a u v + 1))
    (k : EarTriangle r s d β γ c (earExcess c r s + 1))
    (hd : a+c ≤ 180) (hrad : d ≤ 2*earSin a)
    (hlaw : d^2 = u^2+v^2-2*u*v*earCos a)
    (hlaw' : d^2 = r^2+s^2-2*r*s*earCos c) :
    EarBound a c φ ψ β γ u v r s :=
  lemma_9_1_of_scalar ear_scalar_goal h k hd hrad hlaw hlaw'

#print axioms lemma_9_1

end ErdosOlerCore
