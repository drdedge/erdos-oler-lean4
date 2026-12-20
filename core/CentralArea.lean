import ErdosOlerCore

/-!
# The central triangle (Section 9.4)

Angles are measured in degrees. The proof of (9.10) uses the ear angle as
parameter. For central angles up to 90°, replacing the squared side by
`chord c` gives a lower bound for the gap. The remaining nonlinear term is
a translated sine on its concavity interval. For obtuse central angles the
circumradius bound gives the endpoint directly.

We split at 50° instead of 49°. A cotangent estimate around 45° and sine
interpolation on [30°, 60°] replace numerical checks at the minimizers.
The two forms of the conclusion are `lemma_9_4_cot` and `lemma_9_4`.
-/
namespace ErdosOlerCore.Central
open Real Set
noncomputable section

def rad (a : ℝ) := a * π / 180

def earPenalty (c : ℝ) := 4 / 3 * (c - 60) - 100 * (bConst * sin (rad c) - 1)

theorem earPenalty_sixty : earPenalty 60 = 0 := by
  have hs : √3 ≠ 0 := by positivity
  unfold earPenalty bConst rad
  rw [show (60 : ℝ) * π / 180 = π / 3 by ring, sin_pi_div_three]
  field_simp
  ring

#print axioms earPenalty_sixty

theorem earPenalty_strictMono : StrictMonoOn earPenalty (Icc 60 120) := by
  intro c hc d hd h
  have hp := pi_pos
  have hcd : rad c < rad d := by unfold rad; gcongr
  have hc' : π / 3 ≤ rad c := by unfold rad; nlinarith [hc.1]
  have hd' : rad d ≤ π := by unfold rad; nlinarith [hd.2]
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope sin cos hcd continuous_sin.continuousOn
    (fun x _ => hasDerivAt_sin x)
  have ht' : cos t ≤ 1 / 2 := by
    rw [← cos_pi_div_three]
    exact strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.1])
  rw [he, div_le_iff₀ (sub_pos.mpr hcd)] at ht'
  have hs : 1.7 < √3 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg 3]
  have hb : bConst ≤ 1.2 := by
    unfold bConst
    rw [div_le_iff₀ (by linarith : 0 < √3)]
    linarith
  have hp' : bConst * π < 4 := by nlinarith [pi_lt_d2]
  have hu := mul_le_mul_of_nonneg_left ht' (show 0 ≤ bConst by unfold bConst; positivity)
  unfold earPenalty rad at *
  linarith [mul_lt_mul_of_pos_right hp' (sub_pos.mpr h)]

#print axioms earPenalty_strictMono


def cap (a x : ℝ) := min 120 (min (180 - a) (2 * arcsin (√x / 2) * 180 / π))

theorem cap_mem {a x : ℝ} (ha : a ≤ 120) (hx : 1 ≤ x) : cap a x ∈ Icc 60 120 := by
  refine ⟨le_min (by norm_num) (le_min (by linarith) ?_), min_le_left _ _⟩
  have hr : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
  have hi : π / 6 ≤ arcsin (√x / 2) := by
    calc π / 6 = arcsin (sin (π / 6)) :=
        (arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])).symm
      _ ≤ _ := arcsin_le_arcsin (by rw [sin_pi_div_six]; linarith)
  rw [le_div_iff₀ pi_pos]
  linarith

#print axioms cap_mem

theorem ear_le_cap {a x c r s : ℝ} (hc : c ∈ Icc 0 120) (hac : a + c ≤ 180)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hx : x = r^2 + s^2 - 2*r*s*cos (rad c)) :
    c ≤ cap a x := by
  refine le_min hc.2 (le_min (by linarith) ?_)
  have hp := pi_pos
  let t := rad c / 2
  have ht : 0 ≤ t := by unfold t rad; have := hc.1; positivity
  have ht' : t ≤ π / 2 := by unfold t rad; nlinarith [hc.2]
  have hcos : cos (rad c) = 1 - 2 * sin t ^ 2 := by
    rw [show rad c = 2*t by unfold t; ring, cos_two_mul']
    linarith [sin_sq_add_cos_sq t]
  rw [hcos] at hx
  have hrs : 1 ≤ r*s := by nlinarith
  have hsq : (2 * sin t)^2 ≤ x := by
    nlinarith [sq_nonneg (r-s), mul_nonneg (sub_nonneg.mpr hrs) (sq_nonneg (sin t))]
  have hroot : 2 * sin t ≤ √x := by
    apply (le_abs_self _).trans
    simpa only [sqrt_sq_eq_abs] using sqrt_le_sqrt hsq
  have hi := arcsin_le_arcsin (show sin t ≤ √x / 2 by linarith)
  rw [arcsin_sin (by linarith) ht'] at hi
  rw [le_div_iff₀ hp]
  unfold t rad at hi
  linarith

#print axioms ear_le_cap

theorem sine_normalized {θ : ℝ} (ht : θ ∈ Icc 60 120) :
    1 ≤ bConst * sin (rad θ) := by
  have h₁ : π/3 ≤ rad θ := by unfold rad; nlinarith [ht.1, pi_pos]
  have h₂ : rad θ ≤ π-π/3 := by unfold rad; nlinarith [ht.2, pi_pos]
  have hp := pi_pos
  have h : sin (π/3) ≤ sin (rad θ) := by
    rcases le_total (rad θ) (π/2) with h | h
    · exact strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, h⟩ h₁
    · rw [← sin_pi_sub (rad θ)]
      exact strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  rw [sin_pi_div_three] at h
  unfold bConst
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < √3)]
  linarith

#print axioms sine_normalized

/-- The ear charge estimate for C ≥ 60 follows from the side surpluses.
For C < 60 one needs a bound by the area surplus alone. -/
theorem ear_charge {a x c r s R : ℝ} (hcap : cap a x ∈ Icc 60 120)
    (hc : c ≤ cap a x) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hlarge : 60 ≤ c → R ≤ 100 * ((r - 1) + (s - 1)))
    (hsmall : c < 60 → R ≤ 100 * (bConst * sin (rad c) * (r*s) - 1)) :
    4 / 3 * (c - 60) + R ≤
      100 * (bConst * sin (rad c) * (r*s) - 1) + earPenalty (cap a x) := by
  rcases lt_or_ge c 60 with h | h
  · have hm := earPenalty_strictMono.monotoneOn (show (60 : ℝ) ∈ Icc 60 120 by
      constructor <;> norm_num) hcap hcap.1
    rw [earPenalty_sixty] at hm
    linarith [hsmall h]
  have hu := hc.trans hcap.2
  have hb := sine_normalized (show c ∈ Icc 60 120 from ⟨h, hu⟩)
  have hm := earPenalty_strictMono.monotoneOn ⟨h, hu⟩ hcap hc
  unfold earPenalty at *
  have hrs : 1 ≤ r*s := by nlinarith
  nlinarith [hlarge h, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hrs)]

#print axioms ear_charge


/-- The squared opposite side corresponding to a unit isosceles ear. -/
def chord (c : ℝ) := 2 - 2 * cos (rad c)

def gap (k a x c : ℝ) :=
  50 * bConst * x * (cos (rad a) / sin (rad a)) - 20 + k * (a - 60) - earPenalty c

theorem rad_mono : StrictMono rad := by
  intro a b hab
  unfold rad
  gcongr

#print axioms rad_mono

theorem sin_pos {a : ℝ} (ha : 30 ≤ a) (hu : a ≤ 120) : 0 < sin (rad a) := by
  apply sin_pos_of_pos_of_lt_pi
  · unfold rad; have : 0 < a := by linarith
    positivity
  · unfold rad; nlinarith [pi_pos]

#print axioms sin_pos

theorem chord_le {a x : ℝ} (ha : a ≤ 120) (hx : 1 ≤ x) : chord (cap a x) ≤ x := by
  have hp := pi_pos
  have hm := cap_mem ha hx
  have hlim : cap a x ≤ 2 * arcsin (√x / 2) * 180 / π :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  rw [le_div_iff₀ hp] at hlim
  let t := rad (cap a x) / 2
  have ht : 0 ≤ t := by
    unfold t rad
    have : 0 ≤ cap a x := by linarith [hm.1]
    positivity
  have ht' : t ≤ arcsin (√x / 2) := by unfold t rad; linarith
  have he : cos (rad (cap a x)) = 1 - 2 * sin t ^ 2 := by
    rw [show rad (cap a x) = 2*t by unfold t; ring, cos_two_mul']
    linarith [sin_sq_add_cos_sq t]
  unfold chord
  rw [he]
  by_cases h : x ≤ 4
  · have hu : √x / 2 ≤ 1 := by
      have := sqrt_le_sqrt h
      norm_num at this
      nlinarith [sq_sqrt (show 0 ≤ x by linarith), sqrt_nonneg x]
    have hsin := strictMonoOn_sin.monotoneOn (show t ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith, ht'.trans (arcsin_le_pi_div_two _)⟩)
      ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩ ht'
    rw [sin_arcsin (by linarith [sqrt_nonneg x]) hu] at hsin
    have hn := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [arcsin_le_pi_div_two (√x/2)])
    nlinarith [sq_sqrt (show 0 ≤ x by linarith)]
  · nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]

#print axioms chord_le

theorem cap_le_twice {a x : ℝ} (ha : 30 ≤ a) (hu : a ≤ 90)
    (hx : x ≤ 4 * sin (rad a)^2) : cap a x ≤ 2*a := by
  have hp := pi_pos
  have hr : rad a ≤ π / 2 := by unfold rad; nlinarith
  have hs := sin_pos ha (by linarith)
  have hsx : √x ≤ 2 * sin (rad a) := by
    rw [← sqrt_sq (by positivity : 0 ≤ 2 * sin (rad a))]
    exact sqrt_le_sqrt (by linarith)
  have hi := arcsin_le_arcsin (show √x / 2 ≤ sin (rad a) by linarith)
  rw [arcsin_sin (by unfold rad; nlinarith) hr] at hi
  refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
  rw [div_le_iff₀ hp]
  unfold rad at hi
  linarith

#print axioms cap_le_twice

/-- Reparametrising by the ear angle makes the nonlinear part a translated sine. -/
theorem chord_gap (k c : ℝ) {a : ℝ} (ha : 30 ≤ a) (hu : a ≤ 120) :
    gap k a (chord c) c =
      100 * bConst / sin (rad a) *
        (cos (rad a) + sin (rad a + rad c - π / 2)) +
      k * (a - 60) - 40 - 4 / 3 * c := by
  have hs := (sin_pos ha hu).ne'
  unfold gap chord earPenalty
  rw [sin_sub_pi_div_two, cos_add]
  field_simp
  ring

#print axioms chord_gap

theorem chord_gap_concave (k : ℝ) {a : ℝ} (ha : 30 ≤ a) (hu : a ≤ 120) :
    ConcaveOn ℝ (Icc 60 (180-a)) (fun c => gap k a (chord c) c) := by
  let t := fun c => rad a + rad c - π/2
  have hm : ∀ c ∈ Icc 60 (180-a), t c ∈ Icc 0 π := by
    intro c hc
    unfold t rad
    constructor
    · nlinarith [hc.1, pi_pos]
    · nlinarith [hc.2, pi_pos]
  refine ⟨convex_Icc _ _, ?_⟩
  intro c hc d hd u v hu' hv huv
  simp only [smul_eq_mul, chord_gap _ _ ha hu]
  have hsin := strictConcaveOn_sin_Icc.concaveOn.2 (hm c hc) (hm d hd) hu' hv huv
  simp only [smul_eq_mul] at hsin
  have he : u * t c + v * t d = t (u*c+v*d) := by
    unfold t rad
    linear_combination (a * π / 180 - π / 2) * huv
  rw [he] at hsin
  have hn : 0 ≤ 100 * bConst / sin (rad a) := by
    have := sin_pos ha hu
    unfold bConst
    positivity
  unfold t at hsin
  linear_combination (100 * bConst / sin (rad a)) * hsin +
    (100 * bConst / sin (rad a) * cos (rad a) + k * (a - 60) - 40) * huv

#print axioms chord_gap_concave

theorem b_bounds : 1.1547 ≤ bConst ∧ bConst ≤ 1.1548 := by
  have h : 0 < √3 := by positivity
  have hsq := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hl : 1.732 ≤ √3 := by nlinarith
  have hu : √3 ≤ 1.732051 := by nlinarith
  unfold bConst
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith

#print axioms b_bounds

theorem b_pi_bounds : 2.015 ≤ 100 * bConst * π / 180 ∧
    100 * bConst * π / 180 ≤ 2.016 := by
  obtain ⟨hl, hu⟩ := b_bounds
  constructor <;> nlinarith [pi_gt_d4, pi_lt_d4]

#print axioms b_pi_bounds

theorem chord_sixty : chord 60 = 1 := by
  unfold chord rad
  rw [show (60:ℝ) * π / 180 = π / 3 by ring, cos_pi_div_three]
  norm_num

#print axioms chord_sixty

/-- To the left of 45 degrees the cotangent admits a quadratic lower bound. -/
theorem cot_left {a : ℝ} (ha : 30 ≤ a) (hu : a ≤ 45) :
    1 + 2 * rad (45-a) + 2 * rad (45-a)^2 ≤ cos (rad a) / sin (rad a) := by
  let t := rad (45-a)
  have hp := pi_pos
  have ht : 0 ≤ t := by unfold t rad; nlinarith
  have ht' : t < π/2 := by unfold t rad; nlinarith
  have hc := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith, ht'⟩)
  have htan := le_tan ht ht'
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at htan
  have h₁ : t * (cos t - sin t) ≤ sin t := by
    nlinarith [mul_nonneg ht (sin_nonneg_of_nonneg_of_le_pi ht (by linarith))]
  have h₂ : (1 + 2*t + 2*t^2) * (cos t - sin t) ≤ cos t + sin t := by
    linarith [mul_le_mul_of_nonneg_left h₁ ht]
  rw [le_div_iff₀ (sin_pos ha (by linarith))]
  have he : rad a = π / 4 - t := by unfold t rad; ring
  rw [he, sin_sub, cos_sub, sin_pi_div_four, cos_pi_div_four]
  change (1 + 2*t + 2*t^2) * _ ≤ _
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ √2 by positivity)]

#print axioms cot_left

theorem unit_left {a : ℝ} (ha : 30 ≤ a) (hu : a ≤ 45) :
    0.6 ≤ gap 2.4 a (chord 60) 60 := by
  have hb := b_bounds.1
  have hd : 0 ≤ 45-a := by linarith
  have hl : 0.01745 * (45-a) ≤ rad (45-a) := by unfold rad; nlinarith [pi_gt_d4]
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  have h := mul_le_mul_of_nonneg_left (cot_left ha hu) (show 0 ≤ 50*bConst by linarith)
  have hq : 0.035 * (45-a)^2 ≤ 100*bConst * rad (45-a)^2 := by
    linarith [sq_nonneg (45-a), mul_le_mul_of_nonneg_left hb (sq_nonneg (rad (45-a)))]
  have ht := mul_le_mul_of_nonneg_right b_pi_bounds.1 hd
  unfold rad at h hq
  unfold gap
  rw [chord_sixty, earPenalty_sixty]
  unfold rad
  linarith [sq_nonneg (45-a-5.5)]

#print axioms unit_left

theorem cot_right {a : ℝ} (ha : 45 ≤ a) (hu : a ≤ 120) :
    1 - 2 * rad (a-45) ≤ cos (rad a) / sin (rad a) := by
  have hp := pi_pos
  have hl : π / 4 ≤ rad a := by unfold rad; nlinarith
  have hh : rad a ≤ 3 * π / 4 := by unfold rad; nlinarith
  have hs : sin (π / 4) ≤ sin (rad a) := by
    rcases le_total (rad a) (π / 2) with ht | ht
    · exact strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, ht⟩ hl
    · rw [← sin_pi_sub (rad a)]
      exact strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  have ht : 0 ≤ rad (a-45) := by unfold rad; nlinarith
  have he := sin_le ht
  rw [show rad (a-45) = rad a - π/4 by unfold rad; ring, sin_sub, cos_pi_div_four,
    ← sin_pi_div_four] at he
  have hsq : sin (π/4)^2 = 1/2 := by
    rw [sin_pi_div_four]; nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [le_div_iff₀ (sin_pos (by linarith) hu)]
  have hm := mul_le_mul_of_nonneg_right hs ht
  have hx := mul_le_mul_of_nonneg_right he
    (show 0 ≤ sin (π/4) by rw [sin_pi_div_four]; positivity)
  rw [show rad a - π/4 = rad (a-45) by unfold rad; ring] at hx
  linarith [congrArg (fun x : ℝ => x * sin (rad a)) hsq,
    congrArg (fun x : ℝ => x * cos (rad a)) hsq]

#print axioms cot_right

theorem unit_right (k : ℝ) {a : ℝ} (ha : 45 ≤ a) (hu : a ≤ 120) :
    37.735 - 2.016 * (a-45) + k * (a-60) ≤ gap k a (chord 60) 60 := by
  have hb := b_bounds.1
  have ht := mul_le_mul_of_nonneg_right b_pi_bounds.2 (sub_nonneg.mpr ha)
  have h := mul_le_mul_of_nonneg_left (cot_right ha hu) (show 0 ≤ 50*bConst by linarith)
  unfold gap
  rw [chord_sixty, earPenalty_sixty]
  unfold rad at h ⊢
  linarith

#print axioms unit_right

theorem acute_endpoint (k : ℝ) {a : ℝ} (ha : 30 ≤ a) (hu : a ≤ 60) :
    gap k a (chord (2*a)) (2*a) =
    200 * bConst * sin (rad (2*a)) - 40 + k * (a-60) - 8*a/3 := by
  have hs := (sin_pos ha (by linarith)).ne'
  unfold gap chord earPenalty
  rw [show rad (2*a) = 2 * rad a by unfold rad; ring, sin_two_mul, cos_two_mul']
  have he := sin_sq_add_cos_sq (rad a)
  field_simp
  linear_combination -300 * bConst * cos (rad a) * he

#print axioms acute_endpoint

theorem acute_concave (k : ℝ) :
    ConcaveOn ℝ (Icc 30 60) (fun a => gap k a (chord (2*a)) (2*a)) := by
  have hm : ∀ a ∈ Icc (30:ℝ) 60, rad (2*a) ∈ Icc 0 π := by
    intro a ha
    unfold rad
    constructor <;> nlinarith [ha.1, ha.2, pi_pos]
  refine ⟨convex_Icc _ _, ?_⟩
  intro a ha b hb u v hu hv huv
  have hab := convex_Icc (30:ℝ) 60 ha hb hu hv huv
  simp only [smul_eq_mul] at hab ⊢
  rw [acute_endpoint k ha.1 ha.2, acute_endpoint k hb.1 hb.2,
    acute_endpoint k hab.1 hab.2]
  have hsin := strictConcaveOn_sin_Icc.concaveOn.2 (hm a ha) (hm b hb) hu hv huv
  simp only [smul_eq_mul] at hsin
  rw [show u * rad (2*a) + v * rad (2*b) = rad (2*(u*a+v*b)) by unfold rad; ring] at hsin
  have hn : 0 ≤ bConst := by unfold bConst; positivity
  linear_combination (200 * bConst) * hsin + (-40 - 60*k) * huv

#print axioms acute_concave

theorem acute_edges (k : ℝ) :
    gap k 30 (chord (2*30)) (2*30) = 80 - 30*k ∧
    gap k 60 (chord (2*60)) (2*60) = 0 := by
  rw [acute_endpoint k (by norm_num : (30:ℝ) ≤ 30) (by norm_num),
    acute_endpoint k (by norm_num) (by norm_num : (60:ℝ) ≤ 60)]
  have h₁ : rad (2*30) = π/3 := by unfold rad; ring
  have h₂ : rad (2*60) = π-π/3 := by unfold rad; ring
  rw [h₁, h₂, sin_pi_sub, sin_pi_div_three]
  unfold bConst
  have h : 0 < √3 := by positivity
  constructor <;> field_simp <;> ring

#print axioms acute_edges

theorem acute_fifty (k : ℝ) (hk : k ≤ 2.7) :
    8 ≤ gap k 50 (chord (2*50)) (2*50) := by
  rw [acute_endpoint k (by norm_num : (30:ℝ) ≤ 50) (by norm_num)]
  have he : rad (2*50) = π/2 + 2*(π/36) := by unfold rad; ring
  rw [he, sin_add, sin_pi_div_two, cos_pi_div_two, cos_two_mul']
  have hn := sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π/36)
    (by linarith [pi_pos])
  have hu : sin (π/36) ≤ 0.09 := (sin_le (by linarith [pi_pos])).trans (by linarith [pi_lt_d4])
  have hl : 0.98 ≤ cos (π/36)^2 - sin (π/36)^2 := by
    nlinarith [sin_sq_add_cos_sq (π/36)]
  nlinarith [b_bounds.1]

#print axioms acute_fifty

theorem half_sine_lower {a : ℝ} (ha : 60 ≤ a) (hu : a ≤ 120) :
    1 / 2 + 0.006 * (a-60) ≤ sin (rad a / 2) := by
  have hp := pi_pos
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show π/6 ∈ Icc (0:ℝ) π from ⟨by linarith, by linarith⟩)
    (show π/3 ∈ Icc (0:ℝ) π from ⟨by linarith, by linarith⟩)
    (show 0 ≤ (120-a)/60 by linarith) (show 0 ≤ (a-60)/60 by linarith) (by ring)
  simp only [smul_eq_mul, sin_pi_div_six, sin_pi_div_three] at h
  rw [show (120-a)/60 * (π/6) + (a-60)/60 * (π/3) = rad a / 2 by unfold rad; ring] at h
  have hl : 1.72 ≤ √3 := by
    nlinarith [sqrt_nonneg 3, sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr ha)]

#print axioms half_sine_lower

theorem breakpoint_eq (k : ℝ) {a : ℝ} (ha : 60 ≤ a) (hu : a ≤ 120) :
    gap k a (chord (180-a)) (180-a) =
      (k + 4/3) * (a-60) - 200*bConst * sin (rad a / 2 - π/6) / sin (rad a / 2) := by
  have he : rad a + rad (180-a) = π := by unfold rad; ring
  rw [chord_gap k _ (by linarith) hu, he, show π - π/2 = π/2 by ring, sin_pi_div_two]
  let t := rad a / 2
  have ht : 0 < sin t := by unfold t; linarith [half_sine_lower ha hu]
  have hc : 0 < cos t := by
    apply cos_pos_of_mem_Ioo
    unfold t rad
    constructor <;> nlinarith [pi_pos]
  have h₁ : sin (rad a) = 2*sin t*cos t := by
    rw [show rad a = 2*t by unfold t; ring, sin_two_mul]
  have h₂ : cos (rad a) + 1 = 2*cos t^2 := by
    rw [show rad a = 2*t by unfold t; ring, cos_two_mul]
    ring
  change 100*bConst / sin (rad a) * (cos (rad a) + 1) + _ - _ - _ =
    _ - 200*bConst * sin (t - π/6) / sin t
  rw [h₁, h₂, sin_sub, cos_pi_div_six, sin_pi_div_six]
  unfold bConst
  have h : 0 < √3 := by positivity
  field_simp
  ring

#print axioms breakpoint_eq

theorem breakpoint_lower (k : ℝ) {a : ℝ} (ha : 60 ≤ a) (hu : a ≤ 120) :
    (k + 4/3) * (a-60) - 4.032 * (a-60) / (1 + 0.012 * (a-60)) ≤
      gap k a (chord (180-a)) (180-a) := by
  rw [breakpoint_eq k ha hu]
  apply sub_le_sub_left
  have h := half_sine_lower ha hu
  have hd : 0 ≤ a-60 := by linarith
  have hb : 0 ≤ 200 * bConst := by unfold bConst; positivity
  have ht : 0 ≤ rad a / 2 - π/6 := by unfold rad; nlinarith [pi_pos]
  have hm := mul_le_mul_of_nonneg_left (sin_le ht) hb
  have hc : 200 * bConst * sin (rad a / 2 - π/6) ≤ 2.016 * (a-60) := by
    unfold rad at hm ⊢
    linarith [mul_le_mul_of_nonneg_right b_pi_bounds.2 hd]
  rw [div_le_div_iff₀ (by linarith : 0 < sin (rad a / 2)) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 1 + 0.012 * (a-60) by positivity),
    mul_le_mul_of_nonneg_left h hd]

#print axioms breakpoint_lower

theorem breakpoint_low {a : ℝ} (ha : 60 ≤ a) (hu : a ≤ 120) :
    -0.55 ≤ gap 2.4 a (chord (180-a)) (180-a) := by
  refine le_trans ?_ (breakpoint_lower 2.4 ha hu)
  have hd : 0 ≤ a-60 := by linarith
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith [sq_nonneg (a-60-10/3)]

#print axioms breakpoint_low

theorem breakpoint_pos {a : ℝ} (ha : 67.5 ≤ a) (hu : a ≤ 120) :
    0 ≤ gap 2.4 a (chord (180-a)) (180-a) := by
  refine le_trans ?_ (breakpoint_lower 2.4 (by linarith) hu)
  have hd : 0 ≤ a-60 := by linarith
  rw [sub_nonneg, div_le_iff₀ (by positivity)]
  linarith [mul_nonneg hd (sub_nonneg.mpr ha)]

#print axioms breakpoint_pos

theorem breakpoint_high {a : ℝ} (ha : 60 ≤ a) (hu : a ≤ 120) :
    0 ≤ gap 2.7 a (chord (180-a)) (180-a) := by
  refine le_trans ?_ (breakpoint_lower 2.7 ha hu)
  have hd : 0 ≤ a-60 := by linarith
  rw [sub_nonneg, div_le_iff₀ (by positivity)]
  linarith [sq_nonneg (a-60)]

#print axioms breakpoint_high

theorem obtuse_endpoint {a k : ℝ} (ha : 90 ≤ a) (hu : a ≤ 120) (hk : 2.4 ≤ k) :
    0 ≤ gap k a (4 * sin (rad a)^2) (180-a) := by
  have hp := pi_pos
  have hl : π/2 ≤ rad a := by unfold rad; nlinarith
  have hh : rad a ≤ π-π/3 := by unfold rad; nlinarith
  have hc : 0 ≤ 1 + 2 * cos (rad a) := by
    have h := strictAntiOn_cos.antitoneOn (show rad a ∈ Icc 0 π from ⟨by linarith, by linarith⟩)
      (show π-π/3 ∈ Icc (0:ℝ) π from ⟨by linarith, by linarith⟩) hh
    rw [cos_pi_sub, cos_pi_div_three] at h
    linarith
  have hb := sine_normalized (show a ∈ Icc 60 120 from ⟨by linarith, hu⟩)
  have hcos : -(a-90)*3.15/180 ≤ cos (rad a) := by
    have h := sin_le (sub_nonneg.mpr hl)
    rw [sin_sub_pi_div_two] at h
    unfold rad at h ⊢
    nlinarith [pi_lt_d2]
  have hs := (sin_pos (by linarith) hu).ne'
  have he : 50*bConst*(4*sin (rad a)^2)*(cos (rad a)/sin (rad a)) =
      200*bConst*sin (rad a)*cos (rad a) := by field_simp; ring
  unfold gap earPenalty
  rw [he, show rad (180-a) = π-rad a by unfold rad; ring, sin_pi_sub]
  linarith [mul_le_mul_of_nonneg_right hb hc, mul_le_mul_of_nonneg_right hk
    (show 0 ≤ a-60 by linarith)]

#print axioms obtuse_endpoint

theorem obtuse_gap {a x k : ℝ} (ha : 90 ≤ a) (hu : a ≤ 120)
    (hx : 1 ≤ x) (hx' : x ≤ 4 * sin (rad a)^2) (hk : 2.4 ≤ k) :
    0 ≤ gap k a x (cap a x) := by
  have hp := pi_pos
  have hc : cos (rad a) ≤ 0 := by
    apply cos_nonpos_of_pi_div_two_le_of_le <;> unfold rad <;> nlinarith
  have hs := sin_pos (by linarith) hu
  have hb : 0 ≤ 50 * bConst := by unfold bConst; positivity
  have hmul := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hx' hb)
    (div_nonpos_of_nonpos_of_nonneg hc hs.le)
  have hm := earPenalty_strictMono.monotoneOn (cap_mem hu hx)
    (show 180-a ∈ Icc (60:ℝ) 120 from ⟨by linarith, by linarith⟩)
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have he := obtuse_endpoint ha hu hk
  unfold gap at *
  linarith

#print axioms obtuse_gap

/-- One central angle and its squared opposite side, with the packing constraints. -/
structure Side where
  a : ℝ
  x : ℝ
  lo : 30 ≤ a
  hi : a ≤ 120
  unit : 1 ≤ x
  radius : x ≤ 4 * sin (rad a)^2

def Side.G (s : Side) (k : ℝ) := gap k s.a s.x (cap s.a s.x)

theorem Side.reduce (s : Side) {k d m : ℝ} (ha : s.a ≤ 90)
    (hd : d ≤ 180-s.a) (hc : cap s.a s.x ≤ d)
    (hl : m ≤ gap k s.a (chord 60) 60) (hr : m ≤ gap k s.a (chord d) d) :
    m ≤ s.G k := by
  have hp := pi_pos
  have hlo := s.lo
  have hc' := (cap_mem s.hi s.unit).1
  have he := (chord_gap_concave k s.lo s.hi).min_le_of_mem_Icc
    (show (60:ℝ) ∈ Icc 60 (180-s.a) from ⟨le_rfl, by linarith⟩)
    (show d ∈ Icc 60 (180-s.a) from ⟨by linarith, hd⟩)
    (show cap s.a s.x ∈ Icc 60 d from ⟨hc', hc⟩)
  refine le_trans ((le_min hl hr).trans he) ?_
  have hb : 0 ≤ 50*bConst := by unfold bConst; positivity
  have ht : 0 ≤ cos (rad s.a) := by
    apply cos_nonneg_of_mem_Icc
    unfold rad
    constructor <;> nlinarith
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (chord_le s.hi s.unit) hb)
    (div_nonneg ht (sin_pos s.lo s.hi).le)
  unfold Side.G gap
  linarith

#print axioms Side.reduce

theorem Side.acute (s : Side) {k m : ℝ} (ha : s.a ≤ 60)
    (hl : m ≤ gap k s.a (chord 60) 60) (hr : m ≤ gap k s.a (chord (2*s.a)) (2*s.a)) :
    m ≤ s.G k :=
  s.reduce (by linarith) (by linarith) (cap_le_twice s.lo (by linarith) s.radius) hl hr

#print axioms Side.acute

theorem Side.middle (s : Side) {k m : ℝ} (ha : s.a ≤ 90)
    (hl : m ≤ gap k s.a (chord 60) 60) (hr : m ≤ gap k s.a (chord (180-s.a)) (180-s.a)) :
    m ≤ s.G k :=
  s.reduce ha le_rfl (le_trans (min_le_right _ _) (min_le_left _ _)) hl hr

#print axioms Side.middle

theorem acute_first {a : ℝ} (ha : 30 ≤ a) (hu : a ≤ 50) :
    8 ≤ gap 2.4 a (chord (2*a)) (2*a) := by
  refine le_trans (le_min ?_ (acute_fifty 2.4 (by norm_num)))
    ((acute_concave 2.4).min_le_of_mem_Icc
      (show (30:ℝ) ∈ Icc 30 60 from ⟨le_rfl, by norm_num⟩)
      ⟨by norm_num, by norm_num⟩ ⟨ha, hu⟩)
  rw [(acute_edges 2.4).1]
  norm_num

#print axioms acute_first

theorem acute_second {a k : ℝ} (ha : 50 ≤ a) (hu : a ≤ 60) (hk : k ≤ 2.7) :
    0 ≤ gap k a (chord (2*a)) (2*a) := by
  refine le_trans (le_min (le_trans (by norm_num : (0:ℝ) ≤ 8) (acute_fifty k hk))
    (acute_edges k).2.ge) ((acute_concave k).min_le_of_mem_Icc
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ ⟨ha, hu⟩)

#print axioms acute_second

theorem Side.small (s : Side) (ha : s.a ≤ 45) : 0.6 ≤ s.G 2.4 :=
  s.acute (by linarith) (unit_left s.lo ha)
    (le_trans (by norm_num) (acute_first s.lo (by linarith)))

#print axioms Side.small

theorem Side.medium (s : Side) (ha : 45 ≤ s.a) (hu : s.a ≤ 50) : 1.7 ≤ s.G 2.4 :=
  s.acute (by linarith) (by linarith [unit_right 2.4 ha s.hi])
    (le_trans (by norm_num) (acute_first s.lo hu))

#print axioms Side.medium

theorem Side.large (s : Side) (ha : 67.5 ≤ s.a) : 0 ≤ s.G 2.4 := by
  rcases le_total s.a 90 with h | h
  · exact s.middle h (by linarith [unit_right 2.4 (by linarith : 45 ≤ s.a) s.hi])
      (breakpoint_pos ha s.hi)
  · exact obtuse_gap h s.hi s.unit s.radius le_rfl

#print axioms Side.large

theorem Side.low (s : Side) : -0.55 ≤ s.G 2.4 := by
  rcases le_total s.a 45 with h | h
  · linarith [s.small h]
  rcases le_total s.a 50 with ht | ht
  · linarith [s.medium h ht]
  have hl := unit_right 2.4 h s.hi
  rcases le_total s.a 60 with hu | hu
  · exact s.acute hu (by linarith) (le_trans (by norm_num)
      (acute_second ht hu (by norm_num)))
  rcases le_total s.a 90 with hv | hv
  · exact s.middle hv (by linarith) (breakpoint_low hu s.hi)
  · linarith [s.large (by linarith)]

#print axioms Side.low

theorem Side.high (s : Side) (ha : 50 ≤ s.a) : 0 ≤ s.G 2.7 := by
  have hl := unit_right 2.7 (by linarith : 45 ≤ s.a) s.hi
  rcases le_total s.a 60 with hu | hu
  · exact s.acute hu (by linarith) (acute_second ha hu le_rfl)
  rcases le_total s.a 90 with hv | hv
  · exact s.middle hv (by linarith) (breakpoint_high hu s.hi)
  · exact obtuse_gap hv s.hi s.unit s.radius (by norm_num)

#print axioms Side.high

/-- A single short angle covers any loss on the remaining two sides. -/
theorem gap_sum_short (u v w : Side) (hs : u.a + v.a + w.a = 180) (hu : u.a ≤ 50) :
    0 ≤ u.G 2.4 + v.G 2.4 + w.G 2.4 := by
  rcases le_total u.a 45 with h | h
  · rcases le_total 67.5 v.a with hv | hv
    · linarith [u.small h, v.large hv, w.low]
    · linarith [u.small h, v.low, w.large (by linarith)]
  · linarith [u.medium h hu, v.low, w.low]

#print axioms gap_sum_short

theorem gap_sum (u v w : Side) (hs : u.a + v.a + w.a = 180) :
    ∃ k, 0 ≤ u.G k + v.G k + w.G k := by
  rcases le_total u.a 50 with hu | hu
  · exact ⟨2.4, gap_sum_short u v w hs hu⟩
  rcases le_total v.a 50 with hv | hv
  · exact ⟨2.4, by linarith [gap_sum_short v w u (by linarith) hv]⟩
  rcases le_total w.a 50 with hw | hw
  · exact ⟨2.4, by linarith [gap_sum_short w u v (by linarith) hw]⟩
  exact ⟨2.7, by linarith [u.high hu, v.high hv, w.high hw]⟩

#print axioms gap_sum

def Side.term (s : Side) := s.x * (cos (rad s.a) / sin (rad s.a))

/-- Lemma 9.4 in the paper's cotangent coordinates. -/
theorem lemma_9_4_cot (u v w : Side) (hs : u.a + v.a + w.a = 180) :
    earPenalty (cap u.a u.x) + earPenalty (cap v.a v.x) + earPenalty (cap w.a w.x) ≤
    100 * (bConst / 2 * (u.term + v.term + w.term) - 1) + 40 := by
  obtain ⟨k, h⟩ := gap_sum u v w hs
  unfold Side.G gap at h
  unfold Side.term
  linarith [congrArg (fun x => k*x) hs]

#print axioms lemma_9_4_cot

/-- Sine rule parametrization of the squared opposite side by circumradius. -/
def sqSide (R a : ℝ) := (2 * R * sin (rad a))^2

theorem radius_bound {R : ℝ} (hR : R ∈ Icc 0 1) (a : ℝ) :
    sqSide R a ≤ 4 * sin (rad a)^2 := by
  have h : R^2 ≤ 1 := by nlinarith [hR.1, hR.2]
  unfold sqSide
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (sin (rad a)))]

#print axioms radius_bound

theorem angle_lower {R a : ℝ} (hR : R ∈ Icc 0 1) (ha : 0 ≤ a) (hx : 1 ≤ sqSide R a) :
    30 ≤ a := by
  by_contra! h
  have hp := pi_pos
  have hl : 0 ≤ rad a := by unfold rad; positivity
  have hu : rad a < π / 6 := by unfold rad; nlinarith
  have hs := strictMonoOn_sin ⟨by linarith, by linarith⟩
    (show π/6 ∈ Icc (-(π/2)) (π/2) from ⟨by linarith, by linarith⟩) hu
  rw [sin_pi_div_six] at hs
  nlinarith [sin_nonneg_of_nonneg_of_le_pi hl (by linarith), radius_bound hR a]

#print axioms angle_lower

theorem sin_cos_sum {a b c : ℝ} (hs : a+b+c = π) :
    sin a * cos a + sin b * cos b + sin c * cos c = 2 * sin a * sin b * sin c := by
  have he : sin a * cos a + sin b * cos b = sin (a+b) * cos (a-b) := by
    rw [sin_add, cos_sub]
    linear_combination -(sin a * cos a) * sin_sq_add_cos_sq b -
      (sin b * cos b) * sin_sq_add_cos_sq a
  rw [he, show c = π-(a+b) by linarith, sin_pi_sub, cos_pi_sub, cos_sub, cos_add]
  ring

#print axioms sin_cos_sum

theorem Side.term_eq (s : Side) (R : ℝ) (h : s.x = sqSide R s.a) :
    s.term = 4 * R^2 * (sin (rad s.a) * cos (rad s.a)) := by
  have hn := (sin_pos s.lo s.hi).ne'
  unfold Side.term
  rw [h]
  unfold sqSide
  field_simp
  ring

#print axioms Side.term_eq

/-- The area is normalized by the area √3/4 of the unit equilateral triangle. -/
def normalizedArea (R a b c : ℝ) :=
  bConst * (2 * R * sin (rad a)) * (2 * R * sin (rad b)) * sin (rad c)

/-- Lemma 9.4, equation (9.10). No ordering of the three angles is required. -/
theorem lemma_9_4 {R a b c : ℝ} (hR : R ∈ Icc 0 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c = 180)
    (hx : 1 ≤ sqSide R a) (hy : 1 ≤ sqSide R b) (hz : 1 ≤ sqSide R c) :
    earPenalty (cap a (sqSide R a)) + earPenalty (cap b (sqSide R b)) +
      earPenalty (cap c (sqSide R c)) ≤ 100 * (normalizedArea R a b c - 1) + 40 := by
  have h₁ := angle_lower hR ha hx
  have h₂ := angle_lower hR hb hy
  have h₃ := angle_lower hR hc hz
  let u : Side := ⟨a, _, h₁, by linarith, hx, radius_bound hR a⟩
  let v : Side := ⟨b, _, h₂, by linarith, hy, radius_bound hR b⟩
  let w : Side := ⟨c, _, h₃, by linarith, hz, radius_bound hR c⟩
  refine le_trans (lemma_9_4_cot u v w hs) (le_of_eq ?_)
  rw [u.term_eq R rfl, v.term_eq R rfl, w.term_eq R rfl]
  have he := sin_cos_sum (show rad a + rad b + rad c = π by
    unfold rad
    linear_combination (π/180) * hs)
  unfold normalizedArea
  dsimp only [u, v, w]
  linear_combination 200 * bConst * R^2 * he

#print axioms lemma_9_4

end
end ErdosOlerCore.Central
