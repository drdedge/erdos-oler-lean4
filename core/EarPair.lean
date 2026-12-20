import DiskEdges
import TriangleWeights

/-! Wang–Yue–Zeng, Lemma 9.1. The side variables are lengths, angles in degrees. -/
namespace ErdosOlerCore

noncomputable section

def earSin (a : ℝ) : ℝ := Real.sin (a * Real.pi / 180)

def earExcess (a r s : ℝ) : ℝ := bConst * earSin a * (r*s) - 1

def earSlope (a c : ℝ) : ℝ := if 60 < min a c then 2/3 else 0

variable {a c β γ φ ψ u v r s t : ℝ}

/-- Only a one-sided deviation is needed in (9.4). -/
theorem ear_deviation (hc : 60 ≤ c) (hb : 30 ≤ β) (hg : 30 ≤ γ)
    (hsum : β + γ + c = 180) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hsin : s * earSin β = r * earSin γ) (ht : 0 ≤ t) (ht' : t ≤ 2/3) :
    t * (β - (180-c)/2) ≤ 35 * (r*s-1) := by
  have hp := Real.pi_gt_three
  have hrs : 0 ≤ r*s-1 := by nlinarith
  rcases le_total β γ with h|h
  · linarith [mul_nonpos_of_nonneg_of_nonpos ht
      (show β - (180-c)/2 ≤ 0 by linarith)]
  let d := (β*Real.pi/180-γ*Real.pi/180)/2
  let m := (β*Real.pi/180+γ*Real.pi/180)/2
  have hd : 0 ≤ d := by unfold d; nlinarith
  have hd' : d < Real.pi/2 := by unfold d; nlinarith
  have hm : 0 ≤ m := by unfold m; nlinarith
  have hm' : m ≤ Real.pi/3 := by unfold m; nlinarith
  have hcd : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith,hd'⟩
  have hcm : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hsm := Real.sin_nonneg_of_nonneg_of_le_pi hm (by linarith)
  have htm := Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith, by linarith⟩ ⟨by linarith,by linarith⟩ hm'
  rw [Real.tan_pi_div_three, Real.tan_eq_sin_div_cos,div_le_iff₀ hcm] at htm
  have hsqrt : Real.sqrt 3 ≤ 7/4 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have htm' := htm.trans (mul_le_mul_of_nonneg_right hsqrt hcm.le)
  unfold earSin at hsin
  have he : (r+s) * (Real.sin (β*Real.pi/180) - Real.sin (γ*Real.pi/180)) =
      (r-s) * (Real.sin (β*Real.pi/180) + Real.sin (γ*Real.pi/180)) := by linarith
  rw [Real.sin_sub_sin, Real.sin_add_sin] at he
  change (r+s) * (2 * Real.sin d * Real.cos m) =
    (r-s) * (2 * Real.sin m * Real.cos d) at he
  have htan : Real.tan d * (r+s) ≤ 7/4*(r*s-1) := by
    rw [Real.tan_eq_sin_div_cos,div_mul_eq_mul_div,div_le_iff₀ hcd]
    apply le_of_mul_le_mul_right _ hcm
    have h₁ := mul_le_mul_of_nonneg_right (show r-s ≤ r*s-1 by nlinarith)
      (mul_nonneg hsm hcd.le)
    have h₂ := mul_le_mul_of_nonneg_right htm' (mul_nonneg hrs hcd.le)
    linarith only [he,h₁,h₂]
  have hrad : 2*d ≤ 7/4*(r*s-1) := by
    nlinarith only [htan,Real.le_tan hd hd',hd,hr,hs]
  unfold d at hrad
  nlinarith only [hrad,hp,h,mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr h),
    congrArg (fun x : ℝ => t*x) hsum]

#print axioms ear_deviation

theorem ear_sin_chord (hc : 60 ≤ c) (hc' : c ≤ 90) :
    c - 60 ≤ 200 * (bConst * earSin c - 1) := by
  have hp := Real.pi_pos
  have ha : 0 ≤ (90-c)/30 := by linarith
  have hb : 0 ≤ (c-60)/30 := by linarith
  have hab : (90-c)/30 + (c-60)/30 = 1 := by ring
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show Real.pi/3 ∈ Set.Icc 0 Real.pi from ⟨by linarith,by linarith⟩)
    (show Real.pi/2 ∈ Set.Icc 0 Real.pi from ⟨by linarith,by linarith⟩) ha hb hab
  have he : (90-c)/30 * (Real.pi/3) + (c-60)/30 * (Real.pi/2) = c*Real.pi/180 := by ring
  simp only [smul_eq_mul,he,Real.sin_pi_div_three,Real.sin_pi_div_two] at h
  have h0 : 0 ≤ bConst := by linarith [bConst_bounds.1]
  have h1 : bConst * (Real.sqrt 3 / 2) = 1 := by
    unfold bConst
    field_simp
  unfold earSin
  linarith only [hb,mul_le_mul_of_nonneg_left h h0,
    congrArg (fun x : ℝ => (90-c)/30*x) h1,
    mul_le_mul_of_nonneg_right bConst_bounds.1 hb]

#print axioms ear_sin_chord

theorem ear_sin_lower (hc : 60 ≤ c) (hc' : c ≤ 120) :
    1 ≤ bConst * earSin c := by
  rcases le_total c 90 with h|h
  · linarith [ear_sin_chord hc h]
  · have he : earSin (180-c) = earSin c := by
      unfold earSin
      rw [show (180-c)*Real.pi/180 = Real.pi-c*Real.pi/180 by ring, Real.sin_pi_sub]
    have h' := ear_sin_chord (c := 180-c) (by linarith) (by linarith)
    rw [he] at h'
    linarith

#print axioms ear_sin_lower

/-- Equation (9.4), also applicable to the other triangle when a ≥ c. -/
theorem ear_9_4 (hc : 60 ≤ c) (hb : 30 ≤ β) (hg : 30 ≤ γ)
    (hsum : β + γ + c = 180) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hsin : s * earSin β = r * earSin γ) (ht : 0 ≤ t) (ht' : t ≤ 2/3) :
    100 * earExcess c r s - t*(β-60) - pFn (r^2) β - pFn (s^2) γ ≥
      100 * (bConst * earSin c - 1) + t*(c-60)/2 := by
  have hdev := ear_deviation hc hb hg hsum hr hs hsin ht ht'
  have h₁ := (pFn_le (r^2) β).trans (p_abs_le_62 hr)
  have h₂ := (pFn_le (s^2) γ).trans (p_abs_le_62 hs)
  have h₃ := mul_le_mul_of_nonneg_right (ear_sin_lower hc (by linarith))
    (show 0 ≤ r*s-1 by nlinarith)
  unfold earExcess
  nlinarith only [hdev,h₁,h₂,h₃,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs),hr,hs]

#print axioms ear_9_4

/-- The inequality (9.2). Here u = AB, v = AD, r = CD, s = BC. -/
def EarBound (a c φ ψ β γ u v r s : ℝ) : Prop :=
    100 * (earExcess a u v + earExcess c r s) ≥
      5/3 * (c-60) + earSlope a c * (φ+β-120) + pFn (u^2) ψ -
        Hsq (u^2) + pFn (r^2) β + pFn (s^2) γ

theorem ear_9_2_large (hc : 60 < c) (hac : c ≤ a) (hd : a+c ≤ 180)
    (hb : 30 ≤ β) (hg : 30 ≤ γ) (hsum : β + γ + c = 180)
    (hf : 30 ≤ φ) (hp : 30 ≤ ψ) (hsum' : φ + ψ + a = 180)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hsin : s * earSin β = r * earSin γ) (hsin' : u * earSin φ = v * earSin ψ) :
    EarBound a c φ ψ β γ u v r s := by
  have h₁ := ear_9_4 hc.le hb hg hsum hr hs hsin (t := 2/3) (by norm_num) le_rfl
  have h₂ := ear_9_4 (by linarith : 60 ≤ a) hf hp hsum' hv hu hsin'
    (t := 2/3) (by norm_num) le_rfl
  have h₃ := ear_sin_chord hc.le (by linarith)
  have h₄ : c - 60 ≤ 200 * (bConst * earSin a - 1) := by
    rcases le_total a 90 with h|h
    · linarith [ear_sin_chord (hc.le.trans hac) h]
    · have he : earSin (180-a) = earSin a := by
        unfold earSin
        rw [show (180-a)*Real.pi/180 = Real.pi-a*Real.pi/180 by ring, Real.sin_pi_sub]
      have h' := ear_sin_chord (c := 180-a) (by linarith) (by linarith)
      rw [he] at h'
      linarith
  have h₅ : 0 ≤ pFn (v^2) φ := by
    unfold pFn
    rw [ite_eq_right (by linarith : ¬ φ > 90)]
    exact gPlus_nonneg _
  have h₆ : 0 ≤ Hsq (u^2) := mul_nonneg (by norm_num) (le_min (by nlinarith) (by norm_num))
  unfold EarBound earSlope
  rw [ite_eq_left (lt_min (hc.trans_le hac) hc)]
  unfold earExcess at *
  linarith

#print axioms ear_9_2_large

/-- Metric data used for the small-c case. B denotes the area normalized
by the area of the unit equilateral triangle. -/
structure EarTriangle (x y z α β γ B : ℝ) : Prop where
  hx : 1 ≤ x
  hy : 1 ≤ y
  hz : 1 ≤ z
  ha : 30 ≤ α
  hb : 30 ≤ β
  hg : 30 ≤ γ
  sum : α+β+γ = 180
  areaA : B = bConst * earSin α * (y*z)
  areaB : B = bConst * earSin β * (x*z)
  areaC : B = bConst * earSin γ * (x*y)
  lawA : α ≤ 90 → x^2 ≤ y^2+z^2
  lawB : β ≤ 90 → y^2 ≤ x^2+z^2
  lawC : γ ≤ 90 → z^2 ≤ x^2+y^2
  heron : 3 * B^2 = heron3 (x^2) (y^2) (z^2)

variable {x y z α B : ℝ}

theorem EarTriangle.swap (h : EarTriangle x y z α β γ B) : EarTriangle y x z β α γ B :=
  ⟨h.hy,h.hx,h.hz,h.hb,h.ha,h.hg,by linarith [h.sum],h.areaB,h.areaA,
    by rw [mul_comm y, h.areaC], h.lawB,h.lawA,by rw [add_comm]; exact h.lawC,
    by rw [h.heron]; unfold heron3; ring⟩

#print axioms EarTriangle.swap

theorem EarTriangle.flip (h : EarTriangle x y z α β γ B) : EarTriangle x z y α γ β B :=
  ⟨h.hx,h.hz,h.hy,h.ha,h.hg,h.hb,by linarith [h.sum],by rw [mul_comm z,h.areaA],
    h.areaC,h.areaB,by rw [add_comm]; exact h.lawA,h.lawC,h.lawB,
    by rw [h.heron]; unfold heron3; ring⟩

#print axioms EarTriangle.flip

theorem EarTriangle.area_lower (h : EarTriangle x y z α β γ B) (ha : 60 ≤ α) :
    y*z ≤ B := by
  have hi := ear_sin_lower ha (by linarith [h.hb,h.hg,h.sum])
  rw [h.areaA]
  exact le_mul_of_one_le_left (by nlinarith [h.hy,h.hz]) hi

#print axioms EarTriangle.area_lower

theorem EarTriangle.unit (h : EarTriangle x y z α β γ B) : 1 ≤ B := by
  have hs : 60 ≤ α ∨ 60 ≤ β ∨ 60 ≤ γ := by
    by_contra! hn
    linarith [h.sum]
  rcases hs with h'|h'|h'
  · nlinarith [h.area_lower h',h.hy,h.hz]
  · nlinarith [h.swap.area_lower h',h.hx,h.hz]
  · nlinarith [h.flip.swap.area_lower h',h.hx,h.hy]

#print axioms EarTriangle.unit

/-- A nonobtuse triangle with a long side x has normalized area at
least 2 sqrt((x²-1)/3). -/
theorem ear_heron_one (hy : 1 ≤ y) (hz : 1 ≤ z)
    (ha : x ≤ y+z) (hb : y ≤ x+z) (hg : z ≤ x+y) :
    4*(x-1) ≤ heron3 x y z := by
  unfold heron3
  rcases le_total (y+z-x) 2 with hk|hk
  · linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 4-(y+z-x) by linarith),
      mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)]
  · have hm := mul_le_mul (show y+z-x-2 ≤ 2*(y-1) by linarith)
      (show y+z-x-2 ≤ 2*(z-1) by linarith) (by linarith) (by linarith)
    linarith only [hm,hk]

#print axioms ear_heron_one

theorem EarTriangle.single (h : EarTriangle x y z α β γ B) :
    pFn (x^2) α ≤ 100*(B-1) := by
  have h1 := h.unit
  have hx := h.hx
  have hy := h.hy
  have hz := h.hz
  have ht := (pFn_le (x^2) α).trans (p_abs_le_62 hx)
  by_cases ha : 90 ≤ α
  · rw [pFn_obtuse ha]
    linarith [gPlus_nonneg (α-90)]
  by_cases hb : 90 ≤ β
  · nlinarith [h.swap.area_lower (by linarith)]
  by_cases hg : 90 ≤ γ
  · nlinarith [h.flip.swap.area_lower (by linarith)]
  by_cases hxs : x^2 ≤ 2
  · linarith [pFn_le_zero hxs α]
  have harea := ear_heron_one (by nlinarith : 1 ≤ y^2) (by nlinarith : 1 ≤ z^2)
    (h.lawA (by linarith)) (h.lawB (by linarith)) (h.lawC (by linarith))
  rw [← h.heron] at harea
  let X := min (x^2) 3
  have hX : 2 ≤ X := le_min (by linarith) (by norm_num)
  have hX' : X ≤ 3 := min_le_right _ _
  have hX'' : X ≤ x^2 := min_le_left _ _
  have hsq : 3 * (1 + 45/100*(X-2))^2 ≤ 4*(X-1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hX')]
  have hb' : 1 + 45/100*(X-2) ≤ B := by
    nlinarith only [h1,hX'',hsq,harea]
  have hp : pFn (x^2) α ≤ 45*(X-2) := pFn_le_cap (by linarith) α
  linarith

#print axioms EarTriangle.single

theorem ear_heron_two (hx : 2 ≤ x) (hy : 2 ≤ y) (hx' : x ≤ 3) (hy' : y ≤ 3) :
    3 * (1 + 45/100*(x+y-4))^2 ≤ heron3 x y 1 := by
  unfold heron3
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'),
    mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy'),
    mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy'),hx',hy']

#print axioms ear_heron_two

/-- Two edge terms can be paid simultaneously for any two distinct sides. -/
theorem EarTriangle.double (h : EarTriangle x y z α β γ B) :
    pFn (x^2) α + pFn (y^2) β ≤ 100*(B-1) := by
  by_cases ha : 90 ≤ α
  · rw [pFn_obtuse ha]
    linarith [gPlus_nonneg (α-90),h.swap.single]
  by_cases hb : 90 ≤ β
  · rw [pFn_obtuse hb]
    linarith [gPlus_nonneg (β-90),h.single]
  by_cases hg : 90 ≤ γ
  · have hx := h.hx
    have hy := h.hy
    have h₁ := (pFn_le (x^2) α).trans (p_abs_le_62 hx)
    have h₂ := (pFn_le (y^2) β).trans (p_abs_le_62 hy)
    nlinarith [h.flip.swap.area_lower (by linarith)]
  by_cases hxs : x^2 ≤ 2
  · linarith [pFn_le_zero hxs α,h.swap.single]
  by_cases hys : y^2 ≤ 2
  · linarith [pFn_le_zero hys β,h.single]
  let X := min (x^2) 3
  let Y := min (y^2) 3
  have hX : 2 ≤ X := le_min (by linarith) (by norm_num)
  have hX' : X ≤ 3 := min_le_right _ _
  have hX'' : X ≤ x^2 := min_le_left _ _
  have hY : 2 ≤ Y := le_min (by linarith) (by norm_num)
  have hY' : Y ≤ 3 := min_le_right _ _
  have hY'' : Y ≤ y^2 := min_le_left _ _
  have harea := heron3_mono hX'' hY'' (show 1 ≤ z^2 by nlinarith [h.hz])
    (h.lawA (by linarith)) (h.lawB (by linarith)) (h.lawC (by linarith))
    (by linarith) (by linarith) (by linarith)
  rw [← h.heron] at harea
  have hsq := (ear_heron_two hX hY hX' hY').trans harea
  have hb' : 1 + 45/100*(X+Y-4) ≤ B := by nlinarith only [h.unit,hsq]
  have hp : pFn (x^2) α ≤ 45*(X-2) := pFn_le_cap (by linarith) α
  have hq : pFn (y^2) β ≤ 45*(Y-2) := pFn_le_cap (by linarith) β
  linarith

#print axioms EarTriangle.double

theorem ear_9_2_small {d : ℝ} (hc : c ≤ 60)
    (h : EarTriangle u v d ψ φ a (earExcess a u v + 1))
    (k : EarTriangle r s d β γ c (earExcess c r s + 1)) :
    EarBound a c φ ψ β γ u v r s := by
  have hh : 0 ≤ Hsq (u^2) := mul_nonneg (by norm_num)
    (le_min (by nlinarith [h.hx]) (by norm_num))
  unfold EarBound earSlope
  rw [ite_eq_right (not_lt.mpr ((min_le_right a c).trans hc))]
  linarith [h.single,k.double]

#print axioms ear_9_2_small

def earP (u ψ : ℝ) : ℝ := max 0 (pFn (u^2) ψ - Hsq (u^2))

/-- Reduction of (9.2) to the one-triangle estimate (9.5). -/
theorem ear_of_9_5 (hc : 60 ≤ c)
    (hb : 30 ≤ β) (hg : 30 ≤ γ) (hsum : β + γ + c = 180)
    (hsum' : φ + ψ + a = 180) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hsin : s * earSin β = r * earSin γ)
    (h95 : earP u ψ ≤ 100*bConst*(earSin c + u*v*earSin a) - 200 - 5/3*(c-60) +
      earSlope a c*(a+ψ+c/2-150)) :
    EarBound a c φ ψ β γ u v r s := by
  have ht : 0 ≤ earSlope a c ∧ earSlope a c ≤ 2/3 := by
    unfold earSlope
    split <;> norm_num
  have h := ear_9_4 hc hb hg hsum hr hs hsin ht.1 ht.2
  have h' := (le_max_right _ _).trans h95
  unfold EarBound earExcess
  unfold earExcess at h
  linarith only [h,h',congrArg (fun x : ℝ => earSlope a c*x) hsum']

#print axioms ear_of_9_5

/-- The length part of (9.6), with ρ = P/30. -/
theorem ear_9_6_length (hu : 1 ≤ u) (hP : 0 < earP u ψ) :
    earP u ψ ≤ 30 ∧ 7/3 + earP u ψ / 45 ≤ u^2 ∧
      1527/1000 + 204/1000 * (earP u ψ / 30) ≤ u := by
  have hl : 2 < u^2 := by
    by_contra! hn
    have hh : 0 ≤ Hsq (u^2) := mul_nonneg (by norm_num) (le_min (by nlinarith) (by norm_num))
    exact (not_le.mpr hP) (max_le le_rfl (by linarith [pFn_le_zero hn ψ]))
  have hp := pFn_le (u^2) ψ
  rw [max_eq_right (by linarith)] at hp
  have hH : Hsq (u^2) = 15 := by
    unfold Hsq
    rw [min_eq_right (by linarith),mul_one]
  have he : earP u ψ = pFn (u^2) ψ - 15 := by
    unfold earP at *
    rw [hH] at hP ⊢
    exact max_eq_right (by rcases lt_max_iff.mp hP with h|h <;> linarith)
  have hP' : earP u ψ ≤ 30 := by linarith [min_le_left (1 : ℝ) (u^2-2)]
  have hu' : 7/3 + earP u ψ / 45 ≤ u^2 := by linarith [min_le_right (1 : ℝ) (u^2-2)]
  refine ⟨hP',hu',?_⟩
  have hsq : (1527/1000 + 204/1000 * (earP u ψ / 30))^2 ≤ 7/3 + earP u ψ / 45 := by
    nlinarith only [mul_nonneg hP.le (sub_nonneg.mpr hP'),hP,hP']
  nlinarith only [hu,hu',hsq]

#print axioms ear_9_6_length

theorem ear_sin_72 (ha : 72 ≤ a) (ha' : a ≤ 108) :
    1097/10 ≤ 100*bConst*earSin a := by
  have hp := Real.pi_lt_d4
  have hp' := Real.pi_pos
  let z := Real.pi/2-a*Real.pi/180
  have hz : -(3142/10000) ≤ z := by unfold z; nlinarith
  have hz' : z ≤ 3142/10000 := by unfold z; nlinarith
  have he : earSin a = Real.cos z := by unfold z earSin; rw [Real.cos_pi_div_two_sub]
  have hlo : 9506/10000 ≤ Real.cos z := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := z),
      mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hz')]
  have hb : 11547/10000 ≤ bConst := by
    unfold bConst
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [he]
  linarith only [mul_le_mul hb hlo (by norm_num) (by linarith)]

#print axioms ear_sin_72

theorem ear_9_5_high (ha : 72 ≤ a) (hac : a ≤ c) (hd : a+c ≤ 180)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hp : 30 ≤ ψ) (hrad : u ≤ 2 * earSin ψ)
    (hP : 0 < earP u ψ) :
    earP u ψ ≤ 100*bConst*(earSin c + u*v*earSin a) - 200 - 5/3*(c-60) +
      earSlope a c*(a+ψ+c/2-150) := by
  have h₁ := ear_sin_72 ha (by linarith)
  have h₂ := ear_sin_72 (ha.trans hac) (by linarith)
  obtain ⟨h₃,_,h₄⟩ := ear_9_6_length hu hP
  have hψ : 45 ≤ ψ := by
    by_contra! hn
    have hπ := Real.pi_pos
    have hle : ψ*Real.pi/180 ≤ Real.pi/4 := by nlinarith
    have ht := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith : -(Real.pi/2) ≤ ψ*Real.pi/180) (by linarith) hle
    rw [Real.sin_pi_div_four] at ht
    have hsq : Real.sqrt 2 ≤ 3/2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    unfold earSin at hrad
    linarith
  have h₅ := mul_le_mul_of_nonneg_right h₁ (by nlinarith : 0 ≤ u*v)
  have huv : u ≤ u*v := by nlinarith
  unfold earSlope
  rw [ite_eq_left (lt_min (by linarith) (by linarith))]
  linarith only [h₂,h₃,h₄,h₅,huv,hψ,ha,hd]

#print axioms ear_9_5_high

theorem ear_g_chord (ht : 12 ≤ t) (ht' : t ≤ 30) :
    gPlus t ≤ 15 + 5/3*(t-12) := by
  have hp := Real.pi_pos
  have hpi := Real.pi_lt_d2
  have ha : 0 ≤ (30-t)/18 := by linarith
  have hb : 0 ≤ (t-12)/18 := by linarith
  have hab : (30-t)/18 + (t-12)/18 = 1 := by ring
  have h := strictConcaveOn_cos_Icc.concaveOn.2
    (show Real.pi/15 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith,by linarith⟩)
    (show Real.pi/6 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith,by linarith⟩) ha hb hab
  have he : (30-t)/18 * (Real.pi/15) + (t-12)/18 * (Real.pi/6) = t*Real.pi/180 := by ring
  simp only [smul_eq_mul,he,Real.cos_pi_div_six] at h
  have h0 : 0 ≤ bConst := by linarith [bConst_bounds.1]
  have h1 : bConst * (Real.sqrt 3 / 2) = 1 := by unfold bConst; field_simp
  have h2 : 977/1000 ≤ Real.cos (Real.pi/15) := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi/15)]
  have h3 : 112 ≤ 100*bConst*Real.cos (Real.pi/15) := by
    linarith only [mul_le_mul bConst_bounds.1 h2 (by norm_num) h0]
  unfold gPlus gFn
  apply max_le
  · linarith
  · linarith only [mul_le_mul_of_nonneg_left h h0,
      congrArg (fun x : ℝ => (t-12)/18*x) h1,
      mul_le_mul_of_nonneg_right h3 ha]

#print axioms ear_g_chord

theorem ear_9_6_angle (hu : 1 ≤ u) (hP : 0 < earP u ψ) :
    ψ ≤ 78 - 18*(earP u ψ / 30) := by
  obtain ⟨h₁,h₂,_⟩ := ear_9_6_length hu hP
  have hH : Hsq (u^2) = 15 := by
    unfold Hsq
    rw [min_eq_right (by linarith),mul_one]
  have he : earP u ψ = pFn (u^2) ψ - 15 := by
    unfold earP at *
    rw [hH] at hP ⊢
    exact max_eq_right (by rcases lt_max_iff.mp hP with h|h <;> linarith)
  by_cases h : ψ ≤ 60
  · linarith
  have hψ : ψ ≤ 90 := by
    by_contra! hn
    rw [pFn_obtuse hn.le] at he
    linarith [gPlus_nonneg (ψ-90)]
  have hp : pFn (u^2) ψ ≤ gPlus (90-ψ) := by
    unfold pFn
    rw [ite_eq_right (not_lt.mpr hψ)]
    apply gPlus_mono_on _ (min_le_left _ _) (by linarith)
    have hmin : 0 ≤ min 1 (max 0 (u^2-2)) := le_min (by norm_num) (le_max_left _ _)
    have hsin := Real.arcsin_nonneg.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) hmin)
    exact le_min (by linarith) (by positivity)
  have h' : 12 ≤ 90-ψ := by
    by_contra! hn
    have hh := gPlus_mono_on (by linarith : 0 ≤ 90-ψ) hn.le (by norm_num)
    linarith [ear_g_chord (t := 12) le_rfl (by norm_num)]
  linarith [ear_g_chord h' (by linarith)]

#print axioms ear_9_6_angle

def earCos (a : ℝ) : ℝ := Real.cos (a*Real.pi/180)

def earM (d a : ℝ) : ℝ := earCos a + Real.sqrt (d^2 - earSin a ^ 2)

variable {d : ℝ}

/-- The completed square behind (9.3), with the product lower bound. -/
theorem ear_9_3 (hu : 1 ≤ u) (hv : 1 ≤ v) (hd : 1 ≤ d)
    (hlaw : d^2 = u^2 + v^2 - 2*u*v*earCos a) :
    earM d a ≤ u*v ∧
    (u*v - earM d a) * (u*v + earM d a - 2*earCos a) = (u^2-1)*(v^2-1) := by
  have hsc : earSin a ^ 2 + earCos a ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hrad : 0 ≤ d^2 - earSin a ^ 2 := by nlinarith
  have hsq := Real.sq_sqrt hrad
  have he : (u*v-earCos a)^2 = (Real.sqrt (d^2-earSin a ^ 2))^2 + (u^2-1)*(v^2-1) := by
    linarith only [hlaw,hsc,hsq]
  unfold earM
  constructor
  · have h0 : 0 ≤ u*v-earCos a := by nlinarith [show earCos a ≤ 1 from Real.cos_le_one _]
    have hpos := mul_nonneg (show 0 ≤ u^2-1 by nlinarith) (show 0 ≤ v^2-1 by nlinarith)
    have hi := Real.sqrt_le_iff.mpr ⟨h0,show d^2-earSin a^2 ≤ (u*v-earCos a)^2 by linarith only [he,hpos,hsq]⟩
    linarith only [hi]
  · linarith only [he]

#print axioms ear_9_3

theorem ear_gap (hu : 1 ≤ u) (hv : 1 ≤ v) (hd : 1 ≤ d)
    (ha : 30 ≤ a) (ha' : a ≤ 90)
    (hlaw : d^2 = u^2 + v^2 - 2*u*v*earCos a) :
    (u - 1/u)*(v - 1/v) ≤ 2*(u*v - earM d a) := by
  have hπ := Real.pi_pos
  have hc : 0 ≤ earCos a := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by nlinarith) (by nlinarith)
  obtain ⟨hm,he⟩ := ear_9_3 hu hv hd hlaw
  have h₁ := mul_le_mul_of_nonneg_left (show u*v + earM d a - 2*earCos a ≤ 2*(u*v)
      by linarith) (sub_nonneg.mpr hm)
  rw [he] at h₁
  apply le_of_mul_le_mul_right _ (show 0 < u*v by nlinarith)
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  rw [show (u - 1/u)*(v - 1/v)*(u*v) = (u^2-1)*(v^2-1) by field_simp]
  linarith only [h₁]

#print axioms ear_gap

/-- Interpolation for the side ratio with a fixed lower bound for cot ψ. -/
theorem ear_interpolate {l h k L : ℝ} (hl : 0 ≤ l) (ha : l ≤ a) (ha' : a ≤ h)
    (hh : h ≤ 90) (hk : 0 ≤ k) (h₁ : L ≤ earCos l + k*earSin l)
    (h₂ : L ≤ earCos h + k*earSin h) :
    L ≤ earCos a + k*earSin a := by
  rcases eq_or_lt_of_le (ha.trans ha') with he|hlt
  · rw [show a = l by linarith]; exact h₁
  have hp := Real.pi_pos
  have hu : 0 ≤ (h-a)/(h-l) := div_nonneg (by linarith) (by linarith)
  have hv : 0 ≤ (a-l)/(h-l) := div_nonneg (by linarith) (by linarith)
  have huv : (h-a)/(h-l) + (a-l)/(h-l) = 1 := by
    rw [← add_div,show h-a+(a-l) = h-l by ring,div_self (by linarith)]
  have hl' : 0 ≤ l*Real.pi/180 := by positivity
  have hh' : h*Real.pi/180 ≤ Real.pi/2 := by nlinarith
  have hlh : l*Real.pi/180 ≤ h*Real.pi/180 := by nlinarith
  have hs := strictConcaveOn_sin_Icc.concaveOn.2
    (show l*Real.pi/180 ∈ Set.Icc 0 Real.pi from ⟨hl',by linarith⟩)
    (show h*Real.pi/180 ∈ Set.Icc 0 Real.pi from ⟨by linarith,by linarith⟩) hu hv huv
  have hc := strictConcaveOn_cos_Icc.concaveOn.2
    (show l*Real.pi/180 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith,by linarith⟩)
    (show h*Real.pi/180 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith,hh'⟩) hu hv huv
  have he : (h-a)/(h-l)*(l*Real.pi/180) + (a-l)/(h-l)*(h*Real.pi/180) = a*Real.pi/180 := by
    have hne : h-l ≠ 0 := by linarith
    field_simp
    ring
  simp only [smul_eq_mul,he] at hs hc
  unfold earSin earCos at *
  linarith only [hc,mul_le_mul_of_nonneg_left hs hk,
    mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left h₂ hv,
    congrArg (fun x : ℝ => x*L) huv]

#print axioms ear_interpolate

theorem ear_cot_bound (hu : 1 ≤ u) (hp : 30 ≤ ψ) (hP : 0 < earP u ψ) :
    209/1000 + 314/1000 * (earP u ψ / 30) ≤ Real.tan ((90-ψ)*Real.pi/180) := by
  have h := ear_9_6_angle hu hP
  have hπ := Real.pi_gt_d2
  have h₁ : 0 ≤ (90-ψ)*Real.pi/180 := by nlinarith
  have h₂ : (90-ψ)*Real.pi/180 < Real.pi/2 := by nlinarith
  apply le_trans _ (Real.le_tan h₁ h₂)
  nlinarith only [h,mul_nonneg (show 0 ≤ 90-ψ by linarith)
    (show 0 ≤ Real.pi-3.14 by linarith)]

#print axioms ear_cot_bound

/-- Ratio estimates for the two intervals of (9.7) below sixty degrees. -/
theorem ear_ratio_low {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (ha : 30 ≤ a) (ha' : a ≤ 60) :
    (if a ≤ 45 then 85/100 + 22/100*ρ else 68/100 + 27/100*ρ) ≤
      earCos a + (209/1000 + 314/1000*ρ)*earSin a := by
  have hsq2 : 707/1000 ≤ Real.sqrt 2/2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have hsq3 : 866/1000 ≤ Real.sqrt 3/2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  have hk : 0 ≤ 209/1000 + 314/1000*ρ := by positivity
  split
  next h =>
    apply ear_interpolate (by norm_num) ha h (by norm_num) hk
    · unfold earCos earSin
      rw [show 30*Real.pi/180 = Real.pi/6 by ring,Real.cos_pi_div_six,Real.sin_pi_div_six]
      linarith
    · unfold earCos earSin
      rw [show 45*Real.pi/180 = Real.pi/4 by ring,Real.cos_pi_div_four,Real.sin_pi_div_four]
      linarith [mul_le_mul_of_nonneg_left hsq2 hk]
  next h =>
    apply ear_interpolate (by norm_num) (le_of_not_ge h) ha' (by norm_num) hk
    · unfold earCos earSin
      rw [show 45*Real.pi/180 = Real.pi/4 by ring,Real.cos_pi_div_four,Real.sin_pi_div_four]
      linarith [mul_le_mul_of_nonneg_left hsq2 hk]
    · unfold earCos earSin
      rw [show 60*Real.pi/180 = Real.pi/3 by ring,Real.cos_pi_div_three,Real.sin_pi_div_three]
      linarith [mul_le_mul_of_nonneg_left hsq3 hk]

#print axioms ear_ratio_low

theorem ear_recip (hv : 1 ≤ v) {b k ρ : ℝ} (hb : 1 ≤ b) (hk : 0 ≤ k)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (h : 1+(b-1)*ρ ≤ v) (h' : k*b ≤ b^2-1) :
    k*ρ ≤ v - 1/v := by
  have hv' : 0 < v := by linarith
  rw [le_sub_comm, div_le_iff₀ hv']
  rcases le_total v b with h₁|h₁
  · have h₃ : k ≤ (b-1) + (b-1)/b := by
      rw [← sub_le_iff_le_add',le_div_iff₀ (by linarith : 0 < b)]
      nlinarith
    have h₄ : (b-1)/b*v ≤ b-1 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < b)]
      nlinarith
    linarith only [h,mul_le_mul_of_nonneg_right h hv'.le,
      mul_le_mul_of_nonneg_right h₃ (mul_nonneg hρ hv'.le),mul_le_mul_of_nonneg_right h₄ hρ]
  · have h₂ : k ≤ b := by nlinarith
    nlinarith only [h',h₁,h₂,mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hk hρ') hv'.le,mul_nonneg (sub_nonneg.mpr h₁)
        (show 0 ≤ v+b-k by linarith)]

#print axioms ear_recip

theorem ear_sin_mono (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 90) :
    earSin a ≤ earSin c := by
  have hp := Real.pi_pos
  apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> nlinarith

#print axioms ear_sin_mono

theorem ear_9_7_low (hu : 1 ≤ u) (hv : 1 ≤ v) (hd : 1 ≤ d)
    (ha : 30 ≤ a) (ha' : a ≤ 60) (hp : 30 ≤ ψ)
    (hlaw : d^2 = u^2 + v^2 - 2*u*v*earCos a)
    (hratio : v/u = earCos a + Real.tan ((90-ψ)*Real.pi/180)*earSin a) :
    earP u ψ ≤ 100*bConst*earSin a*(u*v-earM d a) := by
  have hsin : 1/2 ≤ earSin a := by
    have h := ear_sin_mono (by norm_num) ha (by linarith)
    unfold earSin at *
    rwa [show 30*Real.pi/180 = Real.pi/6 by ring,Real.sin_pi_div_six] at h
  have hbu := mul_le_mul bConst_bounds.1 hsin (by norm_num)
    (by linarith [bConst_bounds.1])
  have hm := (ear_9_3 hu hv hd hlaw).1
  have h₀ : 0 ≤ u*v-earM d a := by linarith
  by_cases hP : 0 < earP u ψ
  · let ρ := earP u ψ / 30
    obtain ⟨hP',_,hu'⟩ := ear_9_6_length hu hP
    have hρ : 0 ≤ ρ := by unfold ρ; positivity
    have hρ' : ρ ≤ 1 := by unfold ρ; linarith
    change 1527/1000 + 204/1000 * ρ ≤ u at hu'
    have hgap := ear_gap hu hv hd ha (by linarith) hlaw
    have h₁ : 87/100 ≤ u - 1/u := by
      rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < u)]
      nlinarith [show 1527/1000 ≤ u by linarith]
    have h₂ := (ear_ratio_low hρ hρ' ha ha').trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (ear_cot_bound hu hp hP)
        (show 0 ≤ earSin a by linarith)) (earCos a))
    rw [← hratio,le_div_iff₀ (by linarith : 0 < u)] at h₂
    have h₃ : 0 ≤ u - 1/u := by linarith
    have he : earP u ψ = 30*ρ := by unfold ρ; ring
    split at h₂
    · have hv' : 1+(179/100-1)*ρ ≤ v := by
        nlinarith only [h₂,hρ,hρ',sq_nonneg ρ,mul_le_mul_of_nonneg_left hu'
          (show 0 ≤ 85/100+22/100*ρ by positivity)]
      have h₄ := ear_recip hv (by norm_num) (by norm_num : (0 : ℝ) ≤ 122/100)
        hρ hρ' hv' (by norm_num)
      linarith only [he,hρ,hgap,mul_le_mul h₁ h₄ (by positivity) h₃,
        mul_le_mul_of_nonneg_right hbu h₀]
    next h =>
      have hv' : 1+(1588/1000-1)*ρ ≤ v := by
        nlinarith only [h₂,hρ,hρ',sq_nonneg ρ,mul_le_mul_of_nonneg_left hu'
          (show 0 ≤ 68/100+27/100*ρ by positivity)]
      have h₄ := ear_recip hv (by norm_num) (by norm_num : (0 : ℝ) ≤ 95/100)
        hρ hρ' hv' (by norm_num)
      have hs : 7/10 ≤ earSin a := by
        have hh := ear_sin_mono (by norm_num) (le_of_not_ge h) (by linarith)
        unfold earSin at hh ⊢
        rw [show 45*Real.pi/180 = Real.pi/4 by ring,Real.sin_pi_div_four] at hh
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
      have hbu' := mul_le_mul bConst_bounds.1 hs (by norm_num)
        (by linarith [bConst_bounds.1])
      linarith only [he,hρ,hgap,mul_le_mul h₁ h₄ (by positivity) h₃,
        mul_le_mul_of_nonneg_right hbu' h₀]
  · exact (le_of_not_gt hP).trans (mul_nonneg (by linarith) h₀)

#print axioms ear_9_7_low

theorem ear_72_bounds : 308/1000 ≤ earCos 72 ∧ 95/100 ≤ earSin 72 := by
  have hp := Real.pi_gt_d2
  have hp' := Real.pi_lt_d4
  have h0 : 0 ≤ Real.pi/10 := by positivity
  have h1 : Real.pi/10 ≤ 315/1000 := by linarith
  unfold earCos earSin
  rw [show 72*Real.pi/180 = Real.pi/2-Real.pi/10 by ring,Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub]
  constructor
  · linarith only [hp,Real.sin_ge_sub_cube h0,pow_le_pow_left₀ h0 h1 3]
  · linarith only [Real.one_sub_sq_div_two_le_cos (x := Real.pi/10),
      pow_le_pow_left₀ h0 h1 2]

#print axioms ear_72_bounds

theorem ear_ratio_mid (ha : 60 ≤ a) (ha' : a ≤ 72)
    (ht : 0 ≤ t) (ht' : t ≤ 58/100) :
    308/1000 + 95/100*t ≤ earCos a + t*earSin a := by
  apply ear_interpolate (by norm_num) ha ha' (by norm_num) ht
  · unfold earCos earSin
    rw [show 60*Real.pi/180 = Real.pi/3 by ring,Real.cos_pi_div_three,Real.sin_pi_div_three]
    have hsq3 : 866/1000 ≤ Real.sqrt 3/2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
    linarith [mul_le_mul_of_nonneg_left hsq3 ht]
  · linarith [ear_72_bounds.1,mul_le_mul_of_nonneg_left ear_72_bounds.2 ht]

#print axioms ear_ratio_mid

theorem ear_mid_cot (ha : 60 ≤ a) (ha' : a ≤ 72)
    (hu : 1527/1000 ≤ u) (hv : v ≤ 13/10) (ht : 0 ≤ t)
    (hratio : v/u = earCos a + t*earSin a) :
    t ≤ 58/100 ∧ 1527/1000 * (308/1000 + 95/100*t) ≤ v := by
  have hπ := Real.pi_pos
  have hs : 0 ≤ earSin a := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  have ht' : t ≤ 58/100 := by
    by_contra! h
    have hr := (ear_ratio_mid ha ha' (by norm_num) (le_refl (58/100))).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right h.le hs) (earCos a))
    rw [← hratio,le_div_iff₀ (by linarith : 0 < u)] at hr
    linarith
  refine ⟨ht',?_⟩
  have hr := ear_ratio_mid ha ha' ht ht'
  rw [← hratio,le_div_iff₀ (by linarith : 0 < u)] at hr
  linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 308/1000 + 95/100*t by positivity)]

#print axioms ear_mid_cot

variable {δ : ℝ}

/-- Under the small-v ratio constraint, sin(ψ-24°) ≥ sin ψ / u. -/
theorem ear_angle_gap (hu : 1527/1000 ≤ u) (hp : 30 ≤ ψ) (hp' : ψ ≤ 90)
    (hd : 0 ≤ δ) (hd' : δ ≤ 90) (he : earSin ψ = u*earSin δ)
    (ht : Real.tan ((90-ψ)*Real.pi/180) ≤ 58/100) :
    24 ≤ ψ-δ := by
  have hπ := Real.pi_pos
  have hπ' := Real.pi_lt_d2
  have hpos : 0 < earSin ψ := Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have hc : earCos ψ ≤ 58/100*earSin ψ := by
    rw [show (90-ψ)*Real.pi/180 = Real.pi/2-ψ*Real.pi/180 by ring,
      Real.tan_eq_sin_div_cos,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub] at ht
    exact (div_le_iff₀ hpos).mp ht
  have h0 : 0 ≤ earSin 24 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h1 : earSin 24 ≤ 42/100 :=
    (Real.sin_le (by linarith : 0 ≤ 24*Real.pi/180)).trans (by linarith)
  have h2 : 91/100 ≤ earCos 24 := by
    unfold earCos
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := 24*Real.pi/180)]
  have h3 : earSin δ ≤ 66/100 * earSin ψ := by
    have hd0 : 0 ≤ earSin δ := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
    nlinarith only [he,hd0,mul_le_mul_of_nonneg_right hu hd0]
  have h4 : earSin δ ≤ earSin (ψ-24) := by
    have h₁ := mul_le_mul_of_nonneg_left h2 hpos.le
    have h₂ := mul_le_mul hc h1 h0 (by positivity)
    rw [show earSin (ψ-24) = earSin ψ*earCos 24 - earCos ψ*earSin 24 by
      unfold earSin earCos
      rw [show (ψ-24)*Real.pi/180 = ψ*Real.pi/180-24*Real.pi/180 by ring,Real.sin_sub]]
    linarith only [hpos,h₁,h₂,h3]
  by_contra! hn
  exact (not_lt.mpr h4) (Real.strictMonoOn_sin
    ⟨by nlinarith,by nlinarith⟩ ⟨by nlinarith,by nlinarith⟩ (by nlinarith))

#print axioms ear_angle_gap

theorem ear_angle_gap_rad (hu : 1527/1000 ≤ u) (hδ : δ ≤ ψ)
    (he : earSin ψ = u*earSin δ) (hrad : u ≤ 2*earSin ψ) :
    15 ≤ ψ-δ := by
  have hp := Real.pi_lt_d2
  have hπ := Real.pi_pos
  have h₁ : 1/2 ≤ earSin δ := by nlinarith
  have h₂ := Real.abs_sin_sub_sin_le (ψ*Real.pi/180) (δ*Real.pi/180)
  rw [abs_of_nonneg (by nlinarith : 0 ≤ ψ*Real.pi/180-δ*Real.pi/180)] at h₂
  have h₃ : earSin ψ - earSin δ ≤ ψ*Real.pi/180 - δ*Real.pi/180 :=
    (le_abs_self _).trans h₂
  linarith only [h₃,he,mul_le_mul_of_nonneg_right
    (show 527/1000 ≤ u-1 by linarith) (show 0 ≤ earSin δ by linarith),
    h₁,mul_le_mul_of_nonneg_right hp.le (sub_nonneg.mpr hδ)]

#print axioms ear_angle_gap_rad

theorem ear_mid_P (hu : 1 ≤ u) (hv : 1 ≤ v) (hp : 30 ≤ ψ) (hP : 0 < earP u ψ)
    (hcot : 1527/1000 * (308/1000 + 95/100*Real.tan ((90-ψ)*Real.pi/180)) ≤ v) :
    earP u ψ ≤ 15+70*(v-1) := by
  have hh := ear_9_6_angle hu hP
  have hπ := Real.pi_gt_d2
  have h₁ : 0 ≤ (90-ψ)*Real.pi/180 := by nlinarith
  have h₂ : (90-ψ)*Real.pi/180 < Real.pi/2 := by nlinarith
  have h₃ := Real.le_tan h₁ h₂
  linarith only [hh,h₃,hcot,hv,mul_nonneg (show 0 ≤ 90-ψ by linarith)
    (show 0 ≤ Real.pi-3.14 by linarith)]

#print axioms ear_mid_P

theorem ear_9_7_mid (hu : 1 ≤ u) (hv : 1 ≤ v) (hd : 1 ≤ d)
    (ha : 60 ≤ a) (ha' : a ≤ 72) (hp : 30 ≤ ψ)
    (hlaw : d^2 = u^2 + v^2 - 2*u*v*earCos a)
    (hratio : v/u = earCos a + Real.tan ((90-ψ)*Real.pi/180)*earSin a)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 90) (hδψ : δ ≤ ψ) (he : earSin ψ = u*earSin δ)
    (hrad : u ≤ 2*earSin ψ) :
    earP u ψ ≤ 100*bConst*earSin a*(u*v-earM d a) + 2/3*(ψ-δ) := by
  have hbu := ear_sin_lower ha (by linarith)
  have hm := (ear_9_3 hu hv hd hlaw).1
  have h₀ := mul_le_mul_of_nonneg_right hbu (sub_nonneg.mpr hm)
  by_cases hP : 0 < earP u ψ
  · obtain ⟨hP',_,hu'⟩ := ear_9_6_length hu hP
    have hu₀ : 1527/1000 ≤ u := by linarith
    have hgap := ear_gap hu hv hd (by linarith) (by linarith) hlaw
    have h₁ : 87/100 ≤ u - 1/u := by
      rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < u)]
      nlinarith
    have h₂ : 0 ≤ u-1/u := by linarith
    rcases le_total (13/10) v with hv'|hv'
    · have hv₀ : 53/100 ≤ v-1/v := by
        rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < v)]
        nlinarith
      linarith only [h₀,hgap,hP',mul_le_mul h₁ hv₀ (by norm_num) h₂,
        ear_angle_gap_rad hu₀ hδψ he hrad]
    · have hv₀ : 17/10*(v-1) ≤ v-1/v := by
        rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < v)]
        nlinarith
      have hc := ear_cot_bound hu hp hP
      obtain ⟨ht,ht'⟩ := ear_mid_cot ha ha' hu₀ hv' (by linarith) hratio
      have hψ : ψ ≤ 90 := by linarith [ear_9_6_angle hu hP]
      have hi := ear_angle_gap hu₀ hp hψ hδ hδ' he ht
      linarith only [h₀,hgap,hv,hi,mul_le_mul h₁ hv₀ (by linarith) h₂,
        ear_mid_P hu hv hp hP ht']
  · linarith

#print axioms ear_9_7_mid

/-- The scalar inequality after removing the edge correction in (9.5).
δ is the principal angle satisfying d sin δ = sin a. -/
def EarScalar (a c d δ : ℝ) : Prop :=
    0 ≤ 100*bConst*(earSin c + earM d a*earSin a) - 200 - 5/3*(c-60) +
      earSlope a c*(a+δ+c/2-150)

theorem ear_m_cos (hd : 1 ≤ d) (hδ : 0 ≤ δ) (hδ' : δ ≤ 90)
    (hs : d*earSin δ = earSin a) :
    earM d a = earCos a + d*earCos δ := by
  have hp := Real.pi_pos
  have hcos : 0 ≤ earCos δ := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith,by nlinarith⟩
  have hsc : earSin δ ^ 2 + earCos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  unfold earM
  rw [← hs,show d^2 - (d*earSin δ)^2 = (d*earCos δ)^2 by
    linarith only [congrArg (fun x : ℝ => d^2*x) hsc],
    Real.sqrt_sq (mul_nonneg (by linarith) hcos)]

#print axioms ear_m_cos

theorem ear_scalar_mono {d₀ δ₀ : ℝ} (hd₀ : 1 ≤ d₀) (hd : d₀ ≤ d)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 90) (hδ₀ : 0 ≤ δ₀) (hδ₀' : δ₀ ≤ 90)
    (hs : d*earSin δ = earSin a) (hs₀ : d₀*earSin δ₀ = earSin a)
    (h : EarScalar a c d₀ δ₀) : EarScalar a c d δ := by
  have hp := Real.pi_pos
  have hsa : 0 ≤ earSin a := by
    rw [← hs]
    exact mul_nonneg (by linarith)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))
  have hm : earM d₀ a ≤ earM d a := by
    unfold earM
    exact add_le_add_right (Real.sqrt_le_sqrt (by nlinarith)) _
  have ht : 0 ≤ earSlope a c ∧ earSlope a c ≤ 2/3 := by
    unfold earSlope
    split <;> norm_num
  have hgap : earSlope a c*(δ₀-δ) ≤ 60*(earSin a*(earM d a-earM d₀ a)) := by
    rcases le_total δ₀ δ with hle|hle
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ht.1 (by linarith))
        (by have := sub_nonneg.mpr hm; positivity)
    have hsin : δ₀-δ ≤ 90*earSin (δ₀-δ) := by
      have h₁ := Real.mul_le_sin
        (by nlinarith : 0 ≤ (δ₀-δ)*Real.pi/180) (by nlinarith)
      rw [show 2/Real.pi*((δ₀-δ)*Real.pi/180) = (δ₀-δ)/90 by field_simp; ring] at h₁
      unfold earSin
      linarith only [h₁]
    have he : d*d₀*earSin (δ₀-δ) = earSin a*(earM d a-earM d₀ a) := by
      rw [ear_m_cos (by linarith) hδ hδ' hs,ear_m_cos hd₀ hδ₀ hδ₀' hs₀,
        show earSin (δ₀-δ) = earSin δ₀*earCos δ-earCos δ₀*earSin δ by
          unfold earSin earCos
          rw [show (δ₀-δ)*Real.pi/180 = δ₀*Real.pi/180-δ*Real.pi/180 by ring,Real.sin_sub]]
      linarith only [congrArg (fun x : ℝ => d*earCos δ*x) hs₀,
        congrArg (fun x : ℝ => d₀*earCos δ₀*x) hs]
    have hprod := mul_le_mul_of_nonneg_right (show 1 ≤ d*d₀ by nlinarith)
      (show 0 ≤ earSin (δ₀-δ) by linarith)
    linarith only [he,hprod,hsin,mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hle)]
  have hb := mul_le_mul_of_nonneg_right (show 60 ≤ 100*bConst by linarith [bConst_bounds.1])
    (mul_nonneg hsa (sub_nonneg.mpr hm))
  unfold EarScalar at *
  linarith only [h,hgap,hb]

#print axioms ear_scalar_mono

def earPrincipal (d a : ℝ) : ℝ := Real.arcsin (earSin a / d)*180/Real.pi

theorem ear_principal_spec (hd : 1 ≤ d) (ha : 30 ≤ a) (ha' : a ≤ 90) :
    0 ≤ earPrincipal d a ∧ earPrincipal d a ≤ 90 ∧
    d*earSin (earPrincipal d a) = earSin a := by
  have hp := Real.pi_pos
  have hd' : 0 < d := by linarith
  have hsa : 0 ≤ earSin a := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  have h0 := div_nonneg hsa hd'.le
  have h1 : earSin a/d ≤ 1 := (div_le_iff₀ hd').mpr (by
    linarith [show earSin a ≤ 1 from Real.sin_le_one _])
  unfold earPrincipal
  refine ⟨div_nonneg (mul_nonneg (Real.arcsin_nonneg.mpr h0) (by norm_num)) hp.le,
    (div_le_iff₀ hp).mpr (by linarith [Real.arcsin_le_pi_div_two (earSin a/d)]),?_⟩
  unfold earSin at *
  rw [show Real.arcsin (Real.sin (a*Real.pi/180)/d)*180/Real.pi*Real.pi/180 =
    Real.arcsin (Real.sin (a*Real.pi/180)/d) by field_simp,Real.sin_arcsin (by linarith) h1]
  field_simp

#print axioms ear_principal_spec

theorem ear_sin_strict (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 90) :
    earSin a < earSin c := by
  have hp := Real.pi_pos
  exact Real.strictMonoOn_sin ⟨by nlinarith,by nlinarith⟩
    ⟨by nlinarith,by nlinarith⟩ (by nlinarith)

#print axioms ear_sin_strict

theorem EarTriangle.sine_rule (h : EarTriangle x y z α β γ B) :
    y*earSin α = x*earSin β := by
  have he := h.areaA.symm.trans h.areaB
  apply mul_left_cancel₀ (show bConst*z ≠ 0 by
    exact mul_ne_zero (by linarith [bConst_bounds.1]) (by linarith [h.hz]))
  linarith only [he]

#print axioms EarTriangle.sine_rule

theorem EarTriangle.side_ratio (h : EarTriangle u v d ψ φ a B) :
    v/u = earCos a + Real.tan ((90-ψ)*Real.pi/180)*earSin a := by
  have hp := Real.pi_pos
  have hψ : 30 ≤ ψ := h.ha
  have hψ' : ψ ≤ 120 := by linarith [h.sum,h.hb,h.hg]
  have hpos : 0 < earSin ψ := Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have hφ : earSin φ = earSin ψ * earCos a + earCos ψ * earSin a := by
    unfold earSin earCos
    rw [show φ*Real.pi/180 = Real.pi-(ψ*Real.pi/180+a*Real.pi/180) by
      linarith only [congrArg (fun x : ℝ => x*Real.pi) h.sum],Real.sin_pi_sub,Real.sin_add]
  have hs := h.sine_rule
  rw [hφ] at hs
  rw [show (90-ψ)*Real.pi/180 = Real.pi/2-ψ*Real.pi/180 by ring,Real.tan_eq_sin_div_cos,
    Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub]
  change v/u = earCos a + earCos ψ / earSin ψ * earSin a
  have hu : 0 < u := by linarith [h.hx]
  field_simp
  linarith only [hs]

#print axioms EarTriangle.side_ratio

theorem ear_diagonal (hr : 1 ≤ r) (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hc : 60 ≤ c) (hc' : c ≤ 120) (hlaw : d^2 = r^2+s^2-2*r*s*earCos c) :
    1 ≤ 2*earSin (c/2) ∧ 2*earSin (c/2) ≤ d := by
  have he : earCos c = 1-2*earSin (c/2)^2 := by
    unfold earCos earSin
    rw [show c*Real.pi/180 = 2*(c/2*Real.pi/180) by ring,Real.cos_two_mul_eq_one_sub]
  have h₁ := ear_sin_mono (by norm_num : (0 : ℝ) ≤ 30)
    (show 30 ≤ c/2 by linarith) (by linarith)
  have ht : earSin 30 = 1/2 := by
    unfold earSin
    rw [show 30*Real.pi/180 = Real.pi/6 by ring,Real.sin_pi_div_six]
  have hrs : 1 ≤ r*s := by nlinarith
  rw [he] at hlaw
  refine ⟨by linarith,?_⟩
  nlinarith only [hd,hlaw,sq_nonneg (r-s),
    mul_le_mul_of_nonneg_right hrs (sq_nonneg (earSin (c/2)))]

#print axioms ear_diagonal

theorem ear_9_5_scalar (ha : 30 ≤ a) (ha' : a ≤ 90) (hc : 60 < c)
    (hac : a ≤ c) (hd : a+c ≤ 180) (h : EarTriangle u v d ψ φ a B)
    (hlaw : d^2 = u^2+v^2-2*u*v*earCos a) (hrad : d ≤ 2*earSin a)
    (hscalar : a ≤ 72 ∨ earP u ψ = 0 → EarScalar a c d (earPrincipal d a)) :
    earP u ψ ≤ 100*bConst*(earSin c + u*v*earSin a) - 200 - 5/3*(c-60) +
      earSlope a c*(a+ψ+c/2-150) := by
  have hu := h.hx
  have hv := h.hy
  have hd' := h.hz
  have hp := h.ha
  have hs := h.flip.sine_rule
  have hr : u ≤ 2*earSin ψ := by
    apply le_of_mul_le_mul_left _ (show 0 < d by linarith)
    linarith only [hs,mul_le_mul_of_nonneg_right hrad (by linarith : 0 ≤ u)]
  by_cases hcase : a ≤ 72 ∨ earP u ψ = 0
  · have hbase := hscalar hcase
    obtain ⟨hδ,hδ',hs'⟩ := ear_principal_spec hd' ha ha'
    have he : earSin ψ = u*earSin (earPrincipal d a) := by
      apply mul_left_cancel₀ (show d ≠ 0 by linarith)
      linarith only [hs,congrArg (fun x : ℝ => u*x) hs']
    have hδψ : earPrincipal d a ≤ ψ := by
      by_contra! hn
      have hh := ear_sin_strict (by linarith) hn hδ'
      have hπ := Real.pi_pos
      have h₀ : 0 ≤ earSin (earPrincipal d a) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
      nlinarith only [he,hh,mul_le_mul_of_nonneg_right hu h₀]
    have hgap : earP u ψ ≤ 100*bConst*earSin a*(u*v-earM d a) +
        earSlope a c*(ψ-earPrincipal d a) := by
      rcases le_or_gt a 60 with hlo|hhi
      · unfold earSlope
        rw [ite_eq_right (not_lt.mpr ((min_le_left a c).trans hlo)),zero_mul,add_zero]
        exact ear_9_7_low hu hv hd' ha hlo hp hlaw h.side_ratio
      · unfold earSlope
        rw [ite_eq_left (lt_min hhi hc)]
        rcases hcase with hmid|hzero
        · exact ear_9_7_mid hu hv hd' hhi.le hmid hp hlaw h.side_ratio hδ hδ' hδψ he hr
        · rw [hzero]
          have hm := (ear_9_3 hu hv hd' hlaw).1
          have hb := ear_sin_lower hhi.le (by linarith)
          exact add_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hm))
            (mul_nonneg (by norm_num) (sub_nonneg.mpr hδψ))
    unfold EarScalar at hbase
    linarith only [hbase,hgap]
  · push Not at hcase
    exact ear_9_5_high hcase.1.le hac hd hu hv hp hr
      (lt_of_le_of_ne (le_max_left _ _) (Ne.symm hcase.2))

#print axioms ear_9_5_scalar

/-- The remaining two-angle inequality at the minimum diagonal length.
All dependence on individual side lengths and the edge terms has disappeared. -/
def EarScalarGoal : Prop :=
  ∀ a c : ℝ, 60 < c → c ≤ 120 → c/2 ≤ a → a < c → a+c ≤ 180 →
    EarScalar a c (2*earSin (c/2)) (earPrincipal (2*earSin (c/2)) a)

/-- Lemma 9.1 conditional only on the last scalar inequality, with elementary
metric hypotheses stated explicitly. The inputs d ≤ 2 sin a and a+c ≤ 180
respectively use the circumradius bound and Delaunay condition. -/
theorem lemma_9_1_of_scalar (hscalar : EarScalarGoal)
    (h : EarTriangle u v d ψ φ a (earExcess a u v + 1))
    (k : EarTriangle r s d β γ c (earExcess c r s + 1))
    (hd : a+c ≤ 180) (hrad : d ≤ 2*earSin a)
    (hlaw : d^2 = u^2+v^2-2*u*v*earCos a)
    (hlaw' : d^2 = r^2+s^2-2*r*s*earCos c) :
    EarBound a c φ ψ β γ u v r s := by
  rcases le_or_gt c 60 with hc|hc
  · exact ear_9_2_small hc h k
  have hsum : φ + ψ + a = 180 := by linarith [h.sum]
  rcases le_or_gt c a with hac|hac
  · exact ear_9_2_large hc hac hd k.ha k.hb k.sum h.hb h.ha hsum
      k.hx k.hy h.hx h.hy k.sine_rule h.swap.sine_rule
  apply ear_of_9_5 hc.le k.ha k.hb k.sum hsum k.hx k.hy k.sine_rule
  have ha' : a ≤ 90 := by linarith
  have hc' : c ≤ 120 := by linarith [k.ha,k.hb,k.sum]
  apply ear_9_5_scalar h.hg ha' hc hac.le hd h hlaw hrad
  intro _
  obtain ⟨hd₀,hdd⟩ := ear_diagonal k.hx k.hy k.hz hc.le hc' hlaw'
  have ha : c/2 ≤ a := by
    by_contra! hn
    linarith [ear_sin_strict (by linarith [h.hg]) hn (by linarith)]
  obtain ⟨hδ,hδ',hs⟩ := ear_principal_spec h.hz h.hg ha'
  obtain ⟨hδ₀,hδ₀',hs₀⟩ := ear_principal_spec hd₀ h.hg ha'
  exact ear_scalar_mono hd₀ hdd hδ hδ' hδ₀ hδ₀' hs hs₀
    (hscalar a c hc hc' ha hac hd)

#print axioms lemma_9_1_of_scalar

end
end ErdosOlerCore
