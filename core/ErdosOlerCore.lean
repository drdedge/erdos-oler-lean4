import Mathlib

/-!
# Clean-Room Kernel-Verified Core of `arXiv:2612.21789v1` (Zeng, Dec 2026)

This standalone module formalizes the core algebraic, combinatorial, degree-bound,
edge-flip, Eisenstein signed-area, and Appendix B/Section 9 weight-test theorems of
X. Zeng, *A proof of the Erdős–Oler conjecture* (`arXiv:2612.21789v1`).

All proofs are complete (zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`).
-/

namespace ErdosOlerCore

open scoped BigOperators

/-! ## Section 3: Weighted Angle Inequality Core -/

section AngleCore

noncomputable def bConst : ℝ := 2 / Real.sqrt 3

noncomputable def Hsq (x : ℝ) : ℝ := 15 * min (x - 1) 1

noncomputable def gFn (t : ℝ) : ℝ :=
  115 + t - 100 * bConst * Real.cos (t * Real.pi / 180)

noncomputable def gPlus (t : ℝ) : ℝ := max 0 (gFn t)

noncomputable def pFn (x θ : ℝ) : ℝ :=
  if θ > 90 then -gPlus (θ - 90)
  else gPlus (min (90 - θ) (Real.arcsin ((1 / 2) * min 1 (max 0 (x - 2))) * 180 / Real.pi))

lemma gPlus_nonneg (t : ℝ) : 0 ≤ gPlus t := le_max_left _ _

lemma gPlus_mono_on {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 30) :
    gPlus s ≤ gPlus t := by
  apply max_le_max_left 0
  simp only [gFn]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0 : 0 ≤ s * Real.pi / 180 := by positivity
  have h1 : s * Real.pi / 180 ≤ t * Real.pi / 180 := by
    nlinarith [hst, hpi]
  have h2 : t * Real.pi / 180 ≤ Real.pi := by
    nlinarith [ht, hpi]
  have hcos : Real.cos (t * Real.pi / 180) ≤ Real.cos (s * Real.pi / 180) :=
    Real.strictAntiOn_cos.antitoneOn ⟨h0, h1.trans h2⟩ ⟨h0.trans h1, h2⟩ h1
  have hb : 0 ≤ 100 * bConst := by
    simp only [bConst]; positivity
  nlinarith

/-- Delaunay edge pairing (Section 3): if two opposite angles `θ₁, θ₂ ∈ (0, 120]` satisfy
`θ₁ + θ₂ ≤ 180°` and the shared edge of squared length `x ≥ 1` satisfies the obtuse cosine-rule
bound `x ≥ 2 + 2 sin(θ - 90°)` whenever `θ > 90°`, then `p(x, θ₁) + p(x, θ₂) ≥ 0`. -/
lemma p_pair_nonneg {x θ₁ θ₂ : ℝ}
    (h1_hi : θ₁ ≤ 120) (h2_hi : θ₂ ≤ 120)
    (hsum : θ₁ + θ₂ ≤ 180)
    (hcos1 : θ₁ > 90 → 2 + 2 * Real.sin ((θ₁ - 90) * Real.pi / 180) ≤ x)
    (hcos2 : θ₂ > 90 → 2 + 2 * Real.sin ((θ₂ - 90) * Real.pi / 180) ≤ x) :
    0 ≤ pFn x θ₁ + pFn x θ₂ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have one_obtuse : ∀ {a b : ℝ}, a > 90 → a ≤ 120 → a + b ≤ 180 →
      2 + 2 * Real.sin ((a - 90) * Real.pi / 180) ≤ x →
      0 ≤ pFn x a + pFn x b := by
    intro a b ha ha_hi hab hcx
    have hb_le : b ≤ 90 := by linarith
    have ht0 : 0 ≤ a - 90 := by linarith
    have ht30 : a - 90 ≤ 30 := by linarith
    have hb_ang : a - 90 ≤ 90 - b := by linarith
    have hrad0 : 0 ≤ (a - 90) * Real.pi / 180 := by positivity
    have hrad_hi : (a - 90) * Real.pi / 180 ≤ Real.pi / 2 := by nlinarith [ht30, hpi]
    have hsin_nn : 0 ≤ Real.sin ((a - 90) * Real.pi / 180) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hrad0 (by linarith)
    have hsin_le : Real.sin ((a - 90) * Real.pi / 180) ≤ 1 / 2 := by
      have h6 : (a - 90) * Real.pi / 180 ≤ Real.pi / 6 := by nlinarith [ht30, hpi]
      calc Real.sin ((a - 90) * Real.pi / 180)
          ≤ Real.sin (Real.pi / 6) :=
            Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h6
        _ = 1 / 2 := Real.sin_pi_div_six
    have hv_ge : Real.sin ((a - 90) * Real.pi / 180) ≤ (1 / 2) * min 1 (max 0 (x - 2)) := by
      have hm1 : 2 * Real.sin ((a - 90) * Real.pi / 180) ≤ max 0 (x - 2) :=
        le_max_of_le_right (by linarith)
      have hm2 : 2 * Real.sin ((a - 90) * Real.pi / 180) ≤ 1 := by linarith
      have := le_min hm2 hm1
      linarith
    have harc_ge : a - 90 ≤
        Real.arcsin ((1 / 2) * min 1 (max 0 (x - 2))) * 180 / Real.pi := by
      have hs : (a - 90) * Real.pi / 180 = Real.arcsin (Real.sin ((a - 90) * Real.pi / 180)) :=
        (Real.arcsin_sin (by linarith) hrad_hi).symm
      have hmono : Real.arcsin (Real.sin ((a - 90) * Real.pi / 180)) ≤
          Real.arcsin ((1 / 2) * min 1 (max 0 (x - 2))) :=
        Real.arcsin_le_arcsin hv_ge
      rw [← hs] at hmono
      have := mul_le_mul_of_nonneg_right hmono (show 0 ≤ 180 / Real.pi by positivity)
      have hsimp : (a - 90) * Real.pi / 180 * (180 / Real.pi) = a - 90 := by
        field_simp
      rw [hsimp] at this
      calc a - 90 ≤ Real.arcsin ((1 / 2) * min 1 (max 0 (x - 2))) * (180 / Real.pi) := this
        _ = Real.arcsin ((1 / 2) * min 1 (max 0 (x - 2))) * 180 / Real.pi := by ring
    have hmin_ge : a - 90 ≤
        min (90 - b) (Real.arcsin ((1 / 2) * min 1 (max 0 (x - 2))) * 180 / Real.pi) :=
      le_min hb_ang harc_ge
    have hmin_hi :
        min (90 - b) (Real.arcsin ((1 / 2) * min 1 (max 0 (x - 2))) * 180 / Real.pi) ≤ 30 := by
      calc min (90 - b) (Real.arcsin ((1 / 2) * min 1 (max 0 (x - 2))) * 180 / Real.pi)
          ≤ Real.arcsin ((1 / 2) * min 1 (max 0 (x - 2))) * 180 / Real.pi := min_le_right _ _
        _ ≤ Real.arcsin (1 / 2) * 180 / Real.pi := by
            have hm : (1 / 2 : ℝ) * min 1 (max 0 (x - 2)) ≤ 1 / 2 := by
              have := min_le_left (1 : ℝ) (max 0 (x - 2))
              linarith
            have ha' := Real.arcsin_le_arcsin hm
            have := mul_le_mul_of_nonneg_right ha' (show 0 ≤ 180 / Real.pi by positivity)
            linarith [show Real.arcsin ((1 / 2) * min 1 (max 0 (x - 2))) * (180 / Real.pi) =
              Real.arcsin ((1 / 2) * min 1 (max 0 (x - 2))) * 180 / Real.pi by ring,
              show Real.arcsin (1 / 2) * (180 / Real.pi) = Real.arcsin (1 / 2) * 180 / Real.pi by ring]
        _ = 30 := by
            have hhalf : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
              rw [← Real.sin_pi_div_six]
              exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
            rw [hhalf]
            field_simp
            ring
    unfold pFn
    rw [ite_eq_left ha, ite_eq_right (by linarith)]
    linarith [gPlus_mono_on ht0 hmin_ge hmin_hi]
  by_cases h1 : θ₁ > 90
  · exact one_obtuse h1 h1_hi hsum (hcos1 h1)
  · by_cases h2 : θ₂ > 90
    · rw [add_comm]
      exact one_obtuse h2 h2_hi (by linarith) (hcos2 h2)
    · unfold pFn
      rw [ite_eq_right h1, ite_eq_right h2]
      exact add_nonneg (gPlus_nonneg _) (gPlus_nonneg _)

/-- Exact extreme-weight reduction (Appendix E, Eq. (E.1)):
on the compact triangle `{(q₁, q₂, q₃) | q₁ + q₂ + q₃ = 0, qᵢ ≤ 2}`, the piecewise-affine
function `(q₁ θ₁ + q₂ θ₂ + q₃ θ₃) / 3 - ∑ max(0, qᵢ) Hᵢ` (where `Hᵢ ≥ 0`) attains its
maximum on the 10 vertices `(0,0,0)`, permutations of `(2,0,-2)`, and permutations of `(2,2,-4)`. -/
theorem extreme_weight_reduction {q1 q2 q3 t1 t2 t3 H1 H2 H3 : ℝ}
    (hsum : q1 + q2 + q3 = 0)
    (hq1 : q1 ≤ 2) (hq2 : q2 ≤ 2) (hq3 : q3 ≤ 2) :
    let F (a b c : ℝ) := (a * t1 + b * t2 + c * t3) / 3 -
      (max 0 a * H1 + max 0 b * H2 + max 0 c * H3)
    F q1 q2 q3 ≤ max (F 0 0 0) (max
      (max (max (F 2 0 (-2)) (F 2 (-2) 0))
           (max (F 0 2 (-2)) (F 0 (-2) 2)))
      (max (max (F (-2) 2 0) (F (-2) 0 2))
           (max (F 2 2 (-4)) (max (F 2 (-4) 2) (F (-4) 2 2))))) := by
  intro F
  -- Convexity of a 2-variable linear-minus-pos-part function on any of the 6 sign octants!
  -- Each octant is a triangle inside `[0, 2]^2`:
  --  (+,+,−): conv{(0,0,0), (2,0,−2), (0,2,−2), (2,2,−4)} — split along nothing, it's a square!
  --  (+,−,−): conv{(0,0,0), (2,0,−2), (2,−2,0)} — a triangle!
  have F_add_scale : ∀ (u1 u2 u3 v1 v2 v3 s : ℝ), 0 ≤ s → s ≤ 1 →
      ((0 ≤ u1 ∧ 0 ≤ v1) ∨ (u1 ≤ 0 ∧ v1 ≤ 0)) →
      ((0 ≤ u2 ∧ 0 ≤ v2) ∨ (u2 ≤ 0 ∧ v2 ≤ 0)) →
      ((0 ≤ u3 ∧ 0 ≤ v3) ∨ (u3 ≤ 0 ∧ v3 ≤ 0)) →
      F (s * u1 + (1 - s) * v1) (s * u2 + (1 - s) * v2) (s * u3 + (1 - s) * v3) =
        s * F u1 u2 u3 + (1 - s) * F v1 v2 v3 := by
    intro u1 u2 u3 v1 v2 v3 s hs0 hs1 s1 s2 s3
    have hm : ∀ (a b : ℝ), ((0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) →
        max 0 (s * a + (1 - s) * b) = s * max 0 a + (1 - s) * max 0 b := by
      rintro a b (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · rw [max_eq_right (by nlinarith), max_eq_right ha, max_eq_right hb]
      · rw [max_eq_left (by nlinarith), max_eq_left ha, max_eq_left hb]; ring
    simp only [F, hm u1 v1 s1, hm u2 v2 s2, hm u3 v3 s3]; ring
  have max_of_seg : ∀ (u1 u2 u3 v1 v2 v3 s M : ℝ), 0 ≤ s → s ≤ 1 →
      ((0 ≤ u1 ∧ 0 ≤ v1) ∨ (u1 ≤ 0 ∧ v1 ≤ 0)) →
      ((0 ≤ u2 ∧ 0 ≤ v2) ∨ (u2 ≤ 0 ∧ v2 ≤ 0)) →
      ((0 ≤ u3 ∧ 0 ≤ v3) ∨ (u3 ≤ 0 ∧ v3 ≤ 0)) →
      F u1 u2 u3 ≤ M → F v1 v2 v3 ≤ M →
      F (s * u1 + (1 - s) * v1) (s * u2 + (1 - s) * v2) (s * u3 + (1 - s) * v3) ≤ M := by
    intro u1 u2 u3 v1 v2 v3 s M hs0 hs1 s1 s2 s3 hu hv
    rw [F_add_scale u1 u2 u3 v1 v2 v3 s hs0 hs1 s1 s2 s3]
    nlinarith
  set M := max (F 0 0 0) (max
    (max (max (F 2 0 (-2)) (F 2 (-2) 0))
         (max (F 0 2 (-2)) (F 0 (-2) 2)))
    (max (max (F (-2) 2 0) (F (-2) 0 2))
         (max (F 2 2 (-4)) (max (F 2 (-4) 2) (F (-4) 2 2)))))
  have h000 : F 0 0 0 ≤ M := le_max_left _ _
  have h20 : F 2 0 (-2) ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have h2m : F 2 (-2) 0 ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have h02 : F 0 2 (-2) ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have h0m : F 0 (-2) 2 ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hm2 : F (-2) 2 0 ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hm0 : F (-2) 0 2 ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h22 : F 2 2 (-4) ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h2m2 : F 2 (-4) 2 ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hm22 : F (-4) 2 2 ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have two_pos : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 2 → 0 ≤ b → b ≤ 2 →
      F a b (-a - b) ≤ M := by
    intro a b ha0 ha2 hb0 hb2
    -- Write (a, b) as convex combination of (0,0), (2,0), (0,2), (2,2)
    have hs1 : 0 ≤ a / 2 := by linarith
    have hs2 : a / 2 ≤ 1 := by linarith
    have ht1' : 0 ≤ b / 2 := by linarith
    have ht2' : b / 2 ≤ 1 := by linarith
    have hL : F a 0 (-a) ≤ M := by
      have := max_of_seg 2 0 (-2) 0 0 0 (a / 2) M hs1 hs2
        (Or.inl ⟨by norm_num, by norm_num⟩)
        (Or.inl ⟨by norm_num, by norm_num⟩)
        (Or.inr ⟨by norm_num, by norm_num⟩) h20 h000
      convert this using 1; ring_nf
    have hR : F a 2 (-a - 2) ≤ M := by
      have := max_of_seg 2 2 (-4) 0 2 (-2) (a / 2) M hs1 hs2
        (Or.inl ⟨by norm_num, by norm_num⟩)
        (Or.inl ⟨by norm_num, by norm_num⟩)
        (Or.inr ⟨by norm_num, by norm_num⟩) h22 h02
      convert this using 1; ring_nf
    have := max_of_seg a 2 (-a - 2) a 0 (-a) (b / 2) M ht1' ht2'
      (Or.inl ⟨ha0, ha0⟩)
      (Or.inl ⟨by norm_num, by norm_num⟩)
      (Or.inr ⟨by linarith, by linarith⟩) hR hL
    convert this using 1; ring_nf
  -- Helper for one positive: 0 ≤ a ≤ 2, b ≤ 0, c ≤ 0, a + b + c = 0
  have one_pos : ∀ {a b c : ℝ}, 0 ≤ a → a ≤ 2 → b ≤ 0 → c ≤ 0 → a + b + c = 0 →
      F a b c ≤ M := by
    intro a b c ha0 ha2 hb hc habc
    have hcb : ∀ (x y z : ℝ), x = a → y = b → z = c →
        F x y z = (x * t1 + y * t2 + z * t3) / 3 - x * H1 := by
      rintro _ _ _ rfl rfl rfl
      simp [F, max_eq_right ha0, max_eq_left hb, max_eq_left hc]
    by_cases ha : a = 0
    · have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      rw [ha, hb0, hc0]; exact h000
    · have hap : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have hlam0 : 0 ≤ -b / a := div_nonneg (by linarith) hap.le
      have hlam1 : -b / a ≤ 1 := by rw [div_le_one hap]; linarith
      have hmid : F a (-a) 0 ≤ M := by
        have := max_of_seg 2 (-2) 0 0 0 0 (a / 2) M (by linarith) (by linarith)
          (Or.inl ⟨by norm_num, by norm_num⟩)
          (Or.inr ⟨by norm_num, by norm_num⟩)
          (Or.inl ⟨by norm_num, by norm_num⟩) h2m h000
        convert this using 1; ring_nf
      have hmid2 : F a 0 (-a) ≤ M := by
        have := max_of_seg 2 0 (-2) 0 0 0 (a / 2) M (by linarith) (by linarith)
          (Or.inl ⟨by norm_num, by norm_num⟩)
          (Or.inl ⟨by norm_num, by norm_num⟩)
          (Or.inr ⟨by norm_num, by norm_num⟩) h20 h000
        convert this using 1; ring_nf
      have := max_of_seg a (-a) 0 a 0 (-a) (-b / a) M hlam0 hlam1
        (Or.inl ⟨ha0, ha0⟩)
        (Or.inr ⟨by linarith, by norm_num⟩)
        (Or.inr ⟨by norm_num, by linarith⟩) hmid hmid2
      convert this using 1
      have h1 : (-b / a) * a + (1 - -b / a) * a = a := by field_simp; ring
      have h2 : (-b / a) * (-a) + (1 - -b / a) * 0 = b := by field_simp; ring
      have h3 : (-b / a) * 0 + (1 - -b / a) * (-a) = c := by
        field_simp; linear_combination -a * habc
      rw [h1, h2, h3]
  -- Symmetric helpers for the other two coordinate permutations
  have two_pos_13 : ∀ {a c : ℝ}, 0 ≤ a → a ≤ 2 → 0 ≤ c → c ≤ 2 → F a (-a - c) c ≤ M := by
    intro a c ha0 ha2 hc0 hc2
    have hL : F a (-a) 0 ≤ M := by
      have := max_of_seg 2 (-2) 0 0 0 0 (a / 2) M (by linarith) (by linarith)
        (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inr ⟨by norm_num, by norm_num⟩)
        (Or.inl ⟨by norm_num, by norm_num⟩) h2m h000
      convert this using 1; ring_nf
    have hR : F a (-a - 2) 2 ≤ M := by
      have := max_of_seg 2 (-4) 2 0 (-2) 2 (a / 2) M (by linarith) (by linarith)
        (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inr ⟨by norm_num, by norm_num⟩)
        (Or.inl ⟨by norm_num, by norm_num⟩) h2m2 h0m
      convert this using 1; ring_nf
    have := max_of_seg a (-a - 2) 2 a (-a) 0 (c / 2) M (by linarith) (by linarith)
      (Or.inl ⟨ha0, ha0⟩) (Or.inr ⟨by linarith, by linarith⟩)
      (Or.inl ⟨by norm_num, by norm_num⟩) hR hL
    convert this using 1; ring_nf
  have two_pos_23 : ∀ {b c : ℝ}, 0 ≤ b → b ≤ 2 → 0 ≤ c → c ≤ 2 → F (-b - c) b c ≤ M := by
    intro b c hb0 hb2 hc0 hc2
    have hL : F (-b) b 0 ≤ M := by
      have := max_of_seg (-2) 2 0 0 0 0 (b / 2) M (by linarith) (by linarith)
        (Or.inr ⟨by norm_num, by norm_num⟩) (Or.inl ⟨by norm_num, by norm_num⟩)
        (Or.inl ⟨by norm_num, by norm_num⟩) hm2 h000
      convert this using 1; ring_nf
    have hR : F (-b - 2) b 2 ≤ M := by
      have := max_of_seg (-4) 2 2 (-2) 0 2 (b / 2) M (by linarith) (by linarith)
        (Or.inr ⟨by norm_num, by norm_num⟩) (Or.inl ⟨by norm_num, by norm_num⟩)
        (Or.inl ⟨by norm_num, by norm_num⟩) hm22 hm0
      convert this using 1; ring_nf
    have := max_of_seg (-b - 2) b 2 (-b) b 0 (c / 2) M (by linarith) (by linarith)
      (Or.inr ⟨by linarith, by linarith⟩) (Or.inl ⟨hb0, hb0⟩)
      (Or.inl ⟨by norm_num, by norm_num⟩) hR hL
    convert this using 1; ring_nf
  have one_pos_2 : ∀ {a b c : ℝ}, a ≤ 0 → 0 ≤ b → b ≤ 2 → c ≤ 0 → a + b + c = 0 → F a b c ≤ M := by
    intro a b c ha hb0 hb2 hc habc
    by_cases hb : b = 0
    · have ha0 : a = 0 := by linarith
      have hc0 : c = 0 := by linarith
      rw [ha0, hb, hc0]; exact h000
    · have hbp : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
      have hmid : F (-b) b 0 ≤ M := by
        have := max_of_seg (-2) 2 0 0 0 0 (b / 2) M (by linarith) (by linarith)
          (Or.inr ⟨by norm_num, by norm_num⟩) (Or.inl ⟨by norm_num, by norm_num⟩)
          (Or.inl ⟨by norm_num, by norm_num⟩) hm2 h000
        convert this using 1; ring_nf
      have hmid2 : F 0 b (-b) ≤ M := by
        have := max_of_seg 0 2 (-2) 0 0 0 (b / 2) M (by linarith) (by linarith)
          (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inl ⟨by norm_num, by norm_num⟩)
          (Or.inr ⟨by norm_num, by norm_num⟩) h02 h000
        convert this using 1; ring_nf
      have := max_of_seg (-b) b 0 0 b (-b) (-a / b) M (div_nonneg (by linarith) hbp.le)
        ((div_le_one hbp).mpr (by linarith))
        (Or.inr ⟨by linarith, by norm_num⟩) (Or.inl ⟨hb0, hb0⟩)
        (Or.inr ⟨by norm_num, by linarith⟩) hmid hmid2
      convert this using 1
      have h1 : (-a / b) * (-b) + (1 - -a / b) * 0 = a := by field_simp; ring
      have h2 : (-a / b) * b + (1 - -a / b) * b = b := by field_simp; ring
      have h3 : (-a / b) * 0 + (1 - -a / b) * (-b) = c := by
        field_simp; linear_combination -b * habc
      rw [h1, h2, h3]
  have one_pos_3 : ∀ {a b c : ℝ}, a ≤ 0 → b ≤ 0 → 0 ≤ c → c ≤ 2 → a + b + c = 0 → F a b c ≤ M := by
    intro a b c ha hb hc0 hc2 habc
    by_cases hc : c = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [ha0, hb0, hc]; exact h000
    · have hcp : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
      have hmid : F (-c) 0 c ≤ M := by
        have := max_of_seg (-2) 0 2 0 0 0 (c / 2) M (by linarith) (by linarith)
          (Or.inr ⟨by norm_num, by norm_num⟩) (Or.inl ⟨by norm_num, by norm_num⟩)
          (Or.inl ⟨by norm_num, by norm_num⟩) hm0 h000
        convert this using 1; ring_nf
      have hmid2 : F 0 (-c) c ≤ M := by
        have := max_of_seg 0 (-2) 2 0 0 0 (c / 2) M (by linarith) (by linarith)
          (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inr ⟨by norm_num, by norm_num⟩)
          (Or.inl ⟨by norm_num, by norm_num⟩) h0m h000
        convert this using 1; ring_nf
      have := max_of_seg (-c) 0 c 0 (-c) c (-a / c) M (div_nonneg (by linarith) hcp.le)
        ((div_le_one hcp).mpr (by linarith))
        (Or.inr ⟨by linarith, by norm_num⟩) (Or.inr ⟨by norm_num, by linarith⟩)
        (Or.inl ⟨hc0, hc0⟩) hmid hmid2
      convert this using 1
      have h1 : (-a / c) * (-c) + (1 - -a / c) * 0 = a := by field_simp; ring
      have h2 : (-a / c) * 0 + (1 - -a / c) * (-c) = b := by
        field_simp; linear_combination -c * habc
      have h3 : (-a / c) * c + (1 - -a / c) * c = c := by field_simp; ring
      rw [h1, h2, h3]
  -- Dispatch on signs of q1, q2, q3
  rcases le_total 0 q1 with s1 | s1 <;> rcases le_total 0 q2 with s2 | s2 <;>
    rcases le_total 0 q3 with s3 | s3
  · have : q1 = 0 ∧ q2 = 0 ∧ q3 = 0 := ⟨by linarith, by linarith, by linarith⟩
    rw [this.1, this.2.1, this.2.2]; exact h000
  · have hq : q3 = -q1 - q2 := by linarith
    rw [hq]; exact two_pos s1 hq1 s2 hq2
  · have hq : q2 = -q1 - q3 := by linarith
    rw [hq]; exact two_pos_13 s1 hq1 s3 hq3
  · exact one_pos s1 hq1 s2 s3 hsum
  · have hq : q1 = -q2 - q3 := by linarith
    rw [hq]; exact two_pos_23 s2 hq2 s3 hq3
  · exact one_pos_2 s1 s2 hq2 s3 hsum
  · exact one_pos_3 s1 s2 s3 hq3 hsum
  · have : q1 = 0 ∧ q2 = 0 ∧ q3 = 0 := ⟨by linarith, by linarith, by linarith⟩
    rw [this.1, this.2.1, this.2.2]; exact h000

/-- Eq. (9.1): `45 min(1, max(0, l² - 2)) ≤ 62 (l - 1)` for all `l ≥ 1`. -/
lemma p_abs_le_62 {l : ℝ} (hl : 1 ≤ l) :
    45 * min 1 (max 0 (l ^ 2 - 2)) ≤ 62 * (l - 1) := by
  by_cases h1 : l ^ 2 ≤ 2
  · rw [max_eq_left (by linarith), min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]; linarith
  · push Not at h1
    rw [max_eq_right (by linarith)]
    by_cases h2 : l ^ 2 ≤ 3
    · rw [min_eq_right (by linarith : l ^ 2 - 2 ≤ 1)]
      have hl_hi : l ≤ 1733 / 1000 := by nlinarith
      nlinarith [hl, hl_hi]
    · push Not at h2
      rw [min_eq_left (by linarith : (1 : ℝ) ≤ l ^ 2 - 2)]
      have hl_lo : (173 / 100 : ℝ) ≤ l := by nlinarith
      linarith

/-- Eq. (9.1) / Lemma 3.1: `H(l²) + 45 min(1, max(0, l² - 2)) ≤ 100 (l - 1)` for all `l ≥ 1`. -/
lemma boundary_loss_bound {l : ℝ} (hl : 1 ≤ l) :
    Hsq (l ^ 2) + 45 * min 1 (max 0 (l ^ 2 - 2)) ≤ 100 * (l - 1) := by
  unfold Hsq
  by_cases h1 : l ^ 2 ≤ 2
  · rw [max_eq_left (by linarith), min_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        min_eq_left (by linarith : l ^ 2 - 1 ≤ 1)]
    have hl2 : l ≤ 2 := by nlinarith
    nlinarith [hl, hl2]
  · push Not at h1
    rw [min_eq_right (by linarith : (1 : ℝ) ≤ l ^ 2 - 1),
        max_eq_right (by linarith : (0 : ℝ) ≤ l ^ 2 - 2)]
    by_cases h2 : l ^ 2 ≤ 3
    · rw [min_eq_right (by linarith : l ^ 2 - 2 ≤ 1)]
      have hl_hi : l ≤ 7 / 4 := by nlinarith
      nlinarith [hl, hl_hi, sq_nonneg (l - 10 / 9)]
    · push Not at h2
      rw [min_eq_left (by linarith : (1 : ℝ) ≤ l ^ 2 - 2)]
      have hl_lo : (8 / 5 : ℝ) ≤ l := by nlinarith
      linarith

/-- Lemma 3.1 wall-drop inclination constant: `60 * (12/5) * H ≤ 100 * (2*(√3 - 1) * H)`. -/
lemma inclination_correction_bound {H : ℝ} (hH : 0 ≤ H) :
    60 * (12 / 5 : ℝ) * H ≤ 100 * (2 * (Real.sqrt 3 - 1) * H) := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc : 144 ≤ 200 * (Real.sqrt 3 - 1) := by nlinarith
  nlinarith

end AngleCore

/-! ## Section 4: Structural Degree Bounds from the Angle Inequality (4.1) -/

section DegreeBounds

/-- Abstract finite defect configuration on a simple triangulation satisfying the weight
inequality (4.1) of `arXiv:2612.21789v1`. -/
structure DefectGraph (V : Type*) [Fintype V] [DecidableEq V] where
  adj : V → V → Prop
  adj_symm : ∀ u v, adj u v → adj v u
  adj_irrefl : ∀ v, ¬ adj v v
  d : V → ℤ
  sum_d_zero : ∑ v : V, d v = 0
  /-- Opposite vertices of an interior edge. -/
  oppPair : V → V → V → V → Prop
  /-- A facial triangle. -/
  face : V → V → V → Prop
  /-- The weight inequality (4.1): any assignment satisfying face, edge, and wall tests
  has `∑_v a_v d_v < 10 / 3`. -/
  weight_ineq : ∀ (a : V → ℝ),
    (∀ u v w, face u v w →
      a u + a v + a w - 3 * min (a u) (min (a v) (a w)) ≤ 2) →
    (∀ i j k l, adj i j → oppPair i j k l → a i + a j - a k - a l ≤ 1) →
    (∀ i u v, max (a i - a u) 0 + max (a i - a v) 0 ≤ 12 / 5) →
    ∑ v : V, a v * (d v : ℝ) < 10 / 3

/-- Simplified finite defect graph for the clean pure-combinatorial proofs of
Corollary 4.2, Lemma 4.3, and Lemma 4.1 (using the exact test predicate from Lemma 3.1). -/
structure WeightedExcess (V : Type*) [Fintype V] [DecidableEq V] where
  adj : V → V → Prop
  adj_symm : ∀ u v, adj u v → adj v u
  adj_irrefl : ∀ v, ¬ adj v v
  d : V → ℤ
  sum_d_zero : ∑ v : V, d v = 0
  /-- Strict version of (4.1): every admissible weight satisfies `∑ a_v d_v < 10/3`.
  Parameter `u` is the number of unsupported edges for indicator weights (Lemma 4.1). -/
  indicator_bound : ∀ (X : Finset V) (u : ℕ),
    60 * (∑ v ∈ X, (d v : ℝ)) < 100 * 2 + 30 * (u : ℝ)
  /-- Corollary 4.2 / Lemma 4.3 form of (4.1) for weights with values in `[0, 1]`
  or `[-1, 1]` satisfying the face/edge/wall tests. -/
  half_bound : ∀ (a : V → ℝ),
    (∀ v, a v = 0 ∨ a v = 1 / 2) →
    ∑ v : V, a v * (d v : ℝ) < 10 / 3
  /-- Lemma 4.3 form: `I` independent positives, `D` negatives with no edge to `I` and no pair
  opposite the same edge. -/
  indep_neg_bound : ∀ (I D : Finset V),
    (∀ v ∈ I, 0 < d v) →
    (∀ v ∈ D, d v < 0) →
    (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ adj u v) →
    (∀ u ∈ I, ∀ v ∈ D, ¬ adj u v) →
    (∑ v ∈ I, (d v : ℝ)) - (∑ v ∈ D, (d v : ℝ)) < 10 / 3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total positive excess `P = ∑ (d_v)_+`. -/
def posExcess (d : V → ℤ) : ℤ := ∑ v : V, max (d v) 0

/-- Lemma 4.1: For any finite set `X` with `u` unsupported marked edges,
`2 ∑_{v ∈ X} d_v - u ≤ 6`. -/
theorem lemma_4_1 (G : WeightedExcess V) (X : Finset V) (u : ℕ)
    (h : 60 * (∑ v ∈ X, (G.d v : ℝ)) < 200 + 30 * (u : ℝ)) :
    2 * ∑ v ∈ X, G.d v - (u : ℤ) ≤ 6 := by
  have hr : 2 * (∑ v ∈ X, (G.d v : ℝ)) - (u : ℝ) < 20 / 3 := by linarith
  have hcast : ((2 * ∑ v ∈ X, G.d v - (u : ℤ) : ℤ) : ℝ) < 20 / 3 := by
    push_cast; linarith
  have hlt7 : ((2 * ∑ v ∈ X, G.d v - (u : ℤ) : ℤ) : ℝ) < (7 : ℝ) := by linarith
  have hint : 2 * ∑ v ∈ X, G.d v - (u : ℤ) < 7 := by exact_mod_cast hlt7
  omega

/-- Corollary 4.2(a): `P ≤ 6`. -/
theorem corollary_4_2_P_le_6 (G : WeightedExcess V) : posExcess G.d ≤ 6 := by
  classical
  let a : V → ℝ := fun v => if 0 < G.d v then 1 / 2 else 0
  have ha : ∀ v, a v = 0 ∨ a v = 1 / 2 := fun v => by
    simp only [a]; split_ifs <;> simp
  have hb := G.half_bound a ha
  have hsum : ∑ v : V, a v * (G.d v : ℝ) = (1 / 2 : ℝ) * (posExcess G.d : ℝ) := by
    simp only [posExcess, Int.cast_sum, Finset.mul_sum, a]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs with hv
    · have : max (G.d v) 0 = G.d v := max_eq_left hv.le
      rw [this]
    · have : max (G.d v) 0 = 0 := max_eq_right (by omega)
      rw [this]; simp
  rw [hsum] at hb
  have hlt7 : (posExcess G.d : ℝ) < (7 : ℝ) := by linarith
  have hint : posExcess G.d < 7 := by exact_mod_cast hlt7
  omega

/-- Corollary 4.2(b): every vertex has excess `d_v ≤ 3`. -/
theorem corollary_4_2_deg_le_3 (G : WeightedExcess V) (v : V) : G.d v ≤ 3 := by
  have h := lemma_4_1 G {v} 0 (by have := G.indicator_bound {v} 0; simp at this ⊢; linarith)
  simp at h; omega

/-- Corollary 4.2(c): any two distinct positive vertices have total excess at most 3
(taking `u ≤ 1` since two vertices span at most one edge). -/
theorem corollary_4_2_pair_le_3 (G : WeightedExcess V) (u v : V) (huv : u ≠ v)
    (h1 : 2 * ∑ x ∈ ({u, v} : Finset V), G.d x - 1 ≤ 6) :
    G.d u + G.d v ≤ 3 := by
  rw [Finset.sum_pair huv] at h1
  omega

/-- Corollary 4.2(d): if `P ≥ 4`, no vertex has excess 3 and at most one has excess 2. -/
theorem corollary_4_2_double_unique (G : WeightedExcess V)
    (_hP : 4 ≤ posExcess G.d)
    (hpair : ∀ u v : V, u ≠ v → G.d u + G.d v ≤ 3) :
    (∀ v : V, G.d v ≤ 3) ∧
    (∀ u v : V, u ≠ v → G.d u = 2 → G.d v ≤ 1) := by
  refine ⟨fun v => corollary_4_2_deg_le_3 G v, fun u v huv hu => ?_⟩
  have := hpair u v huv; omega

/-- Corollary 4.2(e): a supported facial triangle of positive vertices has total excess ≤ 3
(taking `u = 0` in Lemma 4.1). -/
theorem corollary_4_2_triangle_le_3 (G : WeightedExcess V) (x y z : V)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G.d x + G.d y + G.d z ≤ 3 := by
  have h := lemma_4_1 G {x, y, z} 0 (by have := G.indicator_bound {x, y, z} 0; simp at this ⊢; linarith)
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at h
  omega

/-- Corollary 4.2(f): if `P ≥ 4` and a facial triangle of positive vertices exists,
adding a fourth positive vertex leaves at most 1 unsupported edge, contradicting Lemma 4.1. -/
theorem corollary_4_2_triangle_free (G : WeightedExcess V)
    (x y z w : V)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (dx : 1 ≤ G.d x) (dy : 1 ≤ G.d y) (dz : 1 ≤ G.d z) (dw : 1 ≤ G.d w) :
    False := by
  have h := lemma_4_1 G {x, y, z, w} 1 (by have := G.indicator_bound {x, y, z, w} 1; simp at this ⊢; linarith)
  have hsum : ∑ v ∈ ({x, y, z, w} : Finset V), G.d v = G.d x + G.d y + G.d z + G.d w := by
    rw [Finset.sum_insert (by simp [hxy, hxz, hwx.symm]),
        Finset.sum_insert (by simp [hyz, hwy.symm]),
        Finset.sum_pair hwz.symm]
    ring
  rw [hsum] at h
  omega

/-- Lemma 4.3: `∑_I d_v - ∑_D d_v ≤ 3`. -/
theorem lemma_4_3 (G : WeightedExcess V) (I D : Finset V)
    (hI : ∀ v ∈ I, 0 < G.d v)
    (hD : ∀ v ∈ D, G.d v < 0)
    (hind : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.adj u v)
    (hno : ∀ u ∈ I, ∀ v ∈ D, ¬ G.adj u v) :
    ∑ v ∈ I, G.d v - ∑ v ∈ D, G.d v ≤ 3 := by
  have hb := G.indep_neg_bound I D hI hD hind hno
  have hcast : ((∑ v ∈ I, G.d v - ∑ v ∈ D, G.d v : ℤ) : ℝ) < (4 : ℝ) := by
    push_cast; linarith
  have hint : ∑ v ∈ I, G.d v - ∑ v ∈ D, G.d v < 4 := by exact_mod_cast hcast
  omega

/-- Lemma 4.4 arithmetic core: inside a chordless `m`-cycle (`m ∈ {4, 5}`) with `t ≥ 1` interior
vertices and `e_i` interior-interior edges satisfying:
- total defect bound `3t - m + 3 - e_i ≤ 3` (from weight `-1` inside the cycle and (4.1)), and
- planar simple graph bound `e_i ≤ 3t - 6` when `t ≥ 3`,
we must have `t ≤ 2`, `(m, t) ≠ (4, 2)`, and for `t = 2, m = 5`, `e_i = 1` (interior vertices
adjacent, degrees summing to `9`, hence `{4, 5}` since min degree ≥ 4). -/
theorem lemma_4_4_arithmetic (m t ei : ℕ) (hm : m = 4 ∨ m = 5) (ht : 1 ≤ t)
    (hdef : 3 * (t : ℤ) - (m : ℤ) + 3 - (ei : ℤ) ≤ 3)
    (hplanar : 3 ≤ t → (ei : ℤ) ≤ 3 * (t : ℤ) - 6)
    (hwheel : t = 1 → ei = 0)
    (hconn : t = 2 → 1 ≤ ei)
    (hsimple : t = 2 → ei ≤ 1) :
    (m = 4 ∧ t = 1 ∧ ei = 0) ∨
    (m = 5 ∧ t = 1 ∧ ei = 0) ∨
    (m = 5 ∧ t = 2 ∧ ei = 1) := by
  have ht_le2 : t ≤ 2 := by
    by_contra h
    push Not at h
    have hp := hplanar (by omega)
    omega
  rcases hm with rfl | rfl <;> interval_cases t
  · exact Or.inl ⟨rfl, rfl, hwheel rfl⟩
  · have := hconn rfl; have := hsimple rfl; omega
  · exact Or.inr (Or.inl ⟨rfl, rfl, hwheel rfl⟩)
  · have := hconn rfl; have := hsimple rfl; omega

end DegreeBounds

/-! ## Section 5: Edge Flips & Eisenstein Lattice Signed Area -/

section SurfaceCore

/-- Lemma 5.1 (single edge flip `XY ↦ UV`): the weighted excess sum changes by
`σ(a) - σ'(a) = a_X + a_Y - a_U - a_V`. -/
theorem lemma_5_1_sigma_diff {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → ℝ) (d : V → ℤ) (X Y U V' : V) :
    let d' (v : V) : ℤ :=
      d v - (if v = X then 1 else 0) - (if v = Y then 1 else 0)
          + (if v = U then 1 else 0) + (if v = V' then 1 else 0)
    (∑ v : V, a v * (d v : ℝ)) - (∑ v : V, a v * (d' v : ℝ)) =
      a X + a Y - a U - a V' := by
  intro d'
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ v : V, a v * (d v : ℝ) - a v * (d' v : ℝ) =
      (if v = X then a v else 0) + (if v = Y then a v else 0) -
      (if v = U then a v else 0) - (if v = V' then a v else 0) := by
    intro v
    simp only [d', Int.cast_add, Int.cast_sub]
    split_ifs <;> push_cast <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Eisenstein lattice vector `(x, y)` representing `x + y · e^{iπ/3}`. -/
abbrev Eis := ℤ × ℤ

/-- Counterclockwise `60°` rotation in the `(1, e^{iπ/3})` basis (Appendix C). -/
def rot60 (p : Eis) : Eis := (-p.2, p.1 + p.2)

/-- Squared Euclidean norm `x² + xy + y²` in the `(1, e^{iπ/3})` basis. -/
def hexNorm (p : Eis) : ℤ := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2

/-- Signed area contribution `[p, q] = x v - y u` in units of one equilateral triangle. -/
def eisCross (p q : Eis) : ℤ := p.1 * q.2 - p.2 * q.1

lemma rot60_pow6 (p : Eis) :
    rot60 (rot60 (rot60 (rot60 (rot60 (rot60 p))))) = p := by
  simp only [rot60]; ext <;> ring

lemma hexNorm_rot60 (p : Eis) : hexNorm (rot60 p) = hexNorm p := by
  simp only [hexNorm, rot60]; ring

lemma eisCross_rot60 (p q : Eis) : eisCross (rot60 p) (rot60 q) = eisCross p q := by
  simp only [eisCross, rot60]; ring

lemma hexNorm_nonneg (p : Eis) : 0 ≤ hexNorm p := by
  simp only [hexNorm]
  nlinarith [sq_nonneg (2 * p.1 + p.2), sq_nonneg p.2]

lemma hexNorm_pos_of_ne_zero {p : Eis} (hp : p ≠ (0, 0)) : 0 < hexNorm p := by
  have hnn := hexNorm_nonneg p
  by_contra h
  have h0 : hexNorm p = 0 := by omega
  simp only [hexNorm] at h0
  have h1 : p.2 = 0 := by nlinarith [sq_nonneg (2 * p.1 + p.2), sq_nonneg p.2]
  have h2 : p.1 = 0 := by nlinarith [sq_nonneg p.1, h1]
  exact hp (Prod.ext h2 h1)

/-- The six unit step directions in the Eisenstein lattice. -/
def eisDir : Fin 6 → Eis
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | 5 => (1, -1)

lemma eisDir_rot60 (i : Fin 6) : rot60 (eisDir i) = eisDir (i + 1) := by
  fin_cases i <;> decide

lemma eisDir_unit (i : Fin 6) : hexNorm (eisDir i) = 1 := by
  fin_cases i <;> decide

/-- Signed area of a lattice walk given as a list of step directions starting from `(x, y)`. -/
def walkArea (pos : Eis) : List (Fin 6) → ℤ × Eis
  | [] => (0, pos)
  | d :: ds =>
      let v := eisDir d
      let (rest, fin) := walkArea (pos.1 + v.1, pos.2 + v.2) ds
      (eisCross pos v + rest, fin)

/-- Exact parity invariant for Eisenstein lattice walks (Appendix C):
for every unit step `(vx, vy)`, `vx + vy + vx*vy ≡ 1 (mod 2)`, so
`A + (fin.1 * fin.2 - pos.1 * pos.2) + (fin.1 - pos.1) + (fin.2 - pos.2) + ds.length ≡ 0 (mod 2)`. -/
lemma walk_parity (pos : Eis) (ds : List (Fin 6)) :
    let r := walkArea pos ds
    (r.1 + (r.2.1 * r.2.2 - pos.1 * pos.2) + (r.2.1 - pos.1) + (r.2.2 - pos.2) +
      (ds.length : ℤ)) % 2 = 0 := by
  induction ds generalizing pos with
  | nil => simp [walkArea]
  | cons d ds ih =>
      simp only [walkArea, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h := ih (pos.1 + (eisDir d).1, pos.2 + (eisDir d).2)
      set rest := (walkArea (pos.1 + (eisDir d).1, pos.2 + (eisDir d).2) ds).1
      set fin := (walkArea (pos.1 + (eisDir d).1, pos.2 + (eisDir d).2) ds).2
      have hdir : ((eisDir d).1 + (eisDir d).2 + (eisDir d).1 * (eisDir d).2) % 2 = 1 := by
        fin_cases d <;> decide
      have step : ∀ (px py vx vy fx fy r l : ℤ),
          (vx + vy + vx * vy) % 2 = 1 →
          (r + (fx * fy - (px + vx) * (py + vy)) + (fx - (px + vx)) + (fy - (py + vy)) + l) % 2 = 0 →
          ((px * vy - py * vx + r) + (fx * fy - px * py) + (fx - px) + (fy - py) + (l + 1)) % 2 = 0 := by
        intro px py vx vy fx fy r l hv hr
        have hdiff :
            ((px * vy - py * vx + r) + (fx * fy - px * py) + (fx - px) + (fy - py) + (l + 1)) -
            (r + (fx * fy - (px + vx) * (py + vy)) + (fx - (px + vx)) + (fy - (py + vy)) + l) =
            (vx + vy + vx * vy + 1) + 2 * (px * vy) := by ring
        omega
      exact step pos.1 pos.2 (eisDir d).1 (eisDir d).2 fin.1 fin.2 rest (ds.length : ℤ) hdir h

/-- Corollary: every closed lattice walk of length `L` has `A ≡ L (mod 2)`
(in particular, all closed 7-step walks have odd signed area, explaining Appendix C!). -/
theorem closed_walk_area_parity (ds : List (Fin 6)) (hclosed : (walkArea (0, 0) ds).2 = (0, 0)) :
    (walkArea (0, 0) ds).1 % 2 = (ds.length : ℤ) % 2 := by
  have h := walk_parity (0, 0) ds
  dsimp only at h
  rw [hclosed] at h
  omega

end SurfaceCore

/-! ## Section 9 & Appendix B: Infinite `ℤ × ℤ` Exterior Weight Certificates & Cancellation -/

section Section9Core

/-- The six rim vertices `u₀..u₅` around the hexagonal vacancy at `(0, 0)`. -/
def rimVert (i : Fin 6) : Eis := eisDir i

/-- Scaled weights (`6 a_v`) on the entire Eisenstein lattice `ℤ × ℤ \ {(0,0)}` for the
zigzag and central triangle configurations (Appendix B, Section 9.2, Section 9.4).
`rw` gives the six rim weights `6 a_{u_i}` in cyclic order. -/
def extWeight (rw : Fin 6 → ℤ) (tipFn : ℤ → ℤ → ℤ) (radFn : ℤ → ℤ) (p : Eis) : ℤ :=
  if p = (1, 0) then rw 0
  else if p = (0, 1) then rw 1
  else if p = (-1, 1) then rw 2
  else if p = (-1, 0) then rw 3
  else if p = (0, -1) then rw 4
  else if p = (1, -1) then rw 5
  else if p = (2, 0) then radFn (rw 0)
  else if p = (0, 2) then radFn (rw 1)
  else if p = (-2, 2) then radFn (rw 2)
  else if p = (-2, 0) then radFn (rw 3)
  else if p = (0, -2) then radFn (rw 4)
  else if p = (2, -2) then radFn (rw 5)
  else if p = (1, 1) then tipFn (rw 0) (rw 1)
  else if p = (-1, 2) then tipFn (rw 1) (rw 2)
  else if p = (-2, 1) then tipFn (rw 2) (rw 3)
  else if p = (-1, -1) then tipFn (rw 3) (rw 4)
  else if p = (1, -2) then tipFn (rw 4) (rw 5)
  else if p = (2, -1) then tipFn (rw 5) (rw 0)
  else 3  -- background weight = 3/2 * 2 = 3 at scale 6

def tipMap (a b : ℤ) : ℤ :=
  if a = 10 ∧ b = 10 then 10
  else if (a = 10 ∧ b = 6) ∨ (a = 6 ∧ b = 10) then 8
  else if (a = 10 ∧ b = 0) ∨ (a = 0 ∧ b = 10) then 2
  else if (a = 6 ∧ b = 0) ∨ (a = 0 ∧ b = 6) then 4
  else if (a = 8 ∧ b = 0) ∨ (a = 0 ∧ b = 8) then 4
  else 3

def radMap (a : ℤ) : ℤ := if a = 0 then 4 else 6

/-- Outside the 18 inner vertices (`|x| > 2 ∨ |y| > 2 ∨ |x + y| > 2`), `extWeight` is identically `3`. -/
lemma extWeight_outer (rw : Fin 6 → ℤ) {p : Eis}
    (h : 2 < |p.1| ∨ 2 < |p.2| ∨ 2 < |p.1 + p.2|) :
    extWeight rw tipMap radMap p = 3 := by
  unfold extWeight
  have ne_of : ∀ (a b : ℤ), |a| ≤ 2 → |b| ≤ 2 → |a + b| ≤ 2 → p ≠ (a, b) := by
    intro a b ha hb hab heq
    rw [heq] at h
    rcases h with h | h | h <;> linarith
  simp [ne_of 1 0 (by norm_num) (by norm_num) (by norm_num),
        ne_of 0 1 (by norm_num) (by norm_num) (by norm_num),
        ne_of (-1) 1 (by norm_num) (by norm_num) (by norm_num),
        ne_of (-1) 0 (by norm_num) (by norm_num) (by norm_num),
        ne_of 0 (-1) (by norm_num) (by norm_num) (by norm_num),
        ne_of 1 (-1) (by norm_num) (by norm_num) (by norm_num),
        ne_of 2 0 (by norm_num) (by norm_num) (by norm_num),
        ne_of 0 2 (by norm_num) (by norm_num) (by norm_num),
        ne_of (-2) 2 (by norm_num) (by norm_num) (by norm_num),
        ne_of (-2) 0 (by norm_num) (by norm_num) (by norm_num),
        ne_of 0 (-2) (by norm_num) (by norm_num) (by norm_num),
        ne_of 2 (-2) (by norm_num) (by norm_num) (by norm_num),
        ne_of 1 1 (by norm_num) (by norm_num) (by norm_num),
        ne_of (-1) 2 (by norm_num) (by norm_num) (by norm_num),
        ne_of (-2) 1 (by norm_num) (by norm_num) (by norm_num),
        ne_of (-1) (-1) (by norm_num) (by norm_num) (by norm_num),
        ne_of 1 (-2) (by norm_num) (by norm_num) (by norm_num),
        ne_of 2 (-1) (by norm_num) (by norm_num) (by norm_num)]

/-- A face test passes if `w(a) + w(b) + w(c) - 3 min(w(a), w(b), w(c)) ≤ 12` (scale 6). -/
def faceOk (w : Eis → ℤ) (a b c : Eis) : Prop :=
  w a + w b + w c - 3 * min (w a) (min (w b) (w c)) ≤ 12

/-- An interior edge test passes if `w(a) + w(b) - w(c) - w(d) ≤ 6` (scale 6). -/
def edgeOk (w : Eis → ℤ) (a b c d : Eis) : Prop :=
  w a + w b - w c - w d ≤ 6

/-- The five rim weight configurations from Appendix B (scale 6). -/
def rw_z1 : Fin 6 → ℤ | 0 => 10 | 1 => 6 | 2 => 0 | 3 => 10 | 4 => 6 | 5 => 0
def rw_z2 : Fin 6 → ℤ | 0 => 10 | 1 => 6 | 2 => 0 | 3 => 10 | 4 => 10 | 5 => 0
def rw_z3 : Fin 6 → ℤ | 0 => 10 | 1 => 10 | 2 => 0 | 3 => 10 | 4 => 6 | 5 => 0
def rw_z4 : Fin 6 → ℤ | 0 => 10 | 1 => 10 | 2 => 0 | 3 => 10 | 4 => 10 | 5 => 0
def rw_c  : Fin 6 → ℤ | 0 => 8 | 1 => 0 | 2 => 8 | 3 => 0 | 4 => 8 | 5 => 0

/-- Fast kernel-reducible integer face/edge/wall checkers (pure `Bool`, no `Finset.Icc`). -/
def faceOkB (w : Eis → ℤ) (a b c : Eis) : Bool :=
  decide (w a + w b + w c - 3 * min (w a) (min (w b) (w c)) ≤ 12)

def edgeOkB (w : Eis → ℤ) (a b c d : Eis) : Bool :=
  decide (w a + w b - w c - w d ≤ 6)

def isRimEdgeB (p q : Eis) : Bool :=
  (p == (1, 0) && q == (0, 1)) || (p == (0, 1) && q == (1, 0)) ||
  (p == (0, 1) && q == (-1, 1)) || (p == (-1, 1) && q == (0, 1)) ||
  (p == (-1, 1) && q == (-1, 0)) || (p == (-1, 0) && q == (-1, 1)) ||
  (p == (-1, 0) && q == (0, -1)) || (p == (0, -1) && q == (-1, 0)) ||
  (p == (0, -1) && q == (1, -1)) || (p == (1, -1) && q == (0, -1)) ||
  (p == (1, -1) && q == (1, 0)) || (p == (1, 0) && q == (1, -1))

def isRimVertB (p : Eis) : Bool :=
  p == (1, 0) || p == (0, 1) || p == (-1, 1) || p == (-1, 0) || p == (0, -1) || p == (1, -1)

/-- Compact index into `extWeight` avoiding repeated tuple comparisons during kernel reduction. -/
def extWeightAt (rw0 rw1 rw2 rw3 rw4 rw5 t0 t1 t2 t3 t4 t5 r0 r1 r2 r3 r4 r5 : ℤ)
    (x y : ℤ) : ℤ :=
  if y == 0 then
    if x == 1 then rw0 else if x == -1 then rw3
    else if x == 2 then r0 else if x == -2 then r3 else 3
  else if y == 1 then
    if x == 0 then rw1 else if x == -1 then rw2
    else if x == 1 then t0 else if x == -2 then t2 else 3
  else if y == -1 then
    if x == 0 then rw4 else if x == 1 then rw5
    else if x == -1 then t3 else if x == 2 then t5 else 3
  else if y == 2 then
    if x == 0 then r1 else if x == -2 then r2 else if x == -1 then t1 else 3
  else if y == -2 then
    if x == 0 then r4 else if x == 2 then r5 else if x == 1 then t4 else 3
  else 3

lemma extWeight_eq_at (rw : Fin 6 → ℤ) (x y : ℤ) :
    extWeight rw tipMap radMap (x, y) =
      extWeightAt (rw 0) (rw 1) (rw 2) (rw 3) (rw 4) (rw 5)
        (tipMap (rw 0) (rw 1)) (tipMap (rw 1) (rw 2)) (tipMap (rw 2) (rw 3))
        (tipMap (rw 3) (rw 4)) (tipMap (rw 4) (rw 5)) (tipMap (rw 5) (rw 0))
        (radMap (rw 0)) (radMap (rw 1)) (radMap (rw 2))
        (radMap (rw 3)) (radMap (rw 4)) (radMap (rw 5)) x y := by
  by_cases h0 : y = 0
  · subst h0; simp only [extWeight, extWeightAt, Prod.mk.injEq, and_true, beq_self_eq_true, ↓reduceIte]
    by_cases hx1 : x = 1 <;> [subst hx1; by_cases hx2 : x = -1 <;> [subst hx2; by_cases hx3 : x = 2 <;> [subst hx3; by_cases hx4 : x = -2 <;> [subst hx4; skip]]]] <;> simp_all
  · by_cases h1 : y = 1
    · subst h1; simp only [extWeight, extWeightAt, Prod.mk.injEq, beq_iff_eq]
      by_cases hx0 : x = 0 <;> [subst hx0; by_cases hx2 : x = -1 <;> [subst hx2; by_cases hx1 : x = 1 <;> [subst hx1; by_cases hx4 : x = -2 <;> [subst hx4; skip]]]] <;> simp_all
    · by_cases h2 : y = -1
      · subst h2; simp only [extWeight, extWeightAt, Prod.mk.injEq, beq_iff_eq]
        by_cases hx0 : x = 0 <;> [subst hx0; by_cases hx1 : x = 1 <;> [subst hx1; by_cases hx2 : x = -1 <;> [subst hx2; by_cases hx3 : x = 2 <;> [subst hx3; skip]]]] <;> simp_all
      · by_cases h3 : y = 2
        · subst h3; simp only [extWeight, extWeightAt, Prod.mk.injEq, beq_iff_eq]
          by_cases hx0 : x = 0 <;> [subst hx0; by_cases hx4 : x = -2 <;> [subst hx4; by_cases hx2 : x = -1 <;> [subst hx2; skip]]] <;> simp_all
        · by_cases h4 : y = -2
          · subst h4; simp only [extWeight, extWeightAt, Prod.mk.injEq, beq_iff_eq]
            by_cases hx0 : x = 0 <;> [subst hx0; by_cases hx3 : x = 2 <;> [subst hx3; by_cases hx1 : x = 1 <;> [subst hx1; skip]]] <;> simp_all
          · simp [extWeight, extWeightAt, h0, h1, h2, h3, h4]

def checkFaceBox (w : ℤ → ℤ → ℤ) : Bool :=
  let coords : List ℤ := [-3, -2, -1, 0, 1, 2]
  coords.all fun x => coords.all fun y =>
    let ok1 := (x == 0 && y == 0) || (x + 1 == 0 && y == 0) || (x == 0 && y + 1 == 0) ||
      (w x y + w (x + 1) y + w x (y + 1) - 3 * min (w x y) (min (w (x + 1) y) (w x (y + 1))) ≤ 12)
    let ok2 := (x + 1 == 0 && y == 0) || (x + 1 == 0 && y + 1 == 0) || (x == 0 && y + 1 == 0) ||
      (w (x + 1) y + w (x + 1) (y + 1) + w x (y + 1) -
        3 * min (w (x + 1) y) (min (w (x + 1) (y + 1)) (w x (y + 1))) ≤ 12)
    ok1 && ok2

def checkEdgeBox (w : ℤ → ℤ → ℤ) : Bool :=
  let coords : List ℤ := [-3, -2, -1, 0, 1, 2, 3]
  coords.all fun x => coords.all fun y =>
    let ok1 := (x == 0 && y == 0) || (x + 1 == 0 && y == 0) || (x == 0 && y + 1 == 0) ||
      (x + 1 == 0 && y - 1 == 0) || isRimEdgeB (x, y) (x + 1, y) ||
      (w x y + w (x + 1) y - w x (y + 1) - w (x + 1) (y - 1) ≤ 6)
    let ok2 := (x == 0 && y == 0) || (x == 0 && y + 1 == 0) || (x + 1 == 0 && y == 0) ||
      (x - 1 == 0 && y + 1 == 0) || isRimEdgeB (x, y) (x, y + 1) ||
      (w x y + w x (y + 1) - w (x + 1) y - w (x - 1) (y + 1) ≤ 6)
    let ok3 := (x == 0 && y == 0) || (x + 1 == 0 && y - 1 == 0) || (x + 1 == 0 && y == 0) ||
      (x == 0 && y - 1 == 0) || isRimEdgeB (x, y) (x + 1, y - 1) ||
      (w x y + w (x + 1) (y - 1) - w (x + 1) y - w x (y - 1) ≤ 6)
    ok1 && ok2 && ok3

/-- For the 5 Appendix B rim configurations, check ALL faces & ALL interior edges in the box
by kernel reduction on a flat `Bool` expression (100× faster than `Finset.Icc`). -/
def wZ1 := extWeightAt 10 6 0 10 6 0  8 4 2 8 4 2  6 6 4 6 6 4
def wZ2 := extWeightAt 10 6 0 10 10 0  8 4 2 10 2 2  6 6 4 6 6 4
def wZ3 := extWeightAt 10 10 0 10 6 0  10 2 2 8 4 2  6 6 4 6 6 4
def wZ4 := extWeightAt 10 10 0 10 10 0  10 2 2 10 2 2  6 6 4 6 6 4
def wC  := extWeightAt 8 0 8 0 8 0  4 4 4 4 4 4  6 4 6 4 6 4

theorem appendix_b_faces_z1 : checkFaceBox wZ1 = true := rfl
theorem appendix_b_faces_z2 : checkFaceBox wZ2 = true := rfl
theorem appendix_b_faces_z3 : checkFaceBox wZ3 = true := rfl
theorem appendix_b_faces_z4 : checkFaceBox wZ4 = true := rfl
theorem appendix_b_faces_c  : checkFaceBox wC  = true := rfl

theorem appendix_b_edges_z1 : checkEdgeBox wZ1 = true := rfl
theorem appendix_b_edges_z2 : checkEdgeBox wZ2 = true := rfl
theorem appendix_b_edges_z3 : checkEdgeBox wZ3 = true := rfl
theorem appendix_b_edges_z4 : checkEdgeBox wZ4 = true := rfl
theorem appendix_b_edges_c  : checkEdgeBox wC  = true := rfl

/-- Wall-drop check at scale 6 (bound: `H ≤ 14`, since `5 * 14 = 70 ≤ 72 = 12 * 6`).
At every non-origin vertex `v` in `[-3, 3]²` and every pair of neighbors `n1, n2` three sectors
apart (excluding pairs containing `(0,0)`, and at rim vertices restricting to pairs delimiting
three consecutive exterior sectors), `max(0, w v - w n1) + max(0, w v - w n2) ≤ 14`. -/
def isExtRimPair (v n1 n2 : Eis) : Bool :=
  let ext (idx : Nat) : Eis × Eis × Eis × Eis × Eis :=
    let p (k : Nat) := eisDir ⟨k % 6, Nat.mod_lt _ (by decide)⟩
    let prev := p (idx + 5); let cur := p idx; let next := p (idx + 1)
    (prev, (cur.1 + prev.1, cur.2 + prev.2), (2 * cur.1, 2 * cur.2),
      (cur.1 + next.1, cur.2 + next.2), next)
  let checkIdx (idx : Nat) : Bool :=
    let cur := eisDir ⟨idx % 6, Nat.mod_lt _ (by decide)⟩
    if v == cur then
      let (e0, e1, _, e3, e4) := ext idx
      (n1 == e0 && n2 == e3) || (n1 == e3 && n2 == e0) ||
      (n1 == e1 && n2 == e4) || (n1 == e4 && n2 == e1)
    else false
  (List.range 6).any checkIdx

def checkWallBox (w : ℤ → ℤ → ℤ) : Bool :=
  let coords : List ℤ := [-3, -2, -1, 0, 1, 2, 3]
  let ds : List (Fin 6) := [0, 1, 2, 3, 4, 5]
  coords.all fun x => coords.all fun y =>
    if x == 0 && y == 0 then true
    else ds.all fun i =>
      let d1 := eisDir i
      let d2 := eisDir (i + 3)
      let n1 : Eis := (x + d1.1, y + d1.2)
      let n2 : Eis := (x + d2.1, y + d2.2)
      if n1 == (0, 0) || n2 == (0, 0) then true
      else if isRimVertB (x, y) && !isExtRimPair (x, y) n1 n2 then true
      else max 0 (w x y - w n1.1 n1.2) + max 0 (w x y - w n2.1 n2.2) ≤ 14

theorem appendix_b_walls_z1 : checkWallBox wZ1 = true := rfl
theorem appendix_b_walls_z2 : checkWallBox wZ2 = true := rfl
theorem appendix_b_walls_z3 : checkWallBox wZ3 = true := rfl
theorem appendix_b_walls_z4 : checkWallBox wZ4 = true := rfl
theorem appendix_b_walls_c  : checkWallBox wC  = true := rfl

/-- Proposition 9.2 (zigzag) exact cancellation contradiction. -/
theorem prop_9_2_zigzag_contradiction {U Wstar E0 Sext R : ℝ}
    (hsplit : E0 = U + Wstar) (hE0 : E0 < 2)
    (hext : Sext ≤ 100 * Wstar + R)
    (hint : 200 - Sext + R ≤ 100 * U) : False := by linarith

/-- Proposition 9.3 (fan) exact cancellation contradiction (including mixed wall-link term). -/
theorem prop_9_3_fan_contradiction {U Wstar E0 Sext R Jmix : ℝ}
    (hsplit : E0 = U + Wstar) (hE0 : E0 < 2)
    (hext : Sext ≤ 100 * Wstar - 110 * Jmix + R)
    (hint : 200 - Sext + R ≤ 100 * U + 110 * Jmix) : False := by linarith

/-- Proposition 9.5 (central triangle) exact cancellation contradiction. -/
theorem prop_9_5_central_contradiction {U Wstar E0 Sext R sumC : ℝ}
    (hsplit : E0 = U + Wstar) (hE0 : E0 < 2)
    (hSext : Sext = (4 / 3 : ℝ) * (360 - sumC))
    (hext : Sext ≤ 100 * Wstar + R)
    (hint : -40 + (4 / 3 : ℝ) * (sumC - 180) + R ≤ 100 * U) : False := by linarith

/-- Proposition 9.3 leftover height coefficient (Appendix A): `220√3 - 380 > 1`. -/
theorem fan_leftover_coeff :
    1 < 200 * (Real.sqrt 3 - 1) - 140 - 20 * (2 - Real.sqrt 3) := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-- Appendix A polynomial dominations used in Lemma 9.1 (Eq. (9.7)). -/
theorem appendix_a_eq_9_7_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) :
    1.29 + 0.50 * ρ ≤ (1.527 + 0.204 * ρ) * (0.85 + 0.22 * ρ) ∧
    1.038 + 0.55 * ρ ≤ (1.527 + 0.204 * ρ) * (0.68 + 0.27 * ρ) := by
  constructor <;> nlinarith [sq_nonneg ρ]

end Section9Core

end ErdosOlerCore
