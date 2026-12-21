import WallCorrection

/-! Section 2. Boundary-link geometry, the wall height bound and the
surplus identity. Face areas are in units of √3/4, while the container
area A and the trapezoidal cuts use ordinary Euclidean area. -/

namespace ErdosOlerCore

/-- Equation (2.2). Here g is projected length and z is absolute rise. -/
theorem wall_link_eq_2_2 {d g z : ℝ} (hd : 1 ≤ d) (hg : 0 ≤ g)
    (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) (pyth : d ^ 2 = g ^ 2 + z ^ 2) :
    Real.sqrt 3 / 2 ≤ Real.sqrt (1 - z ^ 2) ∧ Real.sqrt (1 - z ^ 2) ≤ g ∧
    d - g ≤ 1 - Real.sqrt (1 - z ^ 2) ∧
    1 - Real.sqrt (1 - z ^ 2) ≤ (2 - Real.sqrt 3) * z := by
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 := Real.sqrt_nonneg 3
  have hh := Real.sq_sqrt (show 0 ≤ 1 - z ^ 2 by nlinarith)
  have hn := Real.sqrt_nonneg (1 - z ^ 2)
  have lo : Real.sqrt 3 / 2 ≤ Real.sqrt (1 - z ^ 2) := by nlinarith
  have hi : Real.sqrt (1 - z ^ 2) ≤ g := by nlinarith
  refine ⟨lo, hi, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < d + g by linarith)
    calc
      (d - g) * (d + g) = (1 - Real.sqrt (1 - z ^ 2)) * (1 + Real.sqrt (1 - z ^ 2)) := by
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
  · apply le_of_mul_le_mul_right _ (show 0 < 1 + Real.sqrt (1 - z ^ 2) by linarith)
    calc
      (1 - Real.sqrt (1 - z ^ 2)) * (1 + Real.sqrt (1 - z ^ 2)) = z ^ 2 := by nlinarith
      _ ≤ (2 - Real.sqrt 3) * z * (1 + Real.sqrt 3 / 2) := by
        nlinarith [congrArg (fun x : ℝ => x * z) hr]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (by nlinarith) hz)

/-- Ordinary area of the trapezoid between one link and its supporting line. -/
noncomputable def wallTrapezoid (u v g : ℝ) : ℝ := g * (u + v) / 2

/-- Contribution to twice the decrease of the Oler functional. -/
noncomputable def wallCost (u v g d : ℝ) : ℝ :=
  4 * wallTrapezoid u v g / Real.sqrt 3 - (d - g)

theorem wall_cost_lower {u v g d : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 2)) (hd : 1 ≤ d) (hg : 0 ≤ g)
    (pyth : d ^ 2 = g ^ 2 + (v - u) ^ 2) :
    (Real.sqrt 3 - 1) * (u + v) ≤ wallCost u v g d := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hv0, hv1⟩ := hv
  have hz : |v - u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := wall_link_eq_2_2 hd hg (abs_nonneg _) hz (by rw [sq_abs]; exact pyth)
  have ha : u + v ≤ 4 * wallTrapezoid u v g / Real.sqrt 3 := by
    rw [le_div_iff₀ (by positivity)]
    unfold wallTrapezoid
    nlinarith [mul_le_mul_of_nonneg_right (h.1.trans h.2.1) (add_nonneg hu0 hv0)]
  have hc : 0 ≤ 2 - Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hb := (h.2.2.1.trans h.2.2.2).trans (mul_le_mul_of_nonneg_left
    (show |v - u| ≤ u + v from abs_le.mpr ⟨by linarith, by linarith⟩) hc)
  unfold wallCost
  linarith

noncomputable def wallBudget {W : Type*} [Fintype W] (s : Equiv.Perm W)
    (u g d : W → ℝ) : ℝ := ∑ i, wallCost (u i) (u (s i)) (g i) (d i)

/-- Sum the individual link estimates around the boundary. -/
theorem wall_budget_lower {W : Type*} [Fintype W] (s : Equiv.Perm W) (u g d : W → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) (1 / 2)) (hg : ∀ i, 0 ≤ g i) (hd : ∀ i, 1 ≤ d i)
    (pyth : ∀ i, d i ^ 2 = g i ^ 2 + (u (s i) - u i) ^ 2) :
    2 * (Real.sqrt 3 - 1) * (∑ i, u i) ≤ wallBudget s u g d := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    wall_cost_lower (hu i) (hu (s i)) (hd i) (hg i) (pyth i))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp s u] at h
  unfold wallBudget
  linarith

/-- The surplus 2Φ − 2n of a container of area A and perimeter P. -/
noncomputable def containerSurplus (A P : ℝ) (n : ℕ) : ℝ :=
  4 * A / Real.sqrt 3 + P + 2 - 2 * n

/-- Equation (2.3) from Euler and the edge occurrence count. -/
theorem disk_face_count {n e f b : ℕ} (euler : n + f = e + 1) (sides : 3 * f + b = 2 * e) :
    (f : ℝ) + b + 2 = 2 * n := by
  exact_mod_cast (show f + b + 2 = 2 * n by omega)

/-- Equation (2.5) from the partition into physical faces and wall trapezoids,
the side projections, Euler's formula and the edge occurrence count. -/
theorem wall_eq_2_5 {W F : Type*} [Fintype W] [Fintype F]
    (s : Equiv.Perm W) (u g d : W → ℝ) (area : F → ℝ) (A P : ℝ) (n e : ℕ)
    (partition : (∑ f, area f) * Real.sqrt 3 / 4 +
      (∑ i, wallTrapezoid (u i) (u (s i)) (g i)) = A)
    (perimeter : ∑ i, g i = P)
    (euler : n + Fintype.card F = e + 1)
    (sides : 3 * Fintype.card F + Fintype.card W = 2 * e) :
    (∑ f, (area f - 1)) + (∑ i, (d i - 1)) + wallBudget s u g d =
      containerSurplus A P n := by
  have hf := disk_face_count euler sides
  have ha : (∑ f, area f) + 4 * (∑ i, wallTrapezoid (u i) (u (s i)) (g i)) /
      Real.sqrt 3 = 4 * A / Real.sqrt 3 := by
    rw [← partition]
    have hr : 0 < Real.sqrt 3 := by positivity
    field_simp
  unfold wallBudget wallCost containerSurplus
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← Finset.sum_div, ← Finset.mul_sum]
  linarith

/-- Signed inclination of a link in degrees from its height change and length. -/
noncomputable def wallAngle (u v d : ℝ) : ℝ :=
  Real.arcsin ((v - u) / d) * 180 / Real.pi

theorem wall_angle_spec {u v d : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 2)) (hd : 1 ≤ d) :
    |wallAngle u v d| ≤ 30 ∧
    v - u = d * Real.sin (wallAngle u v d * Real.pi / 180) := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hv0, hv1⟩ := hv
  have hd0 : 0 < d := by linarith
  have hp := Real.pi_pos
  have h1 : -(1 / 2) ≤ (v - u) / d := (le_div_iff₀ hd0).mpr (by linarith)
  have h2 : (v - u) / d ≤ 1 / 2 := (div_le_iff₀ hd0).mpr (by linarith)
  have hs : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith) (by linarith)
  unfold wallAngle
  constructor
  · have hlo := Real.arcsin_le_arcsin h1
    have hhi := Real.arcsin_le_arcsin h2
    rw [Real.arcsin_neg, hs] at hlo
    rw [hs] at hhi
    exact abs_le.mpr ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩
  · rw [div_mul_cancel₀ _ hp.ne', mul_div_cancel_right₀ _ (by norm_num : (180 : ℝ) ≠ 0),
      Real.sin_arcsin (by linarith) (by linarith)]
    field_simp

/-- The three nonnegative terms of (2.5), given lower bounds on face area
and link length. -/
theorem wall_surplus_nonneg {W F : Type*} [Fintype W] [Fintype F]
    (s : Equiv.Perm W) (u g d : W → ℝ) (area : F → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) (1 / 2)) (hg : ∀ i, 0 ≤ g i) (hd : ∀ i, 1 ≤ d i)
    (pyth : ∀ i, d i ^ 2 = g i ^ 2 + (u (s i) - u i) ^ 2)
    (ha : ∀ f, 1 ≤ area f) :
    0 ≤ (∑ f, (area f - 1)) ∧ 0 ≤ (∑ i, (d i - 1)) ∧ 0 ≤ wallBudget s u g d := by
  have hr : 0 ≤ Real.sqrt 3 - 1 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  exact ⟨Finset.sum_nonneg fun f _ => sub_nonneg.mpr (ha f),
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hd i),
    (mul_nonneg (mul_nonneg (by norm_num) hr) (Finset.sum_nonneg fun i _ => (hu i).1)).trans
      (wall_budget_lower s u g d hu hg hd pyth)⟩

/-- Apply (3.4) with the actual link inclinations and the container surplus.
No separate inclination, height-budget or surplus identity hypotheses are needed. -/
theorem wall_eq_3_4_of_links {F W V : Type*} [Fintype F] [Fintype W] [Fintype V]
    [DecidableEq V] (p : F × Fin 3 → V) (w : W → V) (s : Equiv.Perm W)
    (a : V → ℝ) (t : V → ℕ) (θ : F × Fin 3 → ℝ) (area : F → ℝ)
    (u g d : W → ℝ) (A P : ℝ) (e : ℕ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) (1 / 2)) (hg : ∀ i, 0 ≤ g i) (hd : ∀ i, 1 ≤ d i)
    (pyth : ∀ i, d i ^ 2 = g i ^ 2 + (u (s i) - u i) ^ 2)
    (partition : (∑ f, area f) * Real.sqrt 3 / 4 +
      (∑ i, wallTrapezoid (u i) (u (s i)) (g i)) = A)
    (perimeter : ∑ i, g i = P)
    (euler : Fintype.card V + Fintype.card F = e + 1)
    (sides : 3 * Fintype.card F + Fintype.card W = 2 * e)
    (angles : ∀ v, (∑ c with p c = v, θ c) - 60 * t v =
      ∑ i with w i = v, (wallAngle (u (s.symm i)) (u i) (d (s.symm i)) -
        wallAngle (u i) (u (s i)) (d i)))
    (drop : ∀ i, 0 < u i →
      max 0 (a (w i) - a (w (s i))) + max 0 (a (w i) - a (w (s.symm i))) ≤ 12 / 5)
    (eq33 : (∑ f, ∑ j, a (p (f, j)) * (60 - θ (f, j))) ≤
      100 * ((∑ f, (area f - 1)) + ∑ i, (d i - 1))) :
    60 * ∑ v, a v * diskDefect p t v ≤ 100 * containerSurplus A P (Fintype.card V) := by
  have hs := fun i => wall_angle_spec (hu i) (hu (s i)) (hd i)
  exact lemma_3_1_eq_3_4 p w s a t θ area (fun i => wallAngle (u i) (u (s i)) (d i)) u d
    (wallBudget s u g d) _ (by simpa only [Equiv.apply_symm_apply] using angles)
    (fun i => (hu i).1) (fun i => (hs i).1) hd (fun i => (hs i).2) drop
    (wall_budget_lower s u g d hu hg hd pyth)
    (wall_eq_2_5 s u g d area A P _ e partition perimeter euler sides) eq33

end ErdosOlerCore

#print axioms ErdosOlerCore.wall_link_eq_2_2
#print axioms ErdosOlerCore.wall_cost_lower
#print axioms ErdosOlerCore.wall_budget_lower
#print axioms ErdosOlerCore.disk_face_count
#print axioms ErdosOlerCore.wall_eq_2_5
#print axioms ErdosOlerCore.wall_angle_spec
#print axioms ErdosOlerCore.wall_surplus_nonneg
#print axioms ErdosOlerCore.wall_eq_3_4_of_links
