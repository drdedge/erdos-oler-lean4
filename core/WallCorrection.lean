import ErdosOlerCore

/-! Section 3, Lemma 3.1. The boundary correction taking (3.3) to (3.4).
All inclinations are in degrees. -/

namespace ErdosOlerCore

/-- Sine lies above the chord joining 0 and 30 degrees. -/
theorem wall_sine_chord {ψ : ℝ} (hp : 0 ≤ ψ) (hu : ψ ≤ 30) :
    ψ ≤ 60 * Real.sin (ψ * Real.pi / 180) := by
  have hπ := Real.pi_pos
  have hs := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, hπ.le⟩)
    (show Real.pi / 6 ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
    (show 0 ≤ 1 - ψ / 30 by linarith) (show 0 ≤ ψ / 30 by positivity)
    (by ring)
  have he : (1 - ψ / 30) * 0 + ψ / 30 * (Real.pi / 6) = ψ * Real.pi / 180 := by ring
  simp only [smul_eq_mul, he, Real.sin_zero, Real.sin_pi_div_six] at hs
  linarith

/-- For an ascending link only the drop from the upper endpoint is needed. -/
theorem wall_ascending {u v ψ l : ℝ} (a b : ℝ) (hu : 0 ≤ u)
    (hp : 0 ≤ ψ) (hψ : ψ ≤ 30) (hl : 1 ≤ l)
    (rise : v - u = l * Real.sin (ψ * Real.pi / 180)) :
    (b - a) * ψ ≤ 60 * v * max 0 (b - a) := by
  have hc := wall_sine_chord hp hψ
  have hs : 0 ≤ Real.sin (ψ * Real.pi / 180) := by linarith
  have h : ψ ≤ 60 * v := by
    linarith [mul_nonneg (sub_nonneg.mpr hl) hs]
  rw [mul_comm (b - a)]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hp |>.trans
    (mul_le_mul_of_nonneg_right h (le_max_left _ _))

/-- Charge each oriented link to its two endpoints, allowing either orientation. -/
theorem wall_link {u v ψ l : ℝ} (a b : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hψ : |ψ| ≤ 30) (hl : 1 ≤ l)
    (rise : v - u = l * Real.sin (ψ * Real.pi / 180)) :
    (b - a) * ψ ≤ 60 * u * max 0 (a - b) + 60 * v * max 0 (b - a) := by
  rcases le_total 0 ψ with hp|hp
  · exact (wall_ascending a b hu hp (abs_le.mp hψ).2 hl rise).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (le_max_left _ _)))
  · have rev : u - v = l * Real.sin (-ψ * Real.pi / 180) := by
      rw [neg_mul, neg_div, Real.sin_neg, mul_neg]
      linarith
    rw [show (b - a) * ψ = (a - b) * -ψ by ring]
    exact (wall_ascending b a hv (neg_nonneg.mpr hp) (by linarith [(abs_le.mp hψ).1])
      hl rev).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (le_max_left _ _)))

/-- Discrete summation by parts along oriented boundary cycles. -/
theorem wall_reindex {W : Type*} [Fintype W] (s : Equiv.Perm W) (a ψ : W → ℝ) :
    ∑ i, a i * (ψ (s.symm i) - ψ i) = ∑ i, (a (s i) - a i) * ψ i := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  simpa using (Equiv.sum_comp s (fun i => a i * ψ (s.symm i))).symm

/-- The bound with a variable drop limit D also applies to the later weight tests.
Zero-height vertices, in particular the corners, need no drop constraint. -/
theorem wall_correction {W : Type*} [Fintype W] (s : Equiv.Perm W) (a ψ u l : W → ℝ)
    (D : ℝ) (hu : ∀ i, 0 ≤ u i) (hψ : ∀ i, |ψ i| ≤ 30) (hl : ∀ i, 1 ≤ l i)
    (rise : ∀ i, u (s i) - u i = l i * Real.sin (ψ i * Real.pi / 180))
    (drop : ∀ i, 0 < u i →
      max 0 (a i - a (s i)) + max 0 (a i - a (s.symm i)) ≤ D) :
    ∑ i, a i * (ψ (s.symm i) - ψ i) ≤ 60 * D * ∑ i, u i := by
  rw [wall_reindex]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    wall_link (a i) (a (s i)) (hu i) (hu (s i)) (hψ i) (hl i) (rise i))
  rw [Finset.sum_add_distrib] at h
  have he : ∑ i, 60 * u (s i) * max 0 (a (s i) - a i) =
      ∑ i, 60 * u i * max 0 (a i - a (s.symm i)) := by
    simpa using Equiv.sum_comp s (fun i => 60 * u i * max 0 (a i - a (s.symm i)))
  rw [he, ← Finset.sum_add_distrib] at h
  refine h.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add, mul_right_comm 60 D]
  rcases (hu i).eq_or_lt with hz|hp
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (drop i hp) (by positivity)

/-- Sum the contributions of all occurrences of a vertex, with multiplicities. -/
theorem weight_by_incidence {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    (p : C → V) (a : V → ℝ) (z : C → ℝ) :
    ∑ v, a v * (∑ c : C with p c = v, z c) = ∑ c, a (p c) * z c := by
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- Count the face corners at v and subtract its reference count t(v). -/
def diskDefect {F V : Type*} [Fintype F] [DecidableEq V]
    (p : F × Fin 3 → V) (t : V → ℕ) (v : V) : ℝ :=
  ((Finset.univ.filter (fun c => p c = v)).card : ℝ) - t v

/-- Weighted degree excess equals the face deficits plus the boundary turns.
Here p labels face corners and w labels the boundary cycle. The local angle
sum condition includes interior vertices (empty sum of wall inclinations). -/
theorem disk_angle_identity {F W V : Type*} [Fintype F] [Fintype W] [Fintype V]
    [DecidableEq V] (p : F × Fin 3 → V) (w : W → V) (s : Equiv.Perm W)
    (a : V → ℝ) (t : V → ℕ) (θ : F × Fin 3 → ℝ) (ψ : W → ℝ)
    (angles : ∀ v, (∑ c with p c = v, θ c) - 60 * t v =
      ∑ i with w i = v, (ψ (s.symm i) - ψ i)) :
    60 * ∑ v, a v * diskDefect p t v =
      (∑ f, ∑ j, a (p (f, j)) * (60 - θ (f, j))) +
      ∑ i, a (w i) * (ψ (s.symm i) - ψ i) := by
  have he := weight_by_incidence p a (fun c => 60 - θ c)
  rw [Fintype.sum_prod_type] at he
  rw [← he, ← weight_by_incidence w a (fun i => ψ (s.symm i) - ψ i),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← angles v, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  unfold diskDefect
  ring

/-- Convert the height bound of Section 2 into the allowance for weight drops. -/
theorem wall_allowance {U Eb : ℝ} (hU : 0 ≤ U)
    (hEb : 2 * (Real.sqrt 3 - 1) * U ≤ Eb) :
    60 * (12 / 5) * U ≤ 100 * Eb := by
  have hs : 43 / 25 ≤ Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hs hU]

/-- Equation (3.4) from (3.3), the Section 2 surplus and height bounds,
and local angle and height data for oriented boundary links. -/
theorem lemma_3_1_eq_3_4 {F W V : Type*} [Fintype F] [Fintype W] [Fintype V]
    [DecidableEq V] (p : F × Fin 3 → V) (w : W → V) (s : Equiv.Perm W)
    (a : V → ℝ) (t : V → ℕ) (θ : F × Fin 3 → ℝ) (area : F → ℝ)
    (ψ u l : W → ℝ) (Eb E₀ : ℝ)
    (angles : ∀ v, (∑ c with p c = v, θ c) - 60 * t v =
      ∑ i with w i = v, (ψ (s.symm i) - ψ i))
    (hu : ∀ i, 0 ≤ u i) (hψ : ∀ i, |ψ i| ≤ 30) (hl : ∀ i, 1 ≤ l i)
    (rise : ∀ i, u (s i) - u i = l i * Real.sin (ψ i * Real.pi / 180))
    (drop : ∀ i, 0 < u i →
      max 0 (a (w i) - a (w (s i))) + max 0 (a (w i) - a (w (s.symm i))) ≤ 12 / 5)
    (hEb : 2 * (Real.sqrt 3 - 1) * (∑ i, u i) ≤ Eb)
    (budget : (∑ f, (area f - 1)) + (∑ i, (l i - 1)) + Eb = E₀)
    (eq33 : (∑ f, ∑ j, a (p (f, j)) * (60 - θ (f, j))) ≤
      100 * ((∑ f, (area f - 1)) + ∑ i, (l i - 1))) :
    60 * ∑ v, a v * diskDefect p t v ≤ 100 * E₀ := by
  rw [disk_angle_identity p w s a t θ ψ angles, ← budget, mul_add]
  exact add_le_add eq33 ((wall_correction s (fun i => a (w i)) ψ u l (12 / 5)
    hu hψ hl rise drop).trans (wall_allowance (Finset.sum_nonneg fun i _ => hu i) hEb))

end ErdosOlerCore

#print axioms ErdosOlerCore.wall_sine_chord
#print axioms ErdosOlerCore.wall_ascending
#print axioms ErdosOlerCore.wall_link
#print axioms ErdosOlerCore.wall_reindex
#print axioms ErdosOlerCore.wall_correction
#print axioms ErdosOlerCore.weight_by_incidence
#print axioms ErdosOlerCore.disk_angle_identity
#print axioms ErdosOlerCore.wall_allowance
#print axioms ErdosOlerCore.lemma_3_1_eq_3_4
