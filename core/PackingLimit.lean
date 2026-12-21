import Mathlib

/-! Passage to the limit for labelled unit-separated packings. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
open Filter Topology

variable {m : ℕ} {x y : ℕ → Fin m → ℝ} {L : ℕ → ℝ}
    {X Y : Fin m → ℝ} {D : ℝ}

/-- A fixed contact persists even if it occurs only along a subsequence. -/
theorem contact_limit
    (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (X i)))
    (hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (Y i)))
    (hl : Tendsto L atTop (𝓝 D)) :
    (∀ i, (∃ᶠ n in atTop, y n i = 0) → Y i = 0) ∧
    (∀ i, (∃ᶠ n in atTop, y n i = Real.sqrt 3 * x n i) → Y i = Real.sqrt 3 * X i) ∧
    (∀ i, (∃ᶠ n in atTop, y n i = Real.sqrt 3 * (L n - x n i)) →
      Y i = Real.sqrt 3 * (D - X i)) ∧
    (∀ i j, (∃ᶠ n in atTop, (x n i - x n j)^2 + (y n i - y n j)^2 = 1) →
      (X i - X j)^2 + (Y i - Y j)^2 = 1) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · exact tendsto_nhds_unique_of_frequently_eq (hy i) tendsto_const_nhds
  · exact tendsto_nhds_unique_of_frequently_eq (hy i) (tendsto_const_nhds.mul (hx i))
  · exact tendsto_nhds_unique_of_frequently_eq (hy i)
      (tendsto_const_nhds.mul (hl.sub (hx i)))
  · exact tendsto_nhds_unique_of_frequently_eq
      ((((hx i).sub (hx j)).pow 2).add (((hy i).sub (hy j)).pow 2)) tendsto_const_nhds
#print axioms contact_limit

/-- Dilating a test point along with the triangle preserves admissibility.
If the point were strictly uncovered at the limit, finiteness would give
a common tail on which all centres miss the dilated point. -/
theorem packing_limit
    (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (X i)))
    (hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (Y i)))
    (hl : Tendsto L atTop (𝓝 D)) (hd : 0 < D)
    (inside : ∀ n i, 0 ≤ y n i ∧ y n i ≤ Real.sqrt 3 * x n i ∧
      y n i ≤ Real.sqrt 3 * (L n - x n i))
    (sep : ∀ n i j, i ≠ j → 1 ≤ (x n i - x n j)^2 + (y n i - y n j)^2)
    (sat : ∀ n (u v : ℝ), 0 ≤ v → v ≤ Real.sqrt 3 * u → v ≤ Real.sqrt 3 * (L n - u) →
      ∃ i, (u - x n i)^2 + (v - y n i)^2 < 1) :
    (∀ i, 0 ≤ Y i ∧ Y i ≤ Real.sqrt 3 * X i ∧ Y i ≤ Real.sqrt 3 * (D - X i)) ∧
    (∀ i j, i ≠ j → 1 ≤ (X i - X j)^2 + (Y i - Y j)^2) ∧
    (∀ u v : ℝ, 0 ≤ v → v ≤ Real.sqrt 3 * u → v ≤ Real.sqrt 3 * (D-u) →
      ∃ i, (u - X i)^2 + (v - Y i)^2 ≤ 1) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds (hy i)
        (Eventually.of_forall fun n => (inside n i).1),
      le_of_tendsto_of_tendsto (hy i) (tendsto_const_nhds.mul (hx i))
        (Eventually.of_forall fun n => (inside n i).2.1),
      le_of_tendsto_of_tendsto (hy i) (tendsto_const_nhds.mul (hl.sub (hx i)))
        (Eventually.of_forall fun n => (inside n i).2.2)⟩
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds
      ((((hx i).sub (hx j)).pow 2).add (((hy i).sub (hy j)).pow 2))
      (Eventually.of_forall fun n => sep n i j hij)
  intro u v hv hlu hru
  by_contra! hmiss
  let t (n : ℕ) := L n / D
  have ht : Tendsto t atTop (𝓝 1) := by
    simpa only [div_self hd.ne'] using hl.div_const D
  have hdil (w : ℝ) : Tendsto (fun n => t n * w) atTop (𝓝 w) := by
    simpa only [one_mul] using ht.mul_const w
  have hall : ∀ᶠ n in atTop, ∀ i, 1 < (t n * u - x n i)^2 + (t n * v - y n i)^2 := by
    refine eventually_all.mpr fun i => ?_
    exact ((((hdil u).sub (hx i)).pow 2).add (((hdil v).sub (hy i)).pow 2)).eventually
      (lt_mem_nhds (hmiss i))
  obtain ⟨n, hn, htpos⟩ := (hall.and (ht.eventually (lt_mem_nhds zero_lt_one))).exists
  have he : t n * D = L n := div_mul_cancel₀ _ hd.ne'
  obtain ⟨i, hi⟩ := sat n (t n * u) (t n * v) (mul_nonneg htpos.le hv)
    (by nlinarith only [mul_le_mul_of_nonneg_left hlu htpos.le])
    (by
      have hm := mul_le_mul_of_nonneg_left hru htpos.le
      rw [mul_left_comm, mul_sub, he] at hm
      exact hm)
  exact (hn i).not_ge hi.le
#print axioms packing_limit
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
