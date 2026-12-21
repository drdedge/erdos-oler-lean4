import Mathlib

/-! Compactness of normalized displacements for a fixed number of centres. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
open Filter Topology

/-- A strict side deficit guarantees a nonzero displacement at every step.
The unit sphere retains a nonzero velocity even when the normalized deficit
itself vanishes in the limit. -/
theorem velocity_limit {m : ℕ} {x y : ℕ → Fin m → ℝ} {L : ℕ → ℝ}
    {X Y : Fin m → ℝ} {D : ℝ}
    (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (X i)))
    (hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (Y i)))
    (hl : Tendsto L atTop (𝓝 D)) (hgap : ∀ n, L n < D) :
    ∃ (φ : ℕ → ℕ) (s : ℕ → ℝ) (a b : Fin m → ℝ) (c : ℝ),
      StrictMono φ ∧ (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) ∧
      0 ≤ c ∧ (0 < c ∨ ∃ i, a i ≠ 0 ∨ b i ≠ 0) ∧
      (∀ i, Tendsto (fun n => (x (φ n) i - X i) / s n) atTop (𝓝 (a i))) ∧
      (∀ i, Tendsto (fun n => (y (φ n) i - Y i) / s n) atTop (𝓝 (b i))) ∧
      Tendsto (fun n => (D - L (φ n)) / s n) atTop (𝓝 c) := by
  let E := (Fin m → ℝ) × (Fin m → ℝ) × ℝ
  let u : ℕ → E := fun n => (x n - X, y n - Y, D - L n)
  have hu : Tendsto u atTop (𝓝 0) := by
    have hX : Tendsto x atTop (𝓝 X) := tendsto_pi_nhds.mpr hx
    have hY : Tendsto y atTop (𝓝 Y) := tendsto_pi_nhds.mpr hy
    have hxx := hX.sub (tendsto_const_nhds (x := X))
    have hyy := hY.sub (tendsto_const_nhds (x := Y))
    have hdd := (tendsto_const_nhds (x := D)).sub hl
    have h := hxx.prodMk_nhds (hyy.prodMk_nhds hdd)
    simp only [sub_self] at h
    exact h
  have hne (n : ℕ) : u n ≠ 0 := by
    intro h
    have he : D - L n = 0 := congrArg (fun z : E => z.2.2) h
    exact (sub_pos.mpr (hgap n)).ne' he
  let w (n : ℕ) := ‖u n‖⁻¹ • u n
  have hw (n : ℕ) : w n ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hne n)
  obtain ⟨v, hv, φ, hφ, ht⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hw
  let s (n : ℕ) := ‖u (φ n)‖
  have hs (n : ℕ) : 0 < s n := norm_pos_iff.mpr (hne (φ n))
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have h := (hu.comp hφ.tendsto_atTop).norm
    rw [norm_zero] at h
    exact h
  have hc : Tendsto (fun n => (D - L (φ n)) / s n) atTop (𝓝 v.2.2) := by
    simp only [div_eq_inv_mul]
    exact ht.snd_nhds.snd_nhds
  have hc0 : 0 ≤ v.2.2 := le_of_tendsto_of_tendsto tendsto_const_nhds hc
    (Eventually.of_forall fun n => (div_pos (sub_pos.mpr (hgap (φ n))) (hs n)).le)
  refine ⟨φ, s, v.1, v.2.1, v.2.2, hφ, hs, hs0, hc0, ?_, ?_, ?_, hc⟩
  · by_contra! hzero
    have he : v = 0 := Prod.ext (funext fun i => (hzero.2 i).1)
      (Prod.ext (funext fun i => (hzero.2 i).2) (le_antisymm hzero.1 hc0))
    simp [he] at hv
  · intro i
    simp only [div_eq_inv_mul]
    exact tendsto_pi_nhds.mp ht.fst_nhds i
  · intro i
    simp only [div_eq_inv_mul]
    exact tendsto_pi_nhds.mp ht.snd_nhds.fst_nhds i
#print axioms velocity_limit

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
