import Mathlib

/-!
# Tangent inequalities for a convergent labelled packing

Differences are taken from the limiting packing with a common positive
scale. A positive c means that the approximating triangles are smaller.
The secant identity needs no convergence assumption on the scale.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
open Filter Topology

variable {m : ℕ} {x y : ℕ → Fin m → ℝ} {L s : ℕ → ℝ}
    {X Y a b : Fin m → ℝ} {D c : ℝ}

theorem tangent_distance
    (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (X i)))
    (hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (Y i)))
    (ha : ∀ i, Tendsto (fun n => (x n i-X i)/s n) atTop (𝓝 (a i)))
    (hb : ∀ i, Tendsto (fun n => (y n i-Y i)/s n) atTop (𝓝 (b i)))
    (i j : Fin m) :
    Tendsto (fun n => ((x n i-x n j)^2 + (y n i-y n j)^2 -
      ((X i-X j)^2 + (Y i-Y j)^2))/s n) atTop
      (𝓝 (2*((X i-X j)*(a i-a j) + (Y i-Y j)*(b i-b j)))) := by
  have h := ((((hx i).sub (hx j)).add_const (X i-X j)).mul ((ha i).sub (ha j))).add
    ((((hy i).sub (hy j)).add_const (Y i-Y j)).mul ((hb i).sub (hb j)))
  rw [show 2*((X i-X j)*(a i-a j) + (Y i-Y j)*(b i-b j)) =
      (X i-X j+(X i-X j))*(a i-a j) + (Y i-Y j+(Y i-Y j))*(b i-b j) by ring]
  apply h.congr'
  exact Eventually.of_forall fun n => by dsimp; ring
#print axioms tangent_distance

theorem tangent_right
    (ha : ∀ i, Tendsto (fun n => (x n i-X i)/s n) atTop (𝓝 (a i)))
    (hc : Tendsto (fun n => (D-L n)/s n) atTop (𝓝 c)) (i : Fin m) :
    Tendsto (fun n => (Real.sqrt 3*(L n-x n i) - Real.sqrt 3*(D-X i))/s n)
      atTop (𝓝 (-Real.sqrt 3*(a i+c))) := by
  apply (((ha i).add hc).const_mul (-Real.sqrt 3)).congr'
  exact Eventually.of_forall fun n => by dsimp; ring
#print axioms tangent_right

theorem tangent_left
    (ha : ∀ i, Tendsto (fun n => (x n i-X i)/s n) atTop (𝓝 (a i))) (i : Fin m) :
    Tendsto (fun n => (Real.sqrt 3*x n i - Real.sqrt 3*X i)/s n)
      atTop (𝓝 (Real.sqrt 3*a i)) := by
  apply ((ha i).const_mul (Real.sqrt 3)).congr'
  exact Eventually.of_forall fun n => by dsimp; ring
#print axioms tangent_left

/-- A contact appearing only at the limit can open to first order. -/
theorem tangent_inside
    (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (X i)))
    (hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (Y i)))
    (ha : ∀ i, Tendsto (fun n => (x n i-X i)/s n) atTop (𝓝 (a i)))
    (hb : ∀ i, Tendsto (fun n => (y n i-Y i)/s n) atTop (𝓝 (b i)))
    (hc : Tendsto (fun n => (D-L n)/s n) atTop (𝓝 c))
    (hs : ∀ n, 0 < s n)
    (inside : ∀ n i, 0 ≤ y n i ∧ y n i ≤ Real.sqrt 3 * x n i ∧
      y n i ≤ Real.sqrt 3 * (L n - x n i))
    (sep : ∀ n i j, i ≠ j → 1 ≤ (x n i - x n j)^2 + (y n i - y n j)^2) :
    (∀ i, Y i = 0 → 0 ≤ b i) ∧
    (∀ i, Y i = Real.sqrt 3*X i → b i ≤ Real.sqrt 3*a i) ∧
    (∀ i, Y i = Real.sqrt 3*(D-X i) → b i ≤ -Real.sqrt 3*(a i+c)) ∧
    (∀ i j, i ≠ j → (X i-X j)^2 + (Y i-Y j)^2 = 1 →
      0 ≤ (X i-X j)*(a i-a j) + (Y i-Y j)*(b i-b j)) := by
  refine ⟨fun i h => ?_,fun i h => ?_,fun i h => ?_,fun i j hij h => ?_⟩
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds (hb i)
    exact Eventually.of_forall fun n =>
      div_nonneg (sub_nonneg.mpr (h.le.trans (inside n i).1)) (hs n).le
  · apply le_of_tendsto_of_tendsto (hb i) (tangent_left ha i)
    exact Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (sub_le_sub (inside n i).2.1 h.ge) (hs n).le
  · apply le_of_tendsto_of_tendsto (hb i) (tangent_right ha hc i)
    exact Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (sub_le_sub (inside n i).2.2 h.ge) (hs n).le
  · have ht := tangent_distance hx hy ha hb i j
    have hz : 0 ≤ 2*((X i-X j)*(a i-a j)+(Y i-Y j)*(b i-b j)) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall fun n =>
        div_nonneg (sub_nonneg.mpr (h.le.trans (sep n i j hij))) (hs n).le)
    linarith only [hz]
#print axioms tangent_inside

/-- Contacts recurring infinitely often remain tight both at the limit
and to first order. This does not require any sign condition on the scale. -/
theorem tangent_contacts
    (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (X i)))
    (hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (Y i)))
    (hl : Tendsto L atTop (𝓝 D))
    (ha : ∀ i, Tendsto (fun n => (x n i-X i)/s n) atTop (𝓝 (a i)))
    (hb : ∀ i, Tendsto (fun n => (y n i-Y i)/s n) atTop (𝓝 (b i)))
    (hc : Tendsto (fun n => (D-L n)/s n) atTop (𝓝 c)) :
    (∀ i, (∃ᶠ n in atTop, y n i = 0) → Y i = 0 ∧ b i = 0) ∧
    (∀ i, (∃ᶠ n in atTop, y n i = Real.sqrt 3*x n i) →
      Y i = Real.sqrt 3*X i ∧ b i = Real.sqrt 3*a i) ∧
    (∀ i, (∃ᶠ n in atTop, y n i = Real.sqrt 3*(L n-x n i)) →
      Y i = Real.sqrt 3*(D-X i) ∧ b i = -Real.sqrt 3*(a i+c)) ∧
    (∀ i j, (∃ᶠ n in atTop, (x n i-x n j)^2 + (y n i-y n j)^2 = 1) →
      (X i-X j)^2 + (Y i-Y j)^2 = 1 ∧
      (X i-X j)*(a i-a j) + (Y i-Y j)*(b i-b j) = 0) := by
  refine ⟨fun i h => ?_,fun i h => ?_,fun i h => ?_,fun i j h => ?_⟩
  · have e : Y i = 0 := tendsto_nhds_unique_of_frequently_eq (hy i) tendsto_const_nhds h
    refine ⟨e,tendsto_nhds_unique_of_frequently_eq (hb i) tendsto_const_nhds ?_⟩
    exact h.mono fun n hn => by simp [hn,e]
  · have e : Y i = Real.sqrt 3*X i :=
      tendsto_nhds_unique_of_frequently_eq (hy i) (tendsto_const_nhds.mul (hx i)) h
    refine ⟨e,tendsto_nhds_unique_of_frequently_eq (hb i) (tangent_left ha i) ?_⟩
    exact h.mono fun n hn => by simp only [hn,e]
  · have e : Y i = Real.sqrt 3*(D-X i) :=
      tendsto_nhds_unique_of_frequently_eq (hy i) (tendsto_const_nhds.mul (hl.sub (hx i))) h
    refine ⟨e,tendsto_nhds_unique_of_frequently_eq (hb i) (tangent_right ha hc i) ?_⟩
    exact h.mono fun n hn => by simp only [hn,e]
  · have e : (X i-X j)^2 + (Y i-Y j)^2 = 1 :=
      tendsto_nhds_unique_of_frequently_eq
        ((((hx i).sub (hx j)).pow 2).add (((hy i).sub (hy j)).pow 2)) tendsto_const_nhds h
    have hz : 2*((X i-X j)*(a i-a j)+(Y i-Y j)*(b i-b j)) = 0 :=
      tendsto_nhds_unique_of_frequently_eq (tangent_distance hx hy ha hb i j)
        tendsto_const_nhds (h.mono fun n hn => by simp [hn,e])
    exact ⟨e,by linarith only [hz]⟩
#print axioms tangent_contacts
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
