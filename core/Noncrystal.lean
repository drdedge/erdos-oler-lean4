import OffGrid

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
variable {m n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

/-- For an integer lattice point the three side inequalities force
nonnegative indices with sum bounded by the side length. -/
lemma lattice_inside_grid {x y : ℝ}
    (hin : 0 ≤ y ∧ y ≤ Real.sqrt 3 * x ∧ y ≤ Real.sqrt 3 * ((n:ℝ)-x))
    (hlat : ∃ i j : ℤ, x = (i:ℝ)+j/2 ∧ y = Real.sqrt 3*j/2) :
    ∃ i j : ℕ, i+j ≤ n ∧ x = (i:ℝ)+j/2 ∧ y = Real.sqrt 3*j/2 := by
  obtain ⟨i,j,rfl,rfl⟩ := hlat
  obtain ⟨h₀,h₁,h₂⟩ := hin
  have hs : 0 < Real.sqrt 3 := by positivity
  have hi : 0 ≤ (i:ℝ) := le_of_mul_le_mul_left (by linarith only [h₁]) hs
  have hj : 0 ≤ (j:ℝ) := le_of_mul_le_mul_left (by linarith only [h₀]) hs
  have hn : (i:ℝ) + j ≤ (n:ℝ) := le_of_mul_le_mul_left (by linarith only [h₂]) hs
  have ei : (i.toNat:ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ i by exact_mod_cast hi)
  have ej : (j.toNat:ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ j by exact_mod_cast hj)
  refine ⟨i.toNat,j.toNat,?_,by rw [ei,ej],by rw [ej]⟩
  rw [← ei,← ej] at hn
  exact_mod_cast hn
#print axioms lattice_inside_grid

/-- Even allowing arbitrary signed lattice indices, a limiting obstruction
cannot lie entirely on the triangular lattice. -/
theorem LimitTest.noncrystal (Z : LimitTest n X Y g)
    (hm : m+1 = (n+1)*(n+2)/2) (p q r : Fin m)
    (pins : p ∈ g.1 ∧ p ∈ g.2.1 ∧ q ∈ g.1 ∧ q ∈ g.2.2.1 ∧ r ∈ g.2.1 ∧ r ∈ g.2.2.1) :
    ∃ u, ¬ ∃ i j : ℤ, X u = (i:ℝ)+j/2 ∧ Y u = Real.sqrt 3*j/2 := by
  obtain ⟨u,hu⟩ := Z.off_grid hm p q r pins
  refine ⟨u,fun h => ?_⟩
  obtain ⟨i,j,hij,hx,hy⟩ := lattice_inside_grid (Z.inside u) h
  exact (hu i j hij).elim (fun h => h hx) (fun h => h hy)
#print axioms LimitTest.noncrystal

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
