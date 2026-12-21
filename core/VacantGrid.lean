import Islands
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

noncomputable def vacancies (n : ℕ) (X Y : Fin m → ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (grid n).filter fun t => ¬ ∃ u, X u = (t.1:ℝ)+t.2/2 ∧ Y u = Real.sqrt 3*t.2/2

theorem LimitTest.vacancy_bound (Z : LimitTest n X Y g)
    (hm : m+1 = (n+1)*(n+2)/2) :
    (vacancies n X Y).card ≤ (islands X Y).card + 1 := by
  classical
  let S := univ \ islands X Y
  have ex (u : Fin m) (hu : u ∈ S) : ∃ i j : ℕ, i+j ≤ n ∧
      X u = (i:ℝ)+j/2 ∧ Y u = Real.sqrt 3*j/2 := by
    apply lattice_inside_grid (Z.inside u)
    exact Classical.byContradiction fun h => (mem_sdiff.mp hu).2 ((mem_islands u).mpr h)
  choose! a b loc hx hy using ex
  let f := fun u => (a u,b u)
  have bound : S.card ≤ (grid n \ vacancies n X Y).card := by
    apply card_le_card_of_injOn f
    · intro u hu
      apply mem_sdiff.mpr
      exact ⟨(grid_mem _ _ _).mpr (loc u hu),fun h =>
        (mem_filter.mp h).2 ⟨u,hx u hu,hy u hu⟩⟩
    · intro u hu v hv h
      obtain ⟨e,d⟩ := Prod.mk.inj h
      by_contra ne
      have he := Z.sep u v ne
      rw [hx u hu,hx v hv,hy u hu,hy v hv,e,d] at he
      norm_num at he
  have sub : vacancies n X Y ⊆ grid n := filter_subset _ _
  rw [card_sdiff_of_subset sub,grid_card,← hm] at bound
  unfold S at bound
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at bound
  have := card_le_card sub
  rw [grid_card,← hm] at this
  omega
#print axioms LimitTest.vacancy_bound
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
