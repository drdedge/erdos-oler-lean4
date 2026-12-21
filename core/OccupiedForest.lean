import CellForest
import FaceForest
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

/-- Every nonempty subfamily of occupied cells has fewer shared sides
than cells. Half-open cell ownership makes the estimate strict. -/
theorem occupied_forest {A : Finset Face} (hne : A.Nonempty)
    (x y f g : Face → ℝ)
    (h : ∀ t ∈ A, FacePosition (x t) (y t) t.1 t.2.1 t.2.2 (f t) (g t))
    (sep : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → 1 ≤ (x t-x u)^2+(y t-y u)^2) :
    (bridges A).card < A.card := by
  let w (t : Face) : Fin 3 → ℝ := ![1-f t-g t,f t,g t]
  apply bridge_count A w hne
  · intro t ht j
    have hp := h t ht
    fin_cases j
    · exact sub_nonneg.mpr (by linarith only [hp.2.2.1])
    · exact hp.1
    · exact hp.2.1
  · intro t _
    simp [w,Fin.sum_univ_three]
    ring
  · rintro ⟨⟨t,u⟩,j⟩ he
    obtain ⟨hz,ht,hu,h1,h2⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp hz).1
    change t.2.2 = true at ht
    change u.2.2 = false at hu
    have hne : t ≠ u := fun h => by rw [h,hu] at ht; contradiction
    have hA := h t ha
    have hB := h u hb
    rw [ht] at hA
    rw [hu] at hB
    have adj := hA.adjacent hB (sep t ha u hb hne)
    fin_cases j <;> norm_num at h1 h2
    · exact adj.1 h1 h2
    · exact adj.2.1 h1 h2
    · exact adj.2.2 h1 h2
#print axioms occupied_forest

theorem occupied_leaf {A : Finset Face}
    (x y f g : Face → ℝ)
    (h : ∀ t ∈ A, FacePosition (x t) (y t) t.1 t.2.1 t.2.2 (f t) (g t))
    (sep : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → 1 ≤ (x t-x u)^2+(y t-y u)^2)
    (B : Finset Face) (sub : B ⊆ A) (hne : B.Nonempty) :
    ∃ t ∈ B, ((bridges B).filter fun e => e.1.1 = t ∨ e.1.2 = t).card ≤ 1 := by
  exact bridge_leaf (occupied_forest hne x y f g (fun t ht => h t (sub ht))
    (fun t ht u hu => sep t (sub ht) u (sub hu)))
#print axioms occupied_leaf
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
