import SpreadForest

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset Filter Topology

/-- A finite family of affine functions covers every angular speed by
nonnegative values. Either a constant suffices or two opposite slopes
already cover the line. -/
theorem angular_pair {ι : Type*} (S : Finset ι) (v w : ι → ℝ)
    (cover : ∀ t : ℝ, ∃ i ∈ S, 0 ≤ v i + t*w i) :
    (∃ i ∈ S, w i = 0 ∧ 0 ≤ v i) ∨
    ∃ i ∈ S, ∃ j ∈ S, 0 < w i ∧ w j < 0 ∧ v i*w j ≤ v j*w i := by
  classical
  by_cases good : ∃ i ∈ S, w i = 0 ∧ 0 ≤ v i
  · exact .inl good
  right
  have pos : (S.filter fun i => 0 < w i).Nonempty := by
    have f := (Eventually.of_forall (f := (atTop : Filter ℝ)) cover).frequently
    simp only [frequently_exists_finset] at f
    obtain ⟨i,hi,fr⟩ := f
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
    rcases lt_trichotomy (w i) 0 with neg|eq|p
    · obtain ⟨t,ht,lt⟩ := (fr.and_eventually (eventually_gt_atTop (-v i/w i))).exists
      linarith only [ht,(div_lt_iff_of_neg neg).mp lt]
    · obtain ⟨t,ht⟩ := fr.exists
      rw [eq,mul_zero,add_zero] at ht
      exact (good ⟨i,hi,eq,ht⟩).elim
    · exact p
  obtain ⟨i,mi,lowest⟩ := exists_min_image _ (fun i => -v i/w i) pos
  obtain ⟨hi,pi⟩ := mem_filter.mp mi
  let u := -v i/w i
  have f := (Eventually.of_forall (f := 𝓝[<] u) cover).frequently
  simp only [frequently_exists_finset] at f
  obtain ⟨j,hj,fr⟩ := f
  have tu : Tendsto (fun t : ℝ => t) (𝓝[<] u) (𝓝 u) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have atU : 0 ≤ v j + u*w j :=
    le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
      (tendsto_const_nhds.add (tu.mul_const (w j))) fr
  rcases lt_trichotomy (w j) 0 with neg|eq|p
  · refine ⟨i,hi,j,hj,pi,neg,?_⟩
    unfold u at atU
    field_simp at atU
    linarith
  · rw [eq,mul_zero,add_zero] at atU
    exact (good ⟨j,hj,eq,atU⟩).elim
  · obtain ⟨t,ht,lt⟩ := (fr.and_eventually self_mem_nhdsWithin).exists
    have bound : u ≤ -v j/w j := lowest j (mem_filter.mpr ⟨hj,p⟩)
    exact ((lt_of_lt_of_le (show t < u from lt) bound).not_ge
      ((div_le_iff₀ p).mpr (by linarith))).elim
#print axioms angular_pair
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
