import Angular

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
variable {k m : ℕ} {X Y a b : Fin m → ℝ}

/-- Two active triples suffice to balance rotation on a tight subset. -/
theorem AllSpreads.torque (H : AllSpreads k X Y a b)
    (j : ℕ) (hj : 2 ≤ j) (lt : j < k) (S : Finset (Fin m))
    (hs : j*(j+1)/2-1 ≤ S.card)
    (tight : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
      supportSpread X Y p q r ≤ Real.sqrt 3*((j:ℝ)-1)) :
    let A := (S ×ˢ S ×ˢ S).filter fun i =>
      supportSpread X Y i.1 i.2.1 i.2.2 = Real.sqrt 3*((j:ℝ)-1)
    let v := fun i : Fin m × Fin m × Fin m => supportSpread a b i.1 i.2.1 i.2.2
    let w := fun i : Fin m × Fin m × Fin m => supportSpread (-Y) X i.1 i.2.1 i.2.2
    ∃ i ∈ A, ∃ l ∈ A, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t*w i + (1-t)*w l = 0 ∧ 0 ≤ t*v i + (1-t)*v l := by
  intro A v w
  have cover (ω : ℝ) : ∃ i ∈ A, 0 ≤ v i + ω*w i := by
    obtain ⟨p,hp,q,hq,r,hr,h,d⟩ := H j hj lt S hs ω
    have e := h.antisymm (tight p hp q hq r hr)
    refine ⟨(p,q,r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hp,Finset.mem_product.mpr ⟨hq,hr⟩⟩,e.symm⟩,?_⟩
    specialize d e
    simp only [v,w,supportSpread,Pi.neg_apply] at d ⊢
    linarith only [d]
  rcases angular_pair A v w cover with ⟨i,hi,hw,hv⟩|⟨i,hi,l,hl,pos,neg,bound⟩
  · exact ⟨i,hi,i,hi,1,by norm_num,le_rfl,by simp [hw],by simpa using hv⟩
  have d : 0 < w i-w l := by linarith
  refine ⟨i,hi,l,hl,-w l/(w i-w l),div_nonneg (by linarith) d.le,
    (div_le_one d).mpr (by linarith),?_,?_⟩
  · field_simp
    ring
  · field_simp
    linarith only [bound]
#print axioms AllSpreads.torque
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
