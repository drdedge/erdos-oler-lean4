import DiskMetricBridge

/-! Boundary reserve for one-half weights and the two strongest positive charges. -/
namespace ErdosOlerCore.Delaunay.Walls
variable {V T I W : Type} [Fintype V] [Fintype T] [Fintype I] [Fintype W] [DecidableEq V]
    {M : Mesh V T I W} {L : Walls M} (H : L.Tight)

include H

theorem reserve {a : V → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v, 0 ≤ a v ∧ a v ≤ b) (hf : M.testFace a)
    (U : Finset I) (he : ∀ i, i ∉ U → M.edgeTest a i ≤ 1) :
    60 * (∑ v, a v * (L.defect v : ℝ)) +
      (200*(Real.sqrt 3-1)-120*b)*(∑ i, L.u i) ≤ 100*L.surplus + 30*U.card := by
  have drop (i j : W) : max 0 (a (M.w i) - a (M.w j)) ≤ b :=
    max_le hb (by linarith only [(h (M.w i)).2,(h (M.w j)).1])
  have hc := wall_correction M.s (fun i => a (M.w i)) L.psi L.u M.len (2*b)
    (fun i => (L.height i).1) L.psi_bound M.len_ge (fun i => (L.psi_sin i).symm)
    (fun i _ => by linarith only [drop i (M.s i),drop i (M.s.symm i)])
  have hw := wall_budget_lower M.s L.u L.g M.len L.height L.run M.len_ge L.pyth
  have h1 : 60*(∑ v, a v * (L.defect v : ℝ)) ≤ M.deficit a + 60*(2*b)*∑ i, L.u i := by
    simp only [defect_real]
    rw [disk_angle_identity M.p M.w M.s a L.t M.angle L.psi (L.angle_identity H)]
    exact add_le_add le_rfl hc
  linarith only [h1,hw,M.eq33_except hf U he,L.budget H]
#print axioms reserve

theorem half_reserve :
    30 * (posExcess L.defect : ℝ) + (200*(Real.sqrt 3-1)-60)*(∑ i, L.u i) ≤
      100*L.surplus := by
  let a : V → ℝ := fun v => if 0 < L.defect v then 1/2 else 0
  have ha (v) : 0 ≤ a v ∧ a v ≤ 1/2 := by unfold a; split <;> norm_num
  have hf := M.face_of_range (a := a) fun v => ⟨(ha v).1,by linarith only [(ha v).2]⟩
  have h := reserve H (by norm_num : (0:ℝ) ≤ 1/2) ha hf ∅ (fun i _ => M.edge_of_half ha i)
  have he : (posExcess L.defect : ℝ) = 2 * ∑ v, a v * (L.defect v : ℝ) := by
    unfold posExcess
    rw [Int.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    unfold a
    split
    next hp => rw [max_eq_left hp.le];ring
    next hn => rw [max_eq_right (le_of_not_gt hn)];simp
  simp only [Finset.card_empty,Nat.cast_zero] at h
  linarith only [h,he]
#print axioms half_reserve

theorem pair_reserve (hp : 2 ≤ posExcess L.defect) :
    90 + (200*(Real.sqrt 3-1)-120)*(∑ i, L.u i) ≤ 100*L.surplus := by
  have ex : ∃ x, 0 < L.defect x := by
    by_contra! h
    simp [posExcess,fun v => max_eq_right (h v)] at hp
  obtain ⟨x,hx⟩ := ex
  obtain ⟨y,hy⟩ : ∃ y, 2 ≤ ∑ v ∈ ({x,y} : Finset V), L.defect v := by
    by_cases h : 2 ≤ L.defect x
    · exact ⟨x,by simpa using h⟩
    have hy : ∃ y, y ≠ x ∧ 0 < L.defect y := by
      by_contra! hn
      have he : posExcess L.defect = L.defect x := by
        unfold posExcess
        rw [Finset.sum_eq_single x,max_eq_left hx.le]
        · exact fun y _ ne => max_eq_right (hn y ne)
        · simp
      omega
    obtain ⟨y,ne,hpos⟩ := hy
    exact ⟨y,by rw [Finset.sum_pair ne.symm];omega⟩
  let X : Finset V := {x,y}
  have hm := Mesh.mark_range X
  have h := reserve H (by norm_num : (0:ℝ) ≤ 1) hm (M.face_of_range hm)
    (M.unsupported X) (M.marked_edge X)
  have h1 : (M.unsupported X).card ≤ (1:ℝ) := by exact_mod_cast L.unsupported_pair H x y
  have h2 : (2:ℝ) ≤ ∑ v, Mesh.mark X v * (L.defect v : ℝ) := by
    have hs : (2:ℝ) ≤ ∑ v ∈ X, (L.defect v : ℝ) := by exact_mod_cast hy
    simpa [Mesh.mark,Finset.sum_filter] using hs
  linarith only [h,h1,h2]
#print axioms pair_reserve
end ErdosOlerCore.Delaunay.Walls
