import ErdosOlerCore

/-! Edge accounting for the first inequality of Lemma 3.1. Angles are in degrees. -/
namespace ErdosOlerCore

theorem gPlus_chord {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 30) :
    gPlus t ≤ 90 * Real.sin (t * Real.pi / 180) := by
  have hp := Real.pi_pos
  have ha : 0 ≤ 1 - t / 30 := by linarith
  have hb : 0 ≤ t / 30 := by positivity
  have hab : 1 - t / 30 + t / 30 = 1 := by ring
  have hs := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, hp.le⟩)
    (show Real.pi / 6 ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩) ha hb hab
  have hc := strictConcaveOn_cos_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith, by linarith⟩)
    (show Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith, by linarith⟩) ha hb hab
  have he : (1 - t / 30) * 0 + t / 30 * (Real.pi / 6) = t * Real.pi / 180 := by ring
  simp only [smul_eq_mul, he, Real.cos_zero, Real.sin_zero, Real.sin_pi_div_six,
    Real.cos_pi_div_six] at hs hc
  have hr : 0 < Real.sqrt 3 := by positivity
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hbase : 115 ≤ 100 * bConst := by
    unfold bConst
    rw [← mul_div_assoc, le_div_iff₀ hr]
    nlinarith
  have hend : 100 * bConst * (Real.sqrt 3 / 2) = 100 := by
    unfold bConst
    field_simp
  have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ 100 * bConst by linarith)
  unfold gPlus gFn
  apply max_le
  · linarith
  · linarith [mul_le_mul_of_nonneg_left hbase ha, congrArg (fun u : ℝ => t / 30 * u) hend]

noncomputable def edgeCharge (x θ q : ℝ) : ℝ :=
  (1 - max 0 q) * Hsq x + pFn x θ

theorem interior_charge {x a b q r : ℝ} (hx : 1 ≤ x)
    (ha : a ≤ 120) (hb : b ≤ 120) (hab : a + b ≤ 180)
    (hca : a > 90 → 2 + 2 * Real.sin ((a - 90) * Real.pi / 180) ≤ x)
    (hcb : b > 90 → 2 + 2 * Real.sin ((b - 90) * Real.pi / 180) ≤ x)
    (hq : q ≤ 2) (hr : r ≤ 2) (hs : q + r ≤ 2) :
    0 ≤ edgeCharge x a q + edgeCharge x b r := by
  have hp := p_pair_nonneg ha hb hab hca hcb
  have hm : max 0 q + max 0 r ≤ 2 := by
    rcases le_total 0 q with h|h <;> rcases le_total 0 r with k|k <;>
      simp [h, k] <;> linarith
  have hh : 0 ≤ Hsq x := mul_nonneg (by norm_num) (le_min (by linarith) (by norm_num))
  unfold edgeCharge
  linarith [mul_nonneg (sub_nonneg.mpr hm) hh]

theorem boundary_charge {l a q : ℝ} (hl : 1 ≤ l) (ha : a ≤ 120)
    (hc : a > 90 → 2 + 2 * Real.sin ((a - 90) * Real.pi / 180) ≤ l ^ 2)
    (hq : q ≤ 2) : -100 * (l - 1) ≤ edgeCharge (l ^ 2) a q := by
  have hm : max 0 q ≤ 2 := max_le (by norm_num) hq
  have hh : 0 ≤ Hsq (l ^ 2) := mul_nonneg (by norm_num) (le_min (by nlinarith) (by norm_num))
  have hh' := mul_nonneg (sub_nonneg.mpr hm) hh
  have h := boundary_loss_bound hl
  unfold Hsq at h
  unfold Hsq at hh'
  unfold edgeCharge Hsq pFn
  split
  · rename_i ho
    have hg := gPlus_chord (t := a - 90) (by linarith) (by linarith)
    have hs : 2 * Real.sin ((a - 90) * Real.pi / 180) ≤ min 1 (max 0 (l ^ 2 - 2)) := by
      apply le_min
      · have hp := Real.pi_pos
        have hu : (a - 90) * Real.pi / 180 ≤ Real.pi / 6 := by nlinarith
        have hn : 0 ≤ (a - 90) * Real.pi / 180 := by nlinarith
        have hh₁ := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hu
        rw [Real.sin_pi_div_six] at hh₁
        linarith
      · exact le_max_of_le_right (by linarith [hc ho])
    linarith
  · have hn : 0 ≤ min 1 (max 0 (l ^ 2 - 2)) := le_min (by norm_num) (le_max_left _ _)
    exact le_trans (by linarith : -100 * (l - 1) ≤
      (1 - max 0 q) * (15 * min (l ^ 2 - 1) 1)) (le_add_of_nonneg_right (gPlus_nonneg _))

/-- Every edge occurrence is assigned either a side of an interior pair or
a single boundary link. The bijection accounts for all three sides per face. -/
theorem disk_sum {F I B : Type*} [Fintype F] [Fintype I] [Fintype B]
    (e : (F × Fin 3) ≃ ((I × Bool) ⊕ B))
    (charge : ((I × Bool) ⊕ B) → ℝ) (Q area : F → ℝ) (len : B → ℝ)
    (face : ∀ f, Q f + ∑ j, charge (e (f, j)) ≤ 100 * (area f - 1))
    (pair : ∀ i, 0 ≤ charge (.inl (i, true)) + charge (.inl (i, false)))
    (wall : ∀ b, -100 * (len b - 1) ≤ charge (.inr b)) :
    ∑ f, Q f ≤ 100 * ((∑ f, (area f - 1)) + ∑ b, (len b - 1)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun f _ => face f)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have he := Equiv.sum_comp e charge
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type] at he
  simp only [Fintype.sum_bool] at he
  have hi := Finset.sum_nonneg (s := Finset.univ) (fun i _ => pair i)
  have hw := Finset.sum_le_sum (s := Finset.univ) (fun b _ => wall b)
  rw [← Finset.mul_sum] at hw
  linarith

/-- Data from one triangle at a side of squared length x. -/
structure SideData (x : ℝ) where
  angle : ℝ
  q : ℝ
  angle_le : angle ≤ 120
  weight_le : q ≤ 2
  cosine : angle > 90 → 2 + 2 * Real.sin ((angle - 90) * Real.pi / 180) ≤ x

noncomputable def SideData.cost {x : ℝ} (d : SideData x) :=
  edgeCharge x d.angle d.q

/-- Equation (3.3) from the local triangle inequality (3.5) with the
incidence bijection, Delaunay angles and edge weights supplied explicitly. -/
theorem lemma_3_1_eq_3_3 {F I B : Type*} [Fintype F] [Fintype I] [Fintype B]
    (e : (F × Fin 3) ≃ ((I × Bool) ⊕ B))
    (Q area : F → ℝ) (x : I → ℝ) (len : B → ℝ)
    (d : ∀ i, Bool → SideData (x i)) (w : ∀ b, SideData (len b ^ 2))
    (hx : ∀ i, 1 ≤ x i) (hl : ∀ b, 1 ≤ len b)
    (delaunay : ∀ i, (d i true).angle + (d i false).angle ≤ 180)
    (weights : ∀ i, (d i true).q + (d i false).q ≤ 2)
    (localBound : ∀ f, Q f + ∑ j, Sum.elim (fun p : I × Bool => (d p.1 p.2).cost)
      (fun b => (w b).cost) (e (f, j)) ≤ 100 * (area f - 1)) :
    ∑ f, Q f ≤ 100 * ((∑ f, (area f - 1)) + ∑ b, (len b - 1)) := by
  refine disk_sum e (Sum.elim (fun p => (d p.1 p.2).cost) (fun b => (w b).cost))
    Q area len localBound ?_ ?_
  · intro i
    exact interior_charge (hx i) (d i true).angle_le (d i false).angle_le (delaunay i)
      (d i true).cosine (d i false).cosine (d i true).weight_le (d i false).weight_le (weights i)
  · intro b
    exact boundary_charge (hl b) (w b).angle_le (w b).cosine (w b).weight_le

end ErdosOlerCore

#print axioms ErdosOlerCore.gPlus_chord
#print axioms ErdosOlerCore.interior_charge
#print axioms ErdosOlerCore.boundary_charge
#print axioms ErdosOlerCore.disk_sum
#print axioms ErdosOlerCore.lemma_3_1_eq_3_3
