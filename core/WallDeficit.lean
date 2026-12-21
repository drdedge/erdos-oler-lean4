import WallCounts

/-! The horizontal shortening along a full side is at most quadratic
in the available loss. This applies also when another side is short. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
variable {m n k : ℕ} {L : ℝ} {P : Normalized m L}

theorem Wall.shortening (W : P.Wall n) :
    (n : ℝ)-L ≤ 2*(∑ i, W.loss i)^2 := by
  let Y := ∑ i, P.y (W.site i)
  let r := Real.sqrt 3 - 1
  have hr : 0 < r := by
    unfold r
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hr' : r^2 * (1 + Real.sqrt 3/2) = 1 := by
    unfold r
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      congrArg (fun x : ℝ => x * Real.sqrt 3) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  have nn (i) : 0 ≤ P.y (W.site i) := (P.inside _).1
  have y2 (i) : P.y (W.site i)^2 ≤ Y * P.y (W.site i) := by
    have hi : P.y (W.site i) ≤ Y := Finset.single_le_sum (f := fun j => P.y (W.site j))
      (fun j _ => nn j) (Finset.mem_univ i)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hi (nn i)
  have link (i : Fin n) :
      1 - W.gap i ≤ r^2*Y*(P.y (W.site i.succ) + P.y (W.site i.castSucc)) := by
    have h := W.gap_gt i
    have ha : 1 + Real.sqrt 3/2 ≤ W.length i + W.gap i := by linarith [W.length_ge i]
    have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg r)
    rw [hr'] at hb
    have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ W.length i - W.gap i by
      nlinarith only [W.length_ge i,W.pythagoras i,
        sq_nonneg (P.y (W.site i.succ) - P.y (W.site i.castSucc))])
    have hd : (W.length i)^2 - (W.gap i)^2 ≤
        Y*(P.y (W.site i.succ) + P.y (W.site i.castSucc)) := by
      nlinarith only [W.pythagoras i,y2 i.succ,y2 i.castSucc,
        mul_nonneg (nn i.succ) (nn i.castSucc)]
    linarith only [W.length_ge i,hc,mul_le_mul_of_nonneg_left hd (sq_nonneg r)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => link i)
  rw [Finset.sum_sub_distrib,W.gap_sum,← Finset.mul_sum,W.height_sum] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  have hy : 0 ≤ Y := Finset.sum_nonneg fun i _ => nn i
  have hl : r*Y ≤ ∑ i, W.loss i := W.loss_sum
  change (n:ℝ)-L ≤ r^2*Y*(2*Y) at hs
  linarith only [hs,pow_le_pow_left₀ (mul_nonneg hr.le hy) hl 2]

#print axioms Wall.shortening

theorem deficit_bounds (P : Normalized m L) (hk : 4 ≤ k)
    (hm : m = k*(k+1)/2 - 1) (hL : L < (k:ℝ)-1) :
    let δ := (k:ℝ)-1-L
    let b := 1-δ*(2*k+1-δ)/2
    δ ≤ (Real.sqrt 3-1)*b ∧ δ ≤ 2*b^2 := by
  obtain ⟨Q,hq⟩ : ∃ Q : Normalized m L, Q.strip.card = k := by
    rcases P.counts hk hm hL with h|h|h|h
    · exact ⟨P,h.1⟩
    · exact ⟨P.tilt,h.2.1⟩
    · exact ⟨P,h.1⟩
    · exact ⟨P,h.1⟩
  obtain ⟨n,hc,⟨W⟩⟩ := Q.exists_wall
  have hn : (n:ℝ)+1 = k := by exact_mod_cast hc.symm.trans hq
  have hm' : 2*(m:ℝ)+2 = (k:ℝ)^2+k := by exact_mod_cast Rhombus.two_count hk hm
  intro δ b
  have hb : (∑ i, W.loss i) ≤ b := by
    unfold b δ
    linarith only [hm',W.budget]
  have hr : 0 < Real.sqrt 3 - 1 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (W.loss_bounds i).2)
  rw [Finset.sum_sub_distrib,W.gap_sum,← Finset.mul_sum] at hl
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => W.length_ge i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
  have hy : 0 ≤ ∑ i, W.loss i := le_trans (mul_nonneg hr.le
    (Finset.sum_nonneg fun i _ => (Q.inside (W.site i)).1)) W.loss_sum
  unfold δ
  constructor
  · linarith only [hn,ht,hl,mul_le_mul_of_nonneg_left hb hr.le]
  · linarith only [hn,W.shortening,pow_le_pow_left₀ hy hb 2]

#print axioms deficit_bounds
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
