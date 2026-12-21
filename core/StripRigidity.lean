import StripGap

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
open OMA.S_wp_erdos_oler_conjecture Finset
variable {m n k : ℕ} {L : ℝ} {P : Normalized m L}

theorem Wall.deep_gap (W : P.Wall n) (hk : 4 ≤ k) (hm : m = k*(k+1)/2-1)
    (hL : L < (k:ℝ)-1)
    (small : ∀ a : ℝ, 0 ≤ a → Packs ((k-1)*((k-1)+1)/2-1) a →
      2*(((k-1:ℕ):ℝ)-1)+2*Real.sqrt 3 ≤ a) :
    let δ := (k:ℝ)-1-L
    ∃ i : Fin n, Real.sqrt (1+6*δ-3*δ^2) ≤ W.gap i := by
  intro δ
  obtain ⟨_,_,u,lo,hi,_⟩ := W.forced_gap hk hm hL small
  have hu : u ∈ univ \ P.strip := mem_sdiff.mpr ⟨mem_univ _,fun h =>
    not_lt.mpr lo ((P.mem_strip u).mp h)⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image (univ \ P.strip) P.y ⟨u,hu⟩
  have jl : 1/2 ≤ P.y j := le_of_not_gt fun h => (mem_sdiff.mp hj).2 ((P.mem_strip j).mpr h)
  have jh : P.y j < Real.sqrt 3/2 := (hmin u hu).trans_lt hi
  let b := 2*P.y j/Real.sqrt 3
  have hr : 0 < Real.sqrt 3 := by positivity
  have hb : b ≤ 1-δ := by
    by_contra! h
    have hh : L-(0+b+0) < ((k-1:ℕ):ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
      unfold δ at h
      linarith only [h]
    have hs := Extremal.coupled_strip_count_of_lt hm (by omega : 2 ≤ k-1) (by omega)
      small P.sep 0 b 0 hh
    rw [Extremal.strip_step_arithmetic (by omega)] at hs
    refine (Nat.not_succ_le_self k) (hs.trans ((card_le_card ?_).trans (P.count_bounds hk hm hL).2))
    intro l hl
    by_contra he
    have hl' := hmin l (mem_sdiff.mpr ⟨mem_univ _,he⟩)
    rcases (mem_filter.mp hl).2 with hl|hl|hl
    · exact not_lt.mpr (sub_nonneg.mpr ((div_le_iff₀ hr).mpr
        (by linarith only [(P.inside l).2.1]))) hl
    · exact not_lt.mpr (div_le_div_of_nonneg_right (by linarith only [hl']) hr.le) hl
    · have hx := mul_neg_of_neg_of_pos hl hr
      simp only [sub_mul,div_mul_cancel₀ _ hr.ne'] at hx
      linarith only [hx,(P.inside l).2.2]
  obtain ⟨i,_,il,ir⟩ := W.wide_gap _ jl jh
  have hy := (div_le_iff₀ hr).mp hb
  have sq := pow_le_pow_left₀ (by linarith only [jl]) hy 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at sq
  have hx (a : Fin (n+1)) : 1+6*δ-3*δ^2 ≤ (2*(P.x j-P.x (W.site a)))^2 := by
    have e : j ≠ W.site a := fun h => by rw [h] at jl; linarith only [jl,W.low a]
    have v := pow_le_pow_left₀ (show 0 ≤ P.y j-P.y (W.site a) by linarith only [jl,W.low a])
      (sub_le_self _ (P.inside (W.site a)).1) 2
    linarith only [v,P.sep _ _ e,sq]
  refine ⟨i,?_⟩
  have a := Real.sqrt_le_iff.mpr ⟨by linarith only [il],hx i.castSucc⟩
  have c := Real.sqrt_le_iff.mpr ⟨by linarith only [ir],
    show 1+6*δ-3*δ^2 ≤ (2*(P.x (W.site i.succ)-P.x j))^2 by linarith only [hx i.succ]⟩
  unfold gap
  linarith only [a,c]
#print axioms Wall.deep_gap

theorem Wall.height_for_gap (W : P.Wall n) (j : Fin n) {a : ℝ} (ha : a ≤ W.gap j) :
    let δ := (n:ℝ)-L+(a-1)
    Real.sqrt (δ-δ^2/4) ≤ ∑ i, P.y (W.site i) := by
  intro δ
  let Ysite := fun i => P.y (W.site i)
  let Y := ∑ i, Ysite i
  have nn (i) : 0 ≤ Ysite i := (P.inside _).1
  have hY : 0 ≤ Y := Finset.sum_nonneg fun i _ => nn i
  apply Real.sqrt_le_iff.mpr ⟨hY,?_⟩
  by_contra! small
  change Y^2 < δ-δ^2/4 at small
  have single (i) : Ysite i ≤ Y :=
    Finset.single_le_sum (f := Ysite) (fun j _ => nn j) (Finset.mem_univ i)
  have link (i : Fin n) :
      (2-δ/2)*(1-W.gap i+(if i = j then a-1 else 0)) ≤ Y*(Ysite i.succ+Ysite i.castSucc) := by
    have hδ : 0 ≤ 2-δ/2 := by nlinarith only [small,sq_nonneg Y,sq_nonneg (δ-4)]
    by_cases h : i = j
    · rw [ite_eq_left h,h]
      exact (mul_nonpos_of_nonneg_of_nonpos hδ (by linarith only [ha])).trans
        (mul_nonneg hY (add_nonneg (nn j.succ) (nn j.castSucc)))
    rw [ite_eq_right h,add_zero]
    let g := W.gap i
    let t := Ysite i.succ - Ysite i.castSucc
    have h₁ : 1 ≤ g^2+t^2 := by
      unfold t g Ysite
      nlinarith only [W.pythagoras i,W.length_ge i]
    have h₂ : 0 < g := by unfold g; linarith only [W.gap_gt i,Real.sqrt_nonneg 3]
    have h₃ : |t| ≤ Y := abs_le.mpr
      ⟨by unfold t; linarith only [nn i.succ,single i.castSucc],
       by unfold t; linarith only [nn i.castSucc,single i.succ]⟩
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
    rw [sq_abs] at h₄
    have h₅ : 1-δ/2 < g := by
      by_contra! h
      nlinarith only [pow_le_pow_left₀ h₂.le h 2,small,h₁,h₄]
    change (2-δ/2)*(1-g) ≤ _
    have hi : t^2 ≤ Y*(Ysite i.succ+Ysite i.castSucc) := by
      unfold t
      nlinarith only [mul_le_mul_of_nonneg_right (single i.succ) (nn i.succ),
        mul_le_mul_of_nonneg_right (single i.castSucc) (nn i.castSucc),
        mul_nonneg (nn i.succ) (nn i.castSucc)]
    by_cases hg : g ≤ 1
    · linarith only [hi,h₁,mul_le_mul_of_nonneg_right h₅.le (sub_nonneg.mpr hg)]
    · exact (mul_nonpos_of_nonneg_of_nonpos hδ (by linarith only [hg])).trans
        (mul_nonneg hY (add_nonneg (nn i.succ) (nn i.castSucc)))
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => link i
  unfold Ysite at sum
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,W.gap_sum,
    ← Finset.mul_sum,W.height_sum] at sum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at sum
  change (2-δ/2)*δ ≤ Y*(2*Y) at sum
  linarith only [sum,small]
#print axioms Wall.height_for_gap

theorem Wall.deep_mass (W : P.Wall n) (hk : 4 ≤ k) (hm : m = k*(k+1)/2-1)
    (hL : L < (k:ℝ)-1) (hn : n+1=k)
    (small : ∀ a : ℝ, 0 ≤ a → Packs ((k-1)*((k-1)+1)/2-1) a →
      2*(((k-1:ℕ):ℝ)-1)+2*Real.sqrt 3 ≤ a) :
    let δ := (k:ℝ)-1-L
    let e := δ + (Real.sqrt (1+6*δ-3*δ^2)-1)
    Real.sqrt (e-e^2/4) ≤ ∑ i, P.y (W.site i) := by
  intro δ e
  obtain ⟨i,h⟩ := W.deep_gap hk hm hL small
  have hn' : (n:ℝ)+1=k := by exact_mod_cast hn
  have eq : e = (n:ℝ)-L+(Real.sqrt (1+6*δ-3*δ^2)-1) := by unfold e δ; linarith only [hn']
  rw [eq]
  exact W.height_for_gap i h
#print axioms Wall.deep_mass
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
