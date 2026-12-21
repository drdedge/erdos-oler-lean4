import Collapse

/-! On a compressed wall with all lifts collapsing, every wide gap
requires a contact pointing into it from the intervening flat tail. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
open Finset
variable {m n k N : ℕ} {L : ℝ} {P : Normalized m L}

theorem Extremal.Critical.barrier (H : Extremal.Critical k N P)
    (u v : Fin m) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (pos : 0 < P.y u) (low : P.y u < 1/2)
    (tiny : ∀ j, P.y j < 1/2 → 16*k*P.y j < 1)
    (hx : s*P.x u ≤ s*P.x v)
    (endpt : ∃ j, 1 < s*P.x j-s*P.x v)
    (cut : ∀ j, P.y j < 1/2 → s*P.x v < s*P.x j → 1 < s*P.x j-s*P.x v) :
    ∃ i j, s*P.x u < s*P.x i ∧ s*P.x i ≤ s*P.x v ∧ P.y i = 0 ∧
      1/2 ≤ P.y j ∧ P.y j < 1 ∧ s*P.x i < s*P.x j ∧
      (P.x i-P.x j)^2+P.y j^2 = 1 := by
  let S := P.strip.filter (fun l => 0 < P.y l ∧ s*P.x l ≤ s*P.x v)
  obtain ⟨l,hl,hmax⟩ := exists_max_image S (fun l => s*P.x l)
    ⟨u,mem_filter.mpr ⟨(P.mem_strip _).mpr low,pos,hx⟩⟩
  obtain ⟨hl',pl,lx⟩ := mem_filter.mp hl
  obtain ⟨i,j,hi,hv,il,jh,hij,e⟩ := H.collapse _ v s hs pl
    (tiny _ ((P.mem_strip _).mp hl')) lx endpt cut
  have h0 : P.y i = 0 := by
    by_contra ne
    exact hi.not_ge (hmax i (mem_filter.mpr
      ⟨(P.mem_strip _).mpr il,lt_of_le_of_ne (P.inside _).1 (Ne.symm ne),hv⟩))
  rw [h0,zero_sub,neg_sq] at e
  have ne : P.x i-P.x j ≠ 0 := by
    intro eq
    rw [sub_eq_zero.mp eq] at hij
    exact lt_irrefl _ hij
  refine ⟨i,j,(hmax u (mem_filter.mpr ⟨(P.mem_strip _).mpr low,pos,hx⟩)).trans_lt hi,
    hv,h0,jh,?_,hij,e⟩
  nlinarith only [e,sq_pos_of_ne_zero ne]
#print axioms Extremal.Critical.barrier

theorem Normalized.Wall.gap_barrier (W : P.Wall n) (H : Extremal.Critical k N P)
    (hw : L < n) (t : Fin n) (gap : 1 < W.gap t)
    (tiny : ∀ j, P.y j < 1/2 → 16*k*P.y j < 1) :
    ∃ i j, P.y i = 0 ∧ 1/2 ≤ P.y j ∧ P.y j < 1 ∧ (P.x i-P.x j)^2+P.y j^2 = 1 ∧
      ((P.x i ≤ P.x (W.site t.castSucc) ∧ P.x i < P.x j) ∨
       (P.x (W.site t.succ) ≤ P.x i ∧ P.x j < P.x i)) := by
  obtain ⟨u,low,pos⟩ : ∃ u, P.y u < 1/2 ∧ 0 < P.y u := by
    by_contra! h
    have g (i : Fin n) : 1 ≤ W.gap i := by
      have zero (j) := le_antisymm (h (W.site j) (W.low j)) (P.inside _).1
      have e := W.pythagoras i
      rw [zero i.succ,zero i.castSucc] at e
      nlinarith only [e,W.length_ge i,W.gap_gt i,Real.sqrt_nonneg 3]
    have sum := sum_le_sum (s := univ) (fun i _ => g i)
    rw [W.gap_sum] at sum
    exact hw.not_ge (by simpa using sum)
  unfold Normalized.Wall.gap at gap
  by_cases hx : P.x u ≤ P.x (W.site t.castSucc)
  · have cut (j) (hj : P.y j < 1/2) (h : 1*P.x (W.site t.castSucc) < 1*P.x j) :
        1 < 1*P.x j-1*P.x (W.site t.castSucc) := by
      have a := le_of_not_gt fun hr => hj.not_ge (W.between t j (by linarith only [h]) hr)
      linarith only [a,gap]
    obtain ⟨i,j,_,hv,hi,hj,hj',hij,e⟩ := H.barrier _ (W.site t.castSucc) 1 (.inl rfl) pos low tiny
      (by simpa using hx) ⟨W.site t.succ,by linarith only [gap]⟩ cut
    exact ⟨i,j,hi,hj,hj',e,.inl ⟨by linarith only [hv],by linarith only [hij]⟩⟩
  · have ub := le_of_not_gt fun hr => low.not_ge (W.between t u (lt_of_not_ge hx) hr)
    have cut (j) (hj : P.y j < 1/2) (h : -1*P.x (W.site t.succ) < -1*P.x j) :
        1 < -1*P.x j- -1*P.x (W.site t.succ) := by
      have a := le_of_not_gt fun hl => hj.not_ge (W.between t j hl (by linarith only [h]))
      linarith only [a,gap]
    obtain ⟨i,j,_,hv,hi,hj,hj',hij,e⟩ := H.barrier _ (W.site t.succ) (-1) (.inr rfl) pos low tiny
      (by linarith only [ub]) ⟨W.site t.castSucc,by linarith only [gap]⟩ cut
    exact ⟨i,j,hi,hj,hj',e,.inr ⟨by linarith only [hv],by linarith only [hij]⟩⟩
#print axioms Normalized.Wall.gap_barrier
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
