import ContactAssembly
import Component

/-! Vertical descent in a contact-maximizing packing.
The two ends of each gap strictly longer than one are separated
from the next such gap by a genuine zero-height wall contact. -/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
open Finset
variable {m n k N : ℕ} {L : ℝ} {P : Normalized m L}

theorem Extremal.Critical.descend (H : Extremal.Critical k N P)
    (i : Fin m) (hp : 0 < P.y i) (h : P.y i < 1/2) :
    ∃ j, (P.x i-P.x j)^2+(P.y i-P.y j)^2 = 1 ∧ P.y j < P.y i := by
  obtain ⟨p,q,r,_,yp,_,yq,_,yr,peak,_⟩ := H.pins
  have hk : (6:ℝ) ≤ k := by exact_mod_cast H.large
  have hL : Real.sqrt 3 < L := by
    have hr : Real.sqrt 3 < 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [hk,H.small,hr]
  have hl : 1/2 < Real.sqrt 3 * L / 6 := by
    linarith only [mul_lt_mul_of_pos_left hL (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hs : ∀ j, j = p ∨ j = q ∨ j = r → j ∉ ({i} : Finset (Fin m)) := by
    intro j hj hji
    have e := mem_singleton.mp hji
    subst j
    rcases hj with e|e|e <;> subst i <;> linarith
  obtain ⟨a,s,t,⟨ha,e⟩,drop⟩ := Active.blocking_normal peak hs (singleton_nonempty _)
    0 (-1) (by norm_num) (by rw [sum_singleton]; linarith only [h,hl])
  obtain rfl := mem_singleton.mp ha
  rcases e with ((⟨hy,_⟩|⟨_,_,et⟩|⟨_,_,et⟩)|⟨j,_,he,_,et⟩)
  · exact (hp.ne' hy).elim
  · linarith only [et,drop]
  · linarith only [et,drop]
  · exact ⟨j,he,by linarith only [et,drop]⟩
#print axioms Extremal.Critical.descend

namespace Normalized.Wall

theorem contact_consecutive (W : P.Wall n) {i j : Fin (n+1)} (h : i < j)
    (he : (P.x (W.site i)-P.x (W.site j))^2+(P.y (W.site i)-P.y (W.site j))^2 = 1) :
    ∃ a : Fin n, i = a.castSucc ∧ j = a.succ ∧ W.length a = 1 := by
  have hi : i.val < n := by omega
  let a : Fin n := ⟨i.val,hi⟩
  have ei : i = a.castSucc := rfl
  have ej : j = a.succ := by
    have h₀ : a.succ ≤ j := h
    by_contra ne
    have h₁ := lt_of_le_of_ne h₀ (Ne.symm ne)
    have h₂ : P.x (W.site a.succ) < P.x (W.site j) := W.mono h₁
    have g := P.strip_gap _ _ (W.low j) (W.low a.succ)
      (fun e => h₂.ne' (congrArg P.x e))
    rw [abs_of_pos (sub_pos.mpr h₂)] at g
    have g' : Real.sqrt 3 / 2 < P.x (W.site a.succ)-P.x (W.site i) := W.gap_gt a
    have hl : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have hh : 1 < P.x (W.site j) - P.x (W.site i) := by linarith only [g,g',hl]
    nlinarith only [hh,he,sq_nonneg (P.y (W.site i)-P.y (W.site j))]
  refine ⟨a,ei,ej,?_⟩
  have ht := W.pythagoras a
  unfold gap at ht
  rw [← ei,← ej] at ht
  nlinarith only [ht,he,W.length_ge a]
#print axioms contact_consecutive

theorem pin_between (W : P.Wall n) (H : Extremal.Critical k N P)
    {i j : Fin n} (hij : i < j) (hi : 1 < W.length i) (hj : 1 < W.length j) :
    ∃ a : Fin (n+1), i.succ ≤ a ∧ a ≤ j.castSucc ∧ P.y (W.site a) = 0 := by
  have h : i.succ ≤ j.castSucc := hij
  obtain ⟨a,ha,hmin⟩ := exists_min_image (Icc i.succ j.castSucc)
    (fun l => P.y (W.site l)) ⟨i.succ,mem_Icc.mpr ⟨le_rfl,h⟩⟩
  obtain ⟨il,lj⟩ := mem_Icc.mp ha
  refine ⟨a,il,lj,?_⟩
  by_contra hn
  obtain ⟨b,e,lt⟩ := H.descend _ (lt_of_le_of_ne (P.inside _).1 (Ne.symm hn)) (W.low a)
  obtain ⟨c,rfl⟩ := W.all b (lt.trans (W.low a))
  have nc : c ∉ Icc i.succ j.castSucc := fun hc => lt.not_ge (hmin c hc)
  rw [mem_Icc] at nc
  by_cases ca : c < a
  · rw [sub_sq_comm (P.x (W.site a)),sub_sq_comm (P.y (W.site a))] at e
    obtain ⟨t,ct,at',ht⟩ := W.contact_consecutive ca e
    have e' : i = t := by
      rw [ct] at nc
      rw [at'] at il lj
      change ¬(i.val+1 ≤ t.val ∧ t.val ≤ j.val) at nc
      change i.val+1 ≤ t.val+1 at il
      change t.val+1 ≤ j.val at lj
      exact Fin.ext (by omega)
    exact hi.ne' (by rw [e']; exact ht)
  · have ac : a < c := lt_of_le_of_ne (le_of_not_gt ca) (by rintro rfl; exact lt_irrefl _ lt)
    obtain ⟨t,at',ct,ht⟩ := W.contact_consecutive ac e
    have e' : j = t := by
      rw [ct] at nc
      rw [at'] at il lj
      change ¬(i.val+1 ≤ t.val+1 ∧ t.val+1 ≤ j.val) at nc
      change i.val+1 ≤ t.val at il
      change t.val ≤ j.val at lj
      exact Fin.ext (by omega)
    exact hj.ne' (by rw [e']; exact ht)
#print axioms pin_between
end Normalized.Wall
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
