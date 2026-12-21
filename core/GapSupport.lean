import TwoSupports
import StripGap

/-! A wide gap must have an off-strip support on its outward end,
unless the gap straddles the midline. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
open Finset
variable {m n k N : ℕ} {L : ℝ} {P : Normalized m L}

theorem Extremal.Critical.outward (H : Extremal.Critical k N P)
    (u v : Fin m) (s : ℝ) (hs : s = 1 ∨ s = -1) (h : P.y u = 0)
    (out : 0 ≤ s*(P.x u-L/2)) (gap : 1 < s*(P.x v-P.x u)) :
    ∃ j, (P.x u-P.x j)^2+(P.y u-P.y j)^2 = 1 ∧ 0 < s*(P.x j-P.x u) := by
  obtain ⟨p,q,r,xp,_,xq,_,_,yr,peak,_⟩ := H.pins
  have hL := P.pos
  have hr : 0 < Real.sqrt 3 := by positivity
  obtain ⟨vl,vr⟩ := P.x_bounds v
  have ul : 0 < P.x u := by rcases hs with rfl|rfl <;> linarith only [out,gap,vl,hL]
  have ur : P.x u < L := by rcases hs with rfl|rfl <;> linarith only [out,gap,vr,hL]
  have free : ∀ j, j = p ∨ j = q ∨ j = r → j ∉ ({u} : Finset (Fin m)) := by
    intro j e hj
    obtain rfl := mem_singleton.mp hj
    rcases e with rfl|rfl|rfl <;> linarith only [xp,xq,yr,h,ul,ur,mul_pos hr hL]
  obtain ⟨a,b,c,⟨ha,e⟩,drop⟩ := Active.blocking_normal peak free (singleton_nonempty _)
    s 0 (by rcases hs with rfl|rfl <;> norm_num) (by rw [sum_singleton]; linarith only [out])
  obtain rfl := mem_singleton.mp ha
  rcases e with ((⟨_,ez,_⟩|⟨el,_⟩|⟨er,_⟩)|⟨j,_,he,es,et⟩)
  · rw [ez] at drop; linarith only [drop]
  · linarith only [h,el,mul_pos hr ul]
  · linarith only [h,er,mul_pos hr (sub_pos.mpr ur)]
  · rw [es] at drop
    exact ⟨j,he,by linarith only [drop]⟩
#print axioms Extremal.Critical.outward

theorem Normalized.Wall.outward_high (W : P.Wall n) (H : Extremal.Critical k N P)
    (i : Fin n) (g : 1 < W.gap i)
    (hl : P.y (W.site i.castSucc) = 0) (hr : P.y (W.site i.succ) = 0)
    (side : L/2 ≤ P.x (W.site i.castSucc) ∨ P.x (W.site i.succ) ≤ L/2) :
    ∃ j, 1/2 ≤ P.y j ∧ P.x (W.site i.castSucc) < P.x j ∧ P.x j < P.x (W.site i.succ) ∧
      ((P.x (W.site i.castSucc)-P.x j)^2+P.y j^2 = 1 ∨
       (P.x (W.site i.succ)-P.x j)^2+P.y j^2 = 1) := by
  unfold gap at g
  rcases side with e|e
  · obtain ⟨j,hx,hj⟩ := H.outward _ (W.site i.succ) 1 (.inl rfl) hl
      (by linarith only [e]) (by linarith only [g])
    rw [hl,zero_sub,neg_sq] at hx
    have a : P.x (W.site i.castSucc) < P.x j := by linarith only [hj]
    have b : P.x j < P.x (W.site i.succ) := by nlinarith only [hx,g,sq_nonneg (P.y j)]
    exact ⟨j,W.between i j a b,a,b,.inl hx⟩
  · obtain ⟨j,hx,hj⟩ := H.outward _ (W.site i.castSucc) (-1) (.inr rfl) hr
      (by linarith only [e]) (by linarith only [g])
    rw [hr,zero_sub,neg_sq] at hx
    have a : P.x (W.site i.castSucc) < P.x j := by nlinarith only [hx,g,sq_nonneg (P.y j)]
    have b : P.x j < P.x (W.site i.succ) := by linarith only [hj]
    exact ⟨j,W.between i j a b,a,b,.inr hx⟩
#print axioms Normalized.Wall.outward_high
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
