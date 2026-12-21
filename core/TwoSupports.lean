import WallDescent

/-! A small lift off the wall forces two, not just one, contact constraints.
Tilt the downward velocity both ways so that a blocking neighbor has to
belong to the corresponding side of the same ordered wall list. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
open Finset
variable {m n k N : ℕ} {L : ℝ} {P : Normalized m L}

theorem tilt_blocker {x y : ℝ} (e : x^2+y^2=1) (lo : -(1/4) < y)
    (b : Real.sqrt 15 * y < x) : 0 < x ∧ y < 1/4 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)
  have hp : 0 < Real.sqrt 15 := by positivity
  constructor
  · by_contra! hx
    have hy : y < 0 := neg_of_mul_neg_right (b.trans_le hx) hp.le
    have h1 := mul_lt_mul_of_pos_left lo hp
    have h2 : -x < Real.sqrt 15/4 := by linarith only [h1,b]
    nlinarith only [e,h,pow_lt_pow_left₀ h2 (neg_nonneg.mpr hx) (by decide : 2 ≠ 0),
      pow_lt_pow_left₀ (show -y < 1/4 by linarith only [lo]) (neg_nonneg.mpr hy.le) (by decide : 2 ≠ 0)]
  · by_contra! hy
    have hx : Real.sqrt 15/4 < x := by linarith only [mul_le_mul_of_nonneg_left hy hp.le,b]
    nlinarith only [e,h,pow_lt_pow_left₀ hx (by positivity : 0 ≤ Real.sqrt 15/4) (by decide : 2 ≠ 0),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hy 2]
#print axioms tilt_blocker

theorem Extremal.Critical.tilted (H : Extremal.Critical k N P)
    (i : Fin m) (hi : 0 < P.y i) (hs : P.y i < 1/4)
    (a : ℝ) (ha : a = 1 ∨ a = -1) :
    ∃ j, (P.x i-P.x j)^2+(P.y i-P.y j)^2 = 1 ∧
      0 < a * (P.x j - P.x i) ∧ P.y j < 1/2 := by
  obtain ⟨p,q,r,_,yp,_,yq,_,yr,peak,_⟩ := H.pins
  have hk : (6:ℝ) ≤ k := by exact_mod_cast H.large
  have hL : 4 < L := by linarith only [hk,H.small]
  have R := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have T := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)
  have hR : 1.7 < Real.sqrt 3 := by nlinarith only [R,Real.sqrt_nonneg 3]
  have hT : 3 < Real.sqrt 15 := by nlinarith only [T,Real.sqrt_nonneg 15]
  have hRT : Real.sqrt 3 < Real.sqrt 15 := by nlinarith only [R,hT]
  have hl : 1.7 * L < Real.sqrt 3 * L := mul_lt_mul_of_pos_right hR P.pos
  have hfree : ∀ j, j = p ∨ j = q ∨ j = r → j ∉ ({i} : Finset (Fin m)) := by
    intro j hj hji
    have e := mem_singleton.mp hji
    subst j
    rcases hj with e|e|e <;> subst i <;> linarith
  have proj : 0 ≤ (P.x i-L/2)*a+(P.y i-Real.sqrt 3*L/6)*(-Real.sqrt 15) := by
    have h₁ := mul_le_mul_of_nonneg_left hT.le
      (by linarith only [hl,hs,hL] : 0 ≤ Real.sqrt 3*L/6-P.y i)
    obtain ⟨x₁,x₂⟩ := P.x_bounds i
    rcases ha with rfl|rfl <;> linarith only [h₁,x₁,x₂,hl,hL,hs]
  obtain ⟨j,s,t,⟨hj,e⟩,drop⟩ := Active.blocking_normal peak hfree (singleton_nonempty _)
    a (-Real.sqrt 15) (by nlinarith only [T,sq_nonneg a]) (by rw [sum_singleton]; exact proj)
  have hji := mem_singleton.mp hj
  subst j
  rcases e with ((⟨hy,_⟩|⟨_,es,et⟩|⟨_,es,et⟩)|⟨j,_,he,es,et⟩)
  · exact (hi.ne' hy).elim
  · rw [es,et] at drop
    rcases ha with rfl|rfl <;> linarith only [drop,hRT,hR]
  · rw [es,et] at drop
    rcases ha with rfl|rfl <;> linarith only [drop,hRT,hR]
  · rw [es,et] at drop
    have b : Real.sqrt 15*(P.y j-P.y i) < a*(P.x j-P.x i) := by linarith only [drop]
    have e' : (a*(P.x j-P.x i))^2 + (P.y j-P.y i)^2 = 1 := by
      rcases ha with rfl|rfl <;> linarith only [he]
    obtain ⟨xp,ys⟩ := tilt_blocker e' (by linarith only [hs,(P.inside j).1]) b
    exact ⟨j,he,xp,by linarith only [hs,ys]⟩
#print axioms Extremal.Critical.tilted

theorem Normalized.Wall.both_links (W : P.Wall n) (H : Extremal.Critical k N P)
    (i : Fin n) (long : 1 < W.length i) :
    (P.y (W.site i.castSucc) = 0 ∨ 1/4 ≤ P.y (W.site i.castSucc)) ∧
    (P.y (W.site i.succ) = 0 ∨ 1/4 ≤ P.y (W.site i.succ)) := by
  constructor
  · by_contra! h
    obtain ⟨j,e,hx,hj⟩ := H.tilted _
      (lt_of_le_of_ne (P.inside _).1 (Ne.symm h.1)) h.2 1 (.inl rfl)
    obtain ⟨l,rfl⟩ := W.all j hj
    have hl : i.castSucc < l := W.mono.lt_iff_lt.mp (show P.x (W.site i.castSucc) < P.x (W.site l)
      by linarith only [hx])
    obtain ⟨t,ht,_,h₁⟩ := W.contact_consecutive hl e
    exact long.ne' (by rw [Fin.castSucc_injective _ ht,h₁])
  · by_contra! h
    obtain ⟨j,e,hx,hj⟩ := H.tilted _
      (lt_of_le_of_ne (P.inside _).1 (Ne.symm h.1)) h.2 (-1) (.inr rfl)
    obtain ⟨l,rfl⟩ := W.all j hj
    have hl : l < i.succ := W.mono.lt_iff_lt.mp (show P.x (W.site l) < P.x (W.site i.succ)
      by linarith only [hx])
    rw [sub_sq_comm (P.x (W.site i.succ)),sub_sq_comm (P.y (W.site i.succ))] at e
    obtain ⟨t,_,ht,h₁⟩ := W.contact_consecutive hl e
    exact long.ne' (by rw [Fin.succ_injective _ ht,h₁])
#print axioms Normalized.Wall.both_links
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
