import CentralArea
import TriangleWeights
namespace ErdosOlerCore.Central
open Real Set
noncomputable section

/-! Proposition 9.5. The rim estimates below use only the one-sided edge
bound in Section 3. The small-ear proof avoids an all-zero face hypothesis. -/

def charge (r θ : ℝ) := pFn (r^2) θ - Hsq (r^2)

theorem charge_bound {r : ℝ} (hr : 1 ≤ r) (θ : ℝ) :
    charge r θ ≤ 30 * min 1 (max 0 (r^2-2)) := by
  have h := pFn_le (r^2) θ
  unfold charge Hsq
  rcases le_total (r^2) 2 with ht | ht
  · rw [max_eq_left (by linarith : r^2-2 ≤ 0), min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
      at h ⊢
    rw [min_eq_left (by linarith : r^2-1 ≤ 1)]
    nlinarith
  · rw [min_eq_right (by linarith : 1 ≤ r^2-1)]
    linarith [min_le_left (1:ℝ) (max 0 (r^2-2))]

#print axioms charge_bound

theorem charge_length {r : ℝ} (hr : 1 ≤ r) (θ : ℝ) :
    charge r θ ≤ 100 * (r-1) := by
  have hn : 0 ≤ Hsq (r^2) := by
    unfold Hsq
    exact mul_nonneg (by norm_num) (le_min (by nlinarith) (by norm_num))
  unfold charge
  linarith [pFn_le (r^2) θ, boundary_loss_bound hr]

#print axioms charge_length

theorem charge_obtuse {r θ : ℝ} (hr : 1 ≤ r) (ht : 90 < θ) : charge r θ ≤ 0 := by
  unfold charge pFn Hsq
  rw [ite_eq_left ht]
  exact sub_nonpos.mpr ((neg_nonpos.mpr (gPlus_nonneg _)).trans
    (mul_nonneg (by norm_num) (le_min (by nlinarith) (by norm_num))))

#print axioms charge_obtuse

theorem charge_pair {r s d θ : ℝ} (φ : ℝ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hd : 1 ≤ d) (hlaw : r^2 = s^2 + d^2 - 2*s*d*cos (rad θ)) (ht : 60 ≤ θ) :
    charge r θ + charge s φ ≤ 100 * (s*d - 1) := by
  have hb := charge_bound hr θ
  have hc := charge_bound hs φ
  have hu : charge r θ ≤ 30 := by linarith [min_le_left (1:ℝ) (max 0 (r^2-2))]
  have hv : charge s φ ≤ 30 := by linarith [min_le_left (1:ℝ) (max 0 (s^2-2))]
  by_cases h : 1.6 ≤ s*d
  · linarith
  have hp : 1 ≤ s*d := by nlinarith
  have hprod : s^2+d^2-2 ≤ (s*d)^2 - 1 := by
    nlinarith [mul_nonneg (show 0 ≤ s^2-1 by nlinarith) (show 0 ≤ d^2-1 by nlinarith)]
  have hg : 30 * (s^2+d^2-2) ≤ 100 * (s*d-1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 1.6-s*d by linarith)]
  refine le_trans ?_ hg
  rcases le_total 2 (s^2) with h₁ | h₁
  · rw [max_eq_right (by linarith : 0 ≤ s^2-2)] at hc
    nlinarith [min_le_right (1:ℝ) (s^2-2)]
  rw [max_eq_left (by linarith : s^2-2 ≤ 0), min_eq_right (by norm_num : (0:ℝ) ≤ 1)] at hc
  rcases lt_or_ge 90 θ with h₂ | h₂
  · nlinarith [charge_obtuse hr h₂]
  have hcos : 0 ≤ cos (rad θ) := by
    apply cos_nonneg_of_mem_Icc
    unfold rad
    constructor <;> nlinarith [pi_pos]
  have he : max 0 (r^2-2) ≤ s^2+d^2-2 :=
    max_le (by nlinarith) (by linarith [mul_nonneg (by linarith : 0 ≤ s*d) hcos])
  linarith [min_le_right (1:ℝ) (max 0 (r^2-2))]

#print axioms charge_pair

def len (R a : ℝ) := 2 * R * sin (rad a)

/-- Cosine rule derived from the common sine-rule scale. -/
theorem cosine_rule {a b c : ℝ} (R : ℝ) (hs : a+b+c = 180) :
    (len R c)^2 = (len R a)^2 + (len R b)^2 - 2*len R a*len R b*cos (rad c) := by
  have he : rad c = π - (rad a + rad b) := by
    unfold rad
    linear_combination (π/180) * hs
  unfold len
  rw [he, sin_pi_sub, cos_pi_sub, sin_add, cos_add]
  linear_combination (2*R*sin (rad a))^2 * sin_sq_add_cos_sq (rad b) +
    (2*R*sin (rad b))^2 * sin_sq_add_cos_sq (rad a)

#print axioms cosine_rule

/-- The ear angles are labeled so β is the larger of the two angles on the base.
The parameter x is the squared length of the base, opposite the central angle a. -/
structure Ear (a x : ℝ) where
  ρ : ℝ
  β : ℝ
  γ : ℝ
  c : ℝ
  sum : β + γ + c = 180
  ordered : γ ≤ β
  βlo : 30 ≤ β
  γlo : 30 ≤ γ
  clo : 30 ≤ c
  delaunay : a + c ≤ 180
  unit₁ : 1 ≤ len ρ β
  unit₂ : 1 ≤ len ρ γ
  unit₃ : 1 ≤ len ρ c
  shared : (len ρ c)^2 = x

namespace Ear

variable {a x : ℝ} (e : Ear a x)

def rim := charge (len e.ρ e.β) e.β + charge (len e.ρ e.γ) e.γ

def surplus := bConst * sin (rad e.c) * (len e.ρ e.β * len e.ρ e.γ) - 1

include e in
theorem unit_base : 1 ≤ x := by
  rw [← e.shared]
  nlinarith [e.unit₃]

#print axioms unit_base

theorem angle_cap : e.c ≤ cap a x := by
  refine ear_le_cap ⟨by linarith [e.clo], by linarith [e.βlo, e.γlo, e.sum]⟩
    e.delaunay e.unit₁ e.unit₂ ?_
  exact e.shared.symm.trans (cosine_rule e.ρ e.sum)

#print axioms angle_cap

theorem small (h : e.c < 60) : e.rim ≤ 100 * e.surplus := by
  have ht : e.β ∈ Icc 60 120 := by
    constructor <;> linarith [e.sum, e.clo, e.γlo, e.ordered]
  have he := charge_pair e.γ e.unit₁ e.unit₂ e.unit₃
    (cosine_rule e.ρ (show e.γ + e.c + e.β = 180 by linarith [e.sum])) ht.1
  have hm := mul_le_mul_of_nonneg_right (sine_normalized ht)
    (mul_nonneg (by linarith [e.unit₂] : 0 ≤ len e.ρ e.γ) (by linarith [e.unit₃] : 0 ≤ len e.ρ e.c))
  unfold rim surplus
  unfold len at he hm ⊢
  linarith

#print axioms small

theorem interior (ha : a ≤ 120) :
    4 / 3 * (e.c - 60) + e.rim ≤ 100 * e.surplus + earPenalty (cap a x) := by
  refine ear_charge (cap_mem ha e.unit_base) e.angle_cap e.unit₁ e.unit₂ ?_ e.small
  intro _
  unfold rim
  linarith [charge_length e.unit₁ e.β, charge_length e.unit₂ e.γ]

#print axioms interior

end Ear

section Patch

variable {R a b c : ℝ} (u : Ear a (sqSide R a)) (v : Ear b (sqSide R b))
  (w : Ear c (sqSide R c))

/-- Total interior surplus of the central triangle and its three ears. -/
def patchSurplus :=
  normalizedArea R a b c - 1 + u.surplus + v.surplus + w.surplus

/-- Interior bound for Proposition 9.5. The central area is counted once. -/
theorem central_interior (hR : R ∈ Icc 0 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c = 180) :
    -40 + 4 / 3 * (u.c + v.c + w.c - 180) + (u.rim + v.rim + w.rim) ≤
      100 * patchSurplus u v w := by
  have h₁ := angle_lower hR ha u.unit_base
  have h₂ := angle_lower hR hb v.unit_base
  have h₃ := angle_lower hR hc w.unit_base
  have h := lemma_9_4 hR ha hb hc hs u.unit_base v.unit_base w.unit_base
  unfold patchSurplus
  linarith [u.interior (by linarith), v.interior (by linarith), w.interior (by linarith)]

#print axioms central_interior

/-- Proposition 9.5 from the geometric ear data and exterior summation.
The exterior inequality incorporates the corrected angle identity. -/
theorem prop_9_5 {E₀ Wstar : ℝ} (hR : R ∈ Icc 0 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c = 180)
    (hsplit : E₀ = patchSurplus u v w + Wstar)
    (hext : 4 / 3 * (360 - (u.c + v.c + w.c)) ≤ 100 * Wstar + (u.rim + v.rim + w.rim)) :
    2 ≤ E₀ := by
  by_contra! h
  exact prop_9_5_central_contradiction hsplit h rfl hext
    (central_interior u v w hR ha hb hc hs)

#print axioms prop_9_5

end Patch
end
end ErdosOlerCore.Central
