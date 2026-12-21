import Extremal

/-!
# Translated proper windows for real normalized packings

The window descent is inspired by @zxcipo753's public reduction #286895.
Here the selection and rescaling take place in the real packing, independently
of saturation, extremality or grid discretization. The normalization follows
Wang, Yue and Zeng as in Extremal.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open OMA.S_wp_erdos_oler_conjecture

lemma window_packs {m : ℕ} {x y : Fin m → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (inside : ∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3 * x i ∧ y i ≤ Real.sqrt 3 * (L-x i))
    (sep : ∀ i l, i ≠ l → 1 ≤ (x i-x l)^2+(y i-y l)^2) :
    Packs m (2*L+2*Real.sqrt 3) := by
  let p (i : Fin m) : EuclideanSpace ℝ (Fin 2) :=
    !₂[2*x i+Real.sqrt 3, 2*y i+1]
  refine ⟨p,?_,?_⟩
  · intro i
    apply (closedBall_subset_eqTriangle_iff (by positivity : 0 < 2*L+2*Real.sqrt 3)).mpr
    change 1 ≤ 2*y i+1 ∧ 2*y i+1+2 ≤ Real.sqrt 3 * (2*x i+Real.sqrt 3) ∧
      2*y i+1 + Real.sqrt 3 * (2*x i+Real.sqrt 3) + 2 ≤ Real.sqrt 3 * (2*L + 2*Real.sqrt 3)
    obtain ⟨a,b,c⟩ := inside i
    have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact ⟨by linarith only [a],by linarith only [b,hr],by linarith only [c,hr]⟩
  · intro i l ne
    have metric : dist (p i) (p l)^2 = 4*((x i-x l)^2+(y i-y l)^2) := by
      rw [plane_dist_sq]
      change (2*x i+Real.sqrt 3-(2*x l+Real.sqrt 3))^2 + (2*y i+1-(2*y l+1))^2 = _
      ring
    nlinarith only [metric,sep i l ne,dist_nonneg (x := p i) (y := p l)]
#print axioms window_packs

/-- Select a full smaller counterexample if the window bound fails.
The side may be negative, in which case no label can lie inside. -/
theorem proper_window {m j : ℕ} {x y : Fin m → ℝ} {L : ℝ} (hj : 2 ≤ j)
    (small : ∀ a : ℝ, 0 ≤ a → Packs (j*(j+1)/2-1) a → 2*((j:ℝ)-1)+2*Real.sqrt 3 ≤ a)
    (sep : ∀ i l, i ≠ l → 1 ≤ (x i-x l)^2+(y i-y l)^2) (hL : L < (j:ℝ)-1)
    (S : Finset (Fin m)) (a b : ℝ)
    (inside : ∀ i ∈ S, 0 ≤ y i-b ∧ y i-b ≤ Real.sqrt 3*(x i-a) ∧
      y i-b ≤ Real.sqrt 3*(L-(x i-a))) :
    S.card ≤ j*(j+1)/2-2 := by
  by_contra! bad
  have hn : 6 ≤ j*(j+1) := by nlinarith
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hpos : 0 ≤ L := by
    obtain ⟨u,v,w⟩ := inside i hi
    have hr : 0 < Real.sqrt 3 := by positivity
    exact nonneg_of_mul_nonneg_right (by linarith only [u,v,w]) hr
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (j*(j+1)/2-1)) ≤ Fintype.card ↥S by
      rw [Fintype.card_fin,Fintype.card_coe]; omega)
  have hp : Packs (j*(j+1)/2-1) (2*L+2*Real.sqrt 3) := by
    apply window_packs (x := fun t => x (f t)-a) (y := fun t => y (f t)-b) hpos
    · exact fun t => inside _ (f t).property
    · intro t u ne
      have htu : (f t).val ≠ (f u).val := fun e => ne (f.injective (Subtype.ext e))
      linarith only [sep _ _ htu]
  linarith only [small _ (by positivity) hp,hL]
#print axioms proper_window

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
