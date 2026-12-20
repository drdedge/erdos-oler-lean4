import Reduction

/-! Five centres in the inset triangle. Cut the three corner triangles off at
altitude √3. If the full altitude is less than 2√3, each of the four regions
has diameter strictly less than two. -/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3

open OMA.S_wp_erdos_oler_conjecture

/-- Two triples of nonnegative wall distances in the same region differ
by less than the cutting height in each coordinate. -/
theorem five_wall_pigeonhole (x y z : Fin 5 → ℝ) (r : ℝ)
    (h : ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ x i + y i + z i < 2*r) :
    ∃ i j, i ≠ j ∧ |x i - x j| < r ∧ |y i - y j| < r ∧ |z i - z j| < r := by
  let region (i : Fin 5) : Fin 4 :=
    if r ≤ x i then 0 else if r ≤ y i then 1 else if r ≤ z i then 2 else 3
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt region (by simp)
  refine ⟨i,j,hij,?_⟩
  obtain ⟨a,b,c,d⟩ := h i
  obtain ⟨e,f,g,k⟩ := h j
  simp only [region] at he
  simp only [abs_lt]
  split_ifs at he <;> try contradiction
  all_goals repeat' constructor
  all_goals linarith

#print axioms five_wall_pigeonhole

/-- For three differences summing to zero, some pair has the same sign,
so the remaining square bounds the sum of those two squares. -/
theorem five_wall_squares {x y z r : ℝ} (hs : x+y+z = 0)
    (hx : |x| < r) (hy : |y| < r) (hz : |z| < r) :
    x^2 + y^2 + z^2 < 2*r^2 := by
  have hpair : 0 ≤ x*y ∨ 0 ≤ y*z ∨ 0 ≤ z*x := by
    rcases le_total 0 x with a|a <;> rcases le_total 0 y with b|b <;>
      rcases le_total 0 z with c|c <;>
      first | exact .inl (mul_nonneg a b)
            | exact .inl (mul_nonneg_of_nonpos_of_nonpos a b)
            | exact .inr (.inl (mul_nonneg b c))
            | exact .inr (.inl (mul_nonneg_of_nonpos_of_nonpos b c))
            | exact .inr (.inr (mul_nonneg c a))
            | exact .inr (.inr (mul_nonneg_of_nonpos_of_nonpos c a))
  rcases hpair with h|h|h
  · rw [show z = -(x+y) by linarith] at hz ⊢
    nlinarith only [h, sq_lt_sq.mpr (hz.trans_le (le_abs_self _))]
  · rw [show x = -(y+z) by linarith] at hx ⊢
    nlinarith only [h, sq_lt_sq.mpr (hx.trans_le (le_abs_self _))]
  · rw [show y = -(z+x) by linarith] at hy ⊢
    nlinarith only [h, sq_lt_sq.mpr (hy.trans_le (le_abs_self _))]

#print axioms five_wall_squares

/-- The five-circle base case of the corner-occupied reduction. -/
theorem five_circles : H1 := by
  intro a ha hp
  obtain ⟨c,hdisk,hsep⟩ := hp
  have htwo : Packs 2 a := by
    let f : Fin 2 → Fin 5 := Fin.castLE (by decide)
    exact ⟨c ∘ f, fun i => hdisk (f i), fun i j hij =>
      hsep (f i) (f j) (fun he => hij (Fin.ext (congrArg (fun t : Fin 5 => t.val) he)))⟩
  have hap : 0 < a := by linarith [two_circles_side ha htwo, Real.sqrt_nonneg 3]
  by_contra! hlt
  let r := Real.sqrt 3
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have hrp : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  let x (i : Fin 5) := c i 1 - 1
  let y (i : Fin 5) := (r*c i 0 - c i 1 - 2)/2
  let z (i : Fin 5) := (r*a - r*c i 0 - c i 1 - 2)/2
  have hw (i : Fin 5) : 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ x i + y i + z i < 2*r := by
    obtain ⟨u,v,w⟩ := (closedBall_subset_eqTriangle_iff hap).mp (hdisk i)
    change a < 4 + 2*r at hlt
    change c i 1 + 2 ≤ r*c i 0 at v
    change c i 1 + r*c i 0 + 2 ≤ r*a at w
    dsimp only [x,y,z]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    nlinarith only [mul_lt_mul_of_pos_left hlt hrp, hr]
  obtain ⟨i,j,hij,hx,hy,hz⟩ := five_wall_pigeonhole x y z r hw
  have hsmall := five_wall_squares (by dsimp only [x,y,z]; ring) hx hy hz
  have he : (x i-x j)^2 + (y i-y j)^2 + (z i-z j)^2 = 3/2 * dist (c i) (c j)^2 := by
    rw [plane_dist_sq]
    dsimp only [x,y,z]
    linear_combination (c i 0 - c j 0)^2 / 2 * hr
  nlinarith only [he, hsmall, hr, hsep i j hij]

#print axioms five_circles

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
