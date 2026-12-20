import CornerStrip

/-! Section 2.1. Reflect across the base, retaining only one copy of a
site in the open strip. The four outside strips inherit the original walls. -/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3

noncomputable section

/-- The other diagonal of this rhombus has length √3 L. -/
def InRhombus (L x y : ℝ) : Prop :=
  |y| ≤ Real.sqrt 3*x ∧ |y| ≤ Real.sqrt 3*(L-x)

namespace Normalized

variable {m : ℕ} {L : ℝ} (P : Normalized m L)

/-- Original indices and reflected indices outside the open strip. -/
abbrev Copies := Fin m ⊕ ↥(P.stripᶜ : Finset (Fin m))

def X : P.Copies → ℝ := Sum.elim P.x (fun j => P.x j.val)
def Y : P.Copies → ℝ := Sum.elim P.y (fun j => -P.y j.val)

theorem copies_card : Fintype.card P.Copies + P.strip.card = 2*m := by
  have h : P.strip.card ≤ m := by simpa using Finset.card_le_univ P.strip
  simp only [Copies,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,Finset.card_compl]
  omega

#print axioms copies_card

theorem high (j : ↥(P.stripᶜ : Finset (Fin m))) : 1/2 ≤ P.y j.val :=
  le_of_not_gt (fun h => Finset.mem_compl.mp j.property ((P.mem_strip _).mpr h))

#print axioms high

theorem copies_inside (i : P.Copies) : InRhombus L (P.X i) (P.Y i) := by
  rcases i with i|j
  · change InRhombus L (P.x i) (P.y i)
    simpa only [InRhombus,abs_of_nonneg (P.inside i).1] using (P.inside i).2
  · change InRhombus L (P.x j.val) (-P.y j.val)
    simpa only [InRhombus,abs_neg,abs_of_nonneg (P.inside j.val).1] using (P.inside j.val).2

#print axioms copies_inside

theorem cross_sep (i : Fin m) (j : ↥(P.stripᶜ : Finset (Fin m))) :
    1 ≤ (P.x i - P.x j.val)^2 + (P.y i - -P.y j.val)^2 := by
  by_cases he : i = j.val
  · rw [he]
    nlinarith only [P.high j]
  · nlinarith only [P.sep i j.val he, mul_nonneg (P.inside i).1 (P.inside j.val).1]

#print axioms cross_sep

theorem copies_sep (i j : P.Copies) (h : i ≠ j) :
    1 ≤ (P.X i-P.X j)^2 + (P.Y i-P.Y j)^2 := by
  rcases i with i|i <;> rcases j with j|j
  · exact P.sep i j (fun e => h (congrArg Sum.inl e))
  · exact P.cross_sep i j
  · change 1 ≤ (P.x i.val-P.x j)^2 + (-P.y i.val - P.y j)^2
    nlinarith only [P.cross_sep j i]
  · change 1 ≤ (P.x i.val-P.x j.val)^2 + (-P.y i.val - -P.y j.val)^2
    have hn : i.val ≠ j.val := fun e => h (congrArg Sum.inr (Subtype.ext e))
    nlinarith only [P.sep _ _ hn]

#print axioms copies_sep

/-- On the opposite half, distance to the inclined line is at least √3/2
except at the shared corner. -/
theorem opposite_height (i : Fin m) (hi : P.x i ≠ 0) :
    Real.sqrt 3 / 2 ≤ (Real.sqrt 3*P.x i + P.y i)/2 := by
  obtain ⟨j,hx,hy⟩ := P.left
  have hn : i ≠ j := fun e => hi (e.symm ▸ hx)
  have hd := P.sep i j hn
  rw [hx,hy,sub_zero,sub_zero] at hd
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨u,v,_⟩ := P.inside i
  have sq : 3 ≤ (Real.sqrt 3*P.x i + P.y i)^2 := by
    have ht := mul_nonneg u (sub_nonneg.mpr v)
    have hq := congrArg (fun z : ℝ => z * P.x i^2) hr
    nlinarith only [hd,ht,hq]
  nlinarith only [sq,hr,Real.sqrt_nonneg 3,u,v]

#print axioms opposite_height


/-- Original points in the mirror strip do not have separate reflections.
On the outer strips, this convention affects only a mirror endpoint. -/
def lower (i : Fin m) : P.Copies :=
  if h : i ∈ (P.stripᶜ : Finset (Fin m)) then .inr ⟨i,h⟩ else .inl i

theorem x_lower (i : Fin m) : P.X (P.lower i) = P.x i := by
  unfold lower
  split <;> rfl

#print axioms x_lower

theorem y_lower (i : Fin m) (hi : P.tilt.y i < 1/2) : P.Y (P.lower i) = -P.y i := by
  unfold lower
  split
  · rfl
  · rename_i h
    have hm : i ∈ P.strip := by simpa using h
    have hy := (P.strip_intersection i ((P.mem_strip _).mp hm) hi).2
    change P.y i = -P.y i
    rw [hy,neg_zero]

#print axioms y_lower

theorem upper_strip (j : P.Copies) :
    (Real.sqrt 3*P.X j - P.Y j)/2 < 1/2 ↔
      ∃ i, P.tilt.y i < 1/2 ∧ Sum.inl i = j := by
  rcases j with i|j
  · simp only [Sum.inl.injEq, exists_eq_right]
    rfl
  · have hn : P.x j.val ≠ 0 := by
      intro h
      have hb := (P.inside j.val).2.1
      rw [h,mul_zero] at hb
      linarith [P.high j]
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hr : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
    constructor
    · intro h
      change (Real.sqrt 3*P.x j.val - -P.y j.val)/2 < 1/2 at h
      linarith only [hr,h,P.opposite_height j.val hn]
    · rintro ⟨_,_,h⟩
      contradiction

#print axioms upper_strip

theorem lower_strip (j : P.Copies) :
    (Real.sqrt 3*P.X j + P.Y j)/2 < 1/2 ↔
      ∃ i, P.tilt.y i < 1/2 ∧ P.lower i = j := by
  constructor
  · rcases j with i|j
    · change (Real.sqrt 3*P.x i + P.y i)/2 < 1/2 → _
      intro h
      have hx : P.x i = 0 := by
        by_contra hn
        have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hr : 1 < Real.sqrt 3 := by nlinarith only [hs,Real.sqrt_nonneg 3]
        linarith only [hr,h,P.opposite_height i hn]
      have hy : P.y i = 0 := by
        obtain ⟨a,b,_⟩ := P.inside i
        rw [hx,mul_zero] at b
        exact le_antisymm b a
      refine ⟨i,?_,?_⟩
      · change (Real.sqrt 3*P.x i - P.y i)/2 < 1/2
        rw [hx,hy]; norm_num
      · have hi := (P.mem_strip i).mpr (by rw [hy]; norm_num)
        simp [lower,hi]
    · intro h
      refine ⟨j.val,?_,?_⟩
      · change (Real.sqrt 3*P.x j.val + -P.y j.val)/2 < 1/2 at h
        rw [← sub_eq_add_neg] at h
        exact h
      · simp only [lower, dite_eq_left j.property]
  · rintro ⟨i,hi,rfl⟩
    rw [P.x_lower, P.y_lower _ hi, ← sub_eq_add_neg]
    exact hi

#print axioms lower_strip

/-- The upper right and lower right statements follow by reversal of x. -/
theorem right_strips (j : P.Copies) :
    ((Real.sqrt 3*(L - P.X j) - P.Y j)/2 < 1/2 ↔
      ∃ i, P.reverse.tilt.y i < 1/2 ∧ Sum.inl i = j) ∧
    ((Real.sqrt 3*(L - P.X j) + P.Y j)/2 < 1/2 ↔
      ∃ i, P.reverse.tilt.y i < 1/2 ∧ P.lower i = j) := by
  rcases j with i|i
  · exact ⟨P.reverse.upper_strip (.inl i),P.reverse.lower_strip (.inl i)⟩
  · exact ⟨P.reverse.upper_strip (.inr i),P.reverse.lower_strip (.inr i)⟩

#print axioms right_strips

/-- For the unique short wall the reflected count is one vacancy in a k by k patch. -/
theorem square_count {k : ℕ} (hk : 4 ≤ k) (hm : m = k*(k+1)/2 - 1)
    (hc : P.strip.card + 1 = k) : Fintype.card P.Copies + 1 = k^2 := by
  have he : 2 * (k*(k+1)/2) = k*(k+1) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd k with h|h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h.add_one) _
  have hx := P.copies_card
  rw [Nat.mul_add, mul_one, ← sq] at he hm
  have hs : 16 ≤ k^2 := by nlinarith
  omega

#print axioms square_count

end Normalized
end
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
