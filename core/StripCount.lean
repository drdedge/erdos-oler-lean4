import ProperWindow

/-!
# Coupled strip counts for a least failing index

The translated-window descent adapts the sibling idea of @zxcipo753 to
the real coordinates of Wang, Yue and Zeng. We count a single union of
three strips, so a corner covered by two strips contributes only once.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open OMA.S_wp_erdos_oler_conjecture Finset

variable {m j k : ℕ} {x y : Fin m → ℝ} {L : ℝ}

theorem strip_translate {X Y a b c : ℝ}
    (hx : a ≤ X-Y/Real.sqrt 3) (hy : b ≤ 2*Y/Real.sqrt 3)
    (hz : c ≤ L-(X-Y/Real.sqrt 3)-2*Y/Real.sqrt 3) :
    0 ≤ Y-Real.sqrt 3*b/2 ∧
    Y-Real.sqrt 3*b/2 ≤ Real.sqrt 3*(X-(a+b/2)) ∧
    Y-Real.sqrt 3*b/2 ≤ Real.sqrt 3*(L-(a+b+c)-(X-(a+b/2))) := by
  have hr : 0 < Real.sqrt 3 := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hx hr.le
  have h₂ := mul_le_mul_of_nonneg_right hy hr.le
  have h₃ := mul_le_mul_of_nonneg_right hz hr.le
  simp only [sub_mul,div_mul_cancel₀ _ hr.ne'] at h₁ h₂ h₃
  exact ⟨by linarith only [h₂],by linarith only [h₁],by linarith only [h₃]⟩
#print axioms strip_translate

theorem strip_card_arithmetic (hm : m = k*(k+1)/2-1) (hj : 2 ≤ j) (hjk : j ≤ k)
    {a b : ℕ} (hs : a+b=m) (hb : b ≤ j*(j+1)/2-2) :
    k*(k+1)/2 - j*(j+1)/2 + 1 ≤ a := by
  have : 6 ≤ j*(j+1) := by nlinarith
  have hprod : j*(j+1) ≤ k*(k+1) := Nat.mul_le_mul hjk (Nat.succ_le_succ hjk)
  omega
#print axioms strip_card_arithmetic

theorem strip_step_arithmetic (hk : 3 ≤ k) :
    k*(k+1)/2 - (k-1)*((k-1)+1)/2 + 1 = k+1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one]
  have h : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by ring
  change (n+1)*(n+1+1)/2 - n*(n+1)/2 + 1 = n+1+1
  omega
#print axioms strip_step_arithmetic

/-- The window may have any real side below the smaller critical value,
including negative side. The bound does not require positive thresholds. -/
theorem coupled_strip_count_of_lt (hm : m = k*(k+1)/2-1) (hj : 2 ≤ j) (hjk : j ≤ k)
    (small : ∀ a : ℝ, 0 ≤ a → Packs (j*(j+1)/2-1) a →
      2*((j:ℝ)-1)+2*Real.sqrt 3 ≤ a)
    (sep : ∀ i l, i ≠ l → 1 ≤ (x i-x l)^2+(y i-y l)^2)
    (a b c : ℝ) (h : L-(a+b+c) < (j:ℝ)-1) :
    k*(k+1)/2 - j*(j+1)/2 + 1 ≤
      #{i | x i-y i/Real.sqrt 3 < a ∨ 2*y i/Real.sqrt 3 < b ∨
        L-(x i-y i/Real.sqrt 3)-2*y i/Real.sqrt 3 < c} := by
  let D (i : Fin m) := x i-y i/Real.sqrt 3 < a ∨ 2*y i/Real.sqrt 3 < b ∨
      L-(x i-y i/Real.sqrt 3)-2*y i/Real.sqrt 3 < c
  have hs : #{i | D i} + #{i | ¬ D i} = m := by
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  refine strip_card_arithmetic hm hj hjk hs ?_
  apply proper_window hj small sep h _ (a+b/2) (Real.sqrt 3*b/2)
  intro i hi
  have hd := (mem_filter.mp hi).2
  unfold D at hd
  push Not at hd
  exact strip_translate hd.1 hd.2.1 hd.2.2
#print axioms coupled_strip_count_of_lt

theorem coupled_strip_count (hm : m = k*(k+1)/2-1) (hj : 2 ≤ j) (hjk : j ≤ k)
    (small : ∀ a : ℝ, 0 ≤ a → Packs (j*(j+1)/2-1) a →
      2*((j:ℝ)-1)+2*Real.sqrt 3 ≤ a)
    (sep : ∀ i l, i ≠ l → 1 ≤ (x i-x l)^2+(y i-y l)^2)
    (hL : L < (k:ℝ)-1) (a b c : ℝ) (h : a+b+c = (k:ℝ)-j) :
    k*(k+1)/2 - j*(j+1)/2 + 1 ≤
      #{i | x i-y i/Real.sqrt 3 < a ∨ 2*y i/Real.sqrt 3 < b ∨
        L-(x i-y i/Real.sqrt 3)-2*y i/Real.sqrt 3 < c} :=
  coupled_strip_count_of_lt hm hj hjk small sep a b c (by linarith only [h,hL])
#print axioms coupled_strip_count

theorem unit_strip_count (hm : m = k*(k+1)/2-1) (hk : 3 ≤ k)
    (small : ∀ a : ℝ, 0 ≤ a → Packs ((k-1)*((k-1)+1)/2-1) a →
      2*(((k-1:ℕ):ℝ)-1)+2*Real.sqrt 3 ≤ a)
    (sep : ∀ i l, i ≠ l → 1 ≤ (x i-x l)^2+(y i-y l)^2)
    (hL : L < (k:ℝ)-1) (a b c : ℝ) (h : a+b+c = 1) :
    k+1 ≤ #{i | x i-y i/Real.sqrt 3 < a ∨ 2*y i/Real.sqrt 3 < b ∨
        L-(x i-y i/Real.sqrt 3)-2*y i/Real.sqrt 3 < c} := by
  rw [← strip_step_arithmetic hk]
  exact coupled_strip_count hm (by omega : 2 ≤ k-1) (by omega) small sep hL a b c
    (by rw [h,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one];ring)
#print axioms unit_strip_count

/-- The three boundary strips separately, with strict membership. -/
theorem single_strip_counts (hm : m = k*(k+1)/2-1) (hk : 3 ≤ k)
    (small : ∀ a : ℝ, 0 ≤ a → Packs ((k-1)*((k-1)+1)/2-1) a →
      2*(((k-1:ℕ):ℝ)-1)+2*Real.sqrt 3 ≤ a)
    (sep : ∀ i l, i ≠ l → 1 ≤ (x i-x l)^2+(y i-y l)^2)
    (hL : L < (k:ℝ)-1)
    (inside : ∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3*x i ∧ y i ≤ Real.sqrt 3*(L-x i)) :
    k+1 ≤ #{i | x i-y i/Real.sqrt 3 < 1} ∧
    k+1 ≤ #{i | 2*y i/Real.sqrt 3 < 1} ∧
    k+1 ≤ #{i | L-(x i-y i/Real.sqrt 3)-2*y i/Real.sqrt 3 < 1} := by
  have hr : 0 < Real.sqrt 3 := by positivity
  have U (i) : ¬ x i-y i/Real.sqrt 3 < 0 :=
    not_lt.mpr (sub_nonneg.mpr ((div_le_iff₀ hr).mpr (by linarith only [(inside i).2.1])))
  have V (i) : ¬ 2*y i/Real.sqrt 3 < 0 :=
    not_lt.mpr (div_nonneg (mul_nonneg (by norm_num) (inside i).1) hr.le)
  have W (i) : ¬ L-(x i-y i/Real.sqrt 3)-2*y i/Real.sqrt 3 < 0 := by
    apply not_lt.mpr
    apply nonneg_of_mul_nonneg_left _ hr
    simp only [sub_mul,div_mul_cancel₀ _ hr.ne']
    linarith only [(inside i).2.2]
  have h := unit_strip_count hm hk small sep hL
  refine ⟨?_,?_,?_⟩
  · simpa only [V,W,or_false] using h 1 0 0 (by norm_num)
  · simpa only [U,W,false_or,or_false] using h 0 1 0 (by norm_num)
  · simpa only [U,V,false_or] using h 0 0 1 (by norm_num)
#print axioms single_strip_counts
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
