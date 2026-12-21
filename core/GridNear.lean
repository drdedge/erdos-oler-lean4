import Cells

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

def InFace (x y : ℝ) (i j : ℕ) (up : Bool) : Prop :=
  ∃ f g : ℝ, 0 ≤ f ∧ 0 ≤ g ∧ f+g ≤ 1 ∧
    x = (i:ℝ)+j/2 + (if up then f+g/2 else 3/2-(f+g/2)) ∧
    y = Real.sqrt 3 * ((j:ℝ)+(if up then g else 1-g))/2

lemma face_norm {f g a b : ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hs : f+g ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b ≤ 1)
    (h0 : f ≠ 0 ∨ g ≠ 0) (h1 : f ≠ 1 ∨ g ≠ 0) (h2 : f ≠ 0 ∨ g ≠ 1) :
    (f-a)^2+(f-a)*(g-b)+(g-b)^2 < 1 := by
  have hp : 0 < f+g := by rcases h0 with h|h <;> apply lt_of_le_of_ne (by linarith) <;> intro e <;> apply h <;> linarith
  have strict : f^2+f*g+g^2 < f+g := by
    rcases lt_or_eq_of_le hs with h|h
    · nlinarith only [mul_pos hp (sub_pos.mpr h), mul_nonneg hf hg]
    have fp : 0 < f := lt_of_le_of_ne hf (by intro e; rcases h2 with u|u <;> apply u <;> linarith)
    have gp : 0 < g := lt_of_le_of_ne hg (by intro e; rcases h1 with u|u <;> apply u <;> linarith)
    nlinarith only [mul_pos fp gp, congrArg (fun z : ℝ => z^2) h,h]
  have weak : a^2+a*b+b^2 ≤ a+b := by
    nlinarith only [mul_nonneg (add_nonneg ha hb) (sub_nonneg.mpr ht),mul_nonneg ha hb]
  linarith only [strict,weak,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht),
    mul_nonneg hf ha,mul_nonneg hg hb]
#print axioms face_norm

lemma InFace.vertex {i j a b : ℕ} {up : Bool} (h : (a,b) ∈ cell i j up) :
    InFace ((a:ℝ)+b/2) (Real.sqrt 3*b/2) i j up := by
  cases up <;> simp [cell] at h
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨0,0,by norm_num,by norm_num,by norm_num,?_,?_⟩ <;> simp; ring
    · refine ⟨0,1,by norm_num,by norm_num,by norm_num,?_,?_⟩ <;> simp; ring
    · refine ⟨1,0,by norm_num,by norm_num,by norm_num,?_,?_⟩ <;> simp; ring
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨0,0,by norm_num,by norm_num,by norm_num,?_,?_⟩ <;> simp
    · refine ⟨1,0,by norm_num,by norm_num,by norm_num,?_,?_⟩ <;> simp; ring
    · refine ⟨0,1,by norm_num,by norm_num,by norm_num,?_,?_⟩ <;> simp; ring
#print axioms InFace.vertex

lemma InFace.close {x y u v : ℝ} {i j : ℕ} {up : Bool}
    (h : InFace x y i j up) (k : InFace u v i j up)
    (hoff : ¬ ∃ i j : ℤ, x = (i:ℝ)+j/2 ∧ y = Real.sqrt 3*j/2) :
    (x-u)^2+(y-v)^2 < 1 := by
  obtain ⟨f,g,hf,hg,hs,rfl,rfl⟩ := h
  obtain ⟨a,b,ha,hb,ht,rfl,rfl⟩ := k
  have h0 : f ≠ 0 ∨ g ≠ 0 := by
    by_contra! he
    apply hoff
    cases up
    · refine ⟨i+1,j+1,?_,?_⟩ <;> simp [he.1,he.2]; ring
    · refine ⟨i,j,?_,?_⟩ <;> simp [he.1,he.2]
  have h1 : f ≠ 1 ∨ g ≠ 0 := by
    by_contra! he
    apply hoff
    cases up
    · refine ⟨i,j+1,?_,?_⟩ <;> simp [he.1,he.2]; ring
    · refine ⟨i+1,j,?_,?_⟩ <;> simp [he.1,he.2]; ring
  have h2 : f ≠ 0 ∨ g ≠ 1 := by
    by_contra! he
    apply hoff
    cases up
    · refine ⟨i+1,j,?_,?_⟩ <;> simp [he.1,he.2]; ring
    · refine ⟨i,j+1,?_,?_⟩ <;> simp [he.1,he.2]; ring
  have hr := congrArg (fun z : ℝ => z*(g-b)^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  have hm := face_norm hf hg hs ha hb ht h0 h1 h2
  cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith only [hr,hm]
#print axioms InFace.close

theorem grid_face {n : ℕ} {x y : ℝ}
    (hin : 0 ≤ y ∧ y ≤ Real.sqrt 3 * x ∧ y ≤ Real.sqrt 3 * ((n:ℝ)-x))
    (hoff : ¬ ∃ i j : ℤ, x = (i:ℝ)+j/2 ∧ y = Real.sqrt 3*j/2) :
    ∃ i j : ℕ, ∃ up : Bool, i+j+1+(if up then 0 else 1) ≤ n ∧ InFace x y i j up := by
  obtain ⟨hy,hx,hz⟩ := hin
  let r := Real.sqrt 3
  have hr : 0 < r := by unfold r; positivity
  let a := x-y/r
  let b := 2*y/r
  have ha : r*a = r*x-y := by unfold a; rw [mul_sub,mul_div_cancel₀ _ hr.ne']
  have hb : r*b = 2*y := by unfold b; rw [mul_div_cancel₀ _ hr.ne']
  change y ≤ r*x at hx
  change y ≤ r*((n:ℝ)-x) at hz
  have h₁ : 0 ≤ a := nonneg_of_mul_nonneg_right (by linarith only [hx,ha]) hr
  have h₂ : 0 ≤ b := nonneg_of_mul_nonneg_right (by linarith only [hy,hb]) hr
  have h₃ : a+b ≤ (n:ℝ) := le_of_mul_le_mul_left (by linarith only [ha,hb,hz]) hr
  have X : x = a+b/2 := mul_left_cancel₀ hr.ne' (by linarith only [ha,hb])
  have Y : y = r*b/2 := by linarith only [hb]
  let i := ⌊a⌋₊
  let j := ⌊b⌋₊
  have hf : (i:ℝ) ≤ a := Nat.floor_le h₁
  have hg : (j:ℝ) ≤ b := Nat.floor_le h₂
  have hf' : a < (i:ℝ)+1 := Nat.lt_floor_add_one a
  have hg' : b < (j:ℝ)+1 := Nat.lt_floor_add_one b
  by_cases low : a-i+(b-j) ≤ 1
  · have aux : (i:ℝ)+j < n := by
      by_contra! hn
      have hi : a = i := by linarith only [hn,hg,hf,h₃]
      have hj : b = j := by linarith only [hn,hg,hf,h₃]
      apply hoff
      refine ⟨i,j,?_,?_⟩ <;> push_cast
      · rw [X,hi,hj]
      · rw [Y,hj]
    have hj : i+j < n := by exact_mod_cast aux
    refine ⟨i,j,true,hj,a-i,b-j,sub_nonneg.mpr hf,sub_nonneg.mpr hg,low,?_,?_⟩
    · rw [X]; simp only [↓reduceIte]; ring
    · rw [Y]; unfold r; simp only [↓reduceIte]; ring
  have aux : (i:ℝ)+j+1 < n := by linarith only [low,h₃]
  have hn : i+j+1 < n := by exact_mod_cast aux
  refine ⟨i,j,false,hn,1-(a-i),1-(b-j),by linarith,by linarith,by linarith,?_,?_⟩
  · rw [X]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · rw [Y]; unfold r; simp only [Bool.false_eq_true, ↓reduceIte]; ring
#print axioms grid_face

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
