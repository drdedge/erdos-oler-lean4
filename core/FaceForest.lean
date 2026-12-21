import GridNear

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

/-- The two nonorigin barycentric weights, with boundary points assigned
to upward faces. -/
def FacePosition (x y : ℝ) (i j : ℕ) (up : Bool) (f g : ℝ) : Prop :=
  0 ≤ f ∧ 0 ≤ g ∧ f+g ≤ 1 ∧
  x = (i:ℝ)+j/2 + (if up then f+g/2 else 3/2-(f+g/2)) ∧
  y = Real.sqrt 3 * ((j:ℝ)+(if up then g else 1-g))/2 ∧
  (up = false → 0 < f ∧ 0 < g ∧ f+g < 1)

lemma FacePosition.face {x y : ℝ} {i j : ℕ} {up : Bool} {f g : ℝ}
    (h : FacePosition x y i j up f g) : InFace x y i j up :=
  ⟨f,g,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
#print axioms FacePosition.face

theorem grid_position {n : ℕ} {x y : ℝ}
    (hin : 0 ≤ y ∧ y ≤ Real.sqrt 3 * x ∧ y ≤ Real.sqrt 3 * ((n:ℝ)-x))
    (hoff : ¬ ∃ i j : ℤ, x = (i:ℝ)+j/2 ∧ y = Real.sqrt 3*j/2) :
    ∃ i j : ℕ, ∃ up : Bool, i+j+1+(if up then 0 else 1) ≤ n ∧ ∃ f g, FacePosition x y i j up f g := by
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
    refine ⟨i,j,true,hj,a-i,b-j,sub_nonneg.mpr hf,sub_nonneg.mpr hg,low,?_,?_,by simp⟩
    · rw [X]; simp only [↓reduceIte]; ring
    · rw [Y]; unfold r; simp only [↓reduceIte]; ring
  have aux : (i:ℝ)+j+1 < n := by linarith only [low,h₃]
  have hn : i+j+1 < n := by exact_mod_cast aux
  refine ⟨i,j,false,hn,1-(a-i),1-(b-j),by linarith,by linarith,by linarith,?_,?_,by intro; exact ⟨by linarith,by linarith,by linarith⟩⟩
  · rw [X]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · rw [Y]; unfold r; simp only [Bool.false_eq_true, ↓reduceIte]; ring
#print axioms grid_position

lemma apex_strict {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hu : 0 < u)
    (h : 1 ≤ 1-s+s^2-t*u) : 1 < s := by
  by_contra! e
  linarith only [h,mul_pos ht hu,mul_le_mul_of_nonneg_left e hs]
#print axioms apex_strict

lemma FacePosition.adjacent {x y u v f g a b : ℝ} {i j k l : ℕ}
    (h : FacePosition x y i j true f g) (h' : FacePosition u v k l false a b)
    (sep : 1 ≤ (x-u)^2+(y-v)^2) :
    (i = k → j = l → 1 < (1-f-g)+(1-a-b)) ∧
    (i = k+1 → j = l → 1 < f+a) ∧
    (i = k → j = l+1 → 1 < g+b) := by
  obtain ⟨hf,hg,hfg,rfl,rfl,_⟩ := h
  obtain ⟨_,_,_,rfl,rfl,H⟩ := h'
  obtain ⟨ha,hb,hab⟩ := H rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at sep
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have p : 0 < (1-f-g)+(1-a-b) := by linarith
  have q := add_pos_of_nonneg_of_pos hf ha
  have t := add_pos_of_nonneg_of_pos hg hb
  refine ⟨?_,?_,?_⟩
  · rintro rfl rfl
    apply apex_strict p.le q t
    linarith only [sep,congrArg (fun z : ℝ => z*(g+b-1)^2) r]
  · rintro rfl rfl
    push_cast at sep
    apply apex_strict q.le p t
    linarith only [sep,congrArg (fun z : ℝ => z*(g+b-1)^2) r]
  · rintro rfl rfl
    push_cast at sep
    apply apex_strict t.le p q
    linarith only [sep,congrArg (fun z : ℝ => z*(g+b)^2) r]
#print axioms FacePosition.adjacent

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
