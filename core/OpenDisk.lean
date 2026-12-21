import Mathlib
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

lemma disk_direction {x y : ℝ} (inside : x^2+y^2 < 1) :
    ∃ a b r : ℝ, a^2+b^2 = 1 ∧ 0 ≤ r ∧ r < 1 ∧ x = r*a ∧ y = r*b := by
  by_cases h : x^2+y^2 = 0
  · exact ⟨1,0,0,by norm_num,le_rfl,by norm_num,by nlinarith,by nlinarith⟩
  let r := Real.sqrt (x^2+y^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h))
  have hr2 : r^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  refine ⟨x/r,y/r,r,?_,hr.le,by nlinarith,(mul_div_cancel₀ _ hr.ne').symm,
    (mul_div_cancel₀ _ hr.ne').symm⟩
  rw [div_pow,div_pow,← add_div,← hr2,div_self (by positivity)]
#print axioms disk_direction

lemma disk_dot {a b c d r s : ℝ}
    (h : a^2+b^2 = 1) (k : c^2+d^2 = 1)
    (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (hs' : s < 1)
    (sep : 1 ≤ (r*a-s*c)^2+(r*b-s*d)^2) :
    a*c+b*d < 1/2 := by
  by_contra! e
  have aux : 1 ≤ r^2+s^2-r*s := by
    linarith only [sep, mul_le_mul_of_nonneg_left e (mul_nonneg hr hs),
      congrArg (fun x : ℝ => r^2*x) h, congrArg (fun x : ℝ => s^2*x) k]
  rcases le_total r s with t|t
  · linarith only [aux,mul_le_mul_of_nonneg_left t hr,mul_pos (sub_pos.mpr hs') (show 0 < 1+s by linarith)]
  · linarith only [aux,mul_le_mul_of_nonneg_left t hs,mul_pos (sub_pos.mpr hr') (show 0 < 1+r by linarith)]
#print axioms disk_dot

lemma disk_half {a b c d : ℝ} (h : a^2+b^2 = 1) (k : c^2+d^2 = 1)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (ha : a < 1/2) (hc : c < 1/2)
    (side : a ≤ -1/2 ↔ c ≤ -1/2) : 1/2 ≤ a*c+b*d := by
  by_cases t : a ≤ -1/2
  · have s := side.mp t
    rcases le_total b d with l|l
    · have m : -1 ≤ a := by nlinarith [sq_nonneg b]
      linarith only [h,mul_le_mul_of_nonneg_left l hb,
        mul_nonneg (show 0 ≤ -a by linarith) (show 0 ≤ -1/2-c by linarith),
        mul_nonneg (show 0 ≤ 1+a by linarith) (show 0 ≤ 1/2-a by linarith)]
    · have m : -1 ≤ c := by nlinarith [sq_nonneg d]
      linarith only [k,mul_le_mul_of_nonneg_left l hd,
        mul_nonneg (show 0 ≤ -c by linarith) (show 0 ≤ -1/2-a by linarith),
        mul_nonneg (show 0 ≤ 1+c by linarith) (show 0 ≤ 1/2-c by linarith)]
  have s : ¬ c ≤ -1/2 := mt side.mpr t
  have ac : -1/4 ≤ a*c := by
    nlinarith [mul_nonneg (show 0 ≤ a+1/2 by linarith) (show 0 ≤ c+1/2 by linarith),
      mul_nonneg (show 0 ≤ 1/2-a by linarith) (show 0 ≤ 1/2-c by linarith)]
  have bb : 3/4 ≤ b^2 := by nlinarith [mul_pos (show 0 < a+1/2 by linarith) (sub_pos.mpr ha)]
  have dd : 3/4 ≤ d^2 := by nlinarith [mul_pos (show 0 < c+1/2 by linarith) (sub_pos.mpr hc)]
  rcases le_total b d with l|l
  · linarith only [ac,bb,mul_le_mul_of_nonneg_left l hb]
  · linarith only [ac,dd,mul_le_mul_of_nonneg_left l hd]
#print axioms disk_half

theorem open_disk_five {m : ℕ} (S : Finset (Fin m)) (X Y : Fin m → ℝ) (x y : ℝ)
    (inside : ∀ i ∈ S, (X i-x)^2+(Y i-y)^2 < 1)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ (X i-X j)^2+(Y i-Y j)^2) :
    S.card ≤ 5 := by
  classical
  obtain h|⟨p,hp⟩ := S.eq_empty_or_nonempty
  · simp [h]
  choose! a b r hr using fun i hi => disk_direction (inside i hi)
  have unit (i) (hi : i ∈ S) := (hr i hi).1
  have dot (i) (hi : i ∈ S) (j) (hj : j ∈ S) (ne : i ≠ j) :
      a i*a j+b i*b j < 1/2 := by
    obtain ⟨h,ri,ri',xi,yi⟩ := hr i hi
    obtain ⟨k,rj,rj',xj,yj⟩ := hr j hj
    apply disk_dot h k ri ri' rj rj'
    rw [← xi,← xj,← yi,← yj]
    linarith only [sep i hi j hj ne]
  let A i := a i*a p+b i*b p
  let B i := a i*b p-b i*a p
  have rot (i j) : A i*A j+B i*B j = a i*a j+b i*b j := by
    unfold A B
    linear_combination (a i*a j+b i*b j)*(unit p hp)
  have norm (i) (hi : i ∈ S) : (A i)^2+(B i)^2 = 1 := by
    linarith only [rot i i,unit i hi]
  let color := fun i => (decide (A i ≤ -1/2),decide (0 ≤ B i))
  have inj : Set.InjOn color ↑(S.erase p) := by
    intro i hi j hj e
    obtain ⟨ip,si⟩ := Finset.mem_erase.mp hi
    obtain ⟨jp,sj⟩ := Finset.mem_erase.mp hj
    have sh : A i ≤ -1/2 ↔ A j ≤ -1/2 := by
      have E : decide (A i ≤ -1/2) = decide (A j ≤ -1/2) := congrArg Prod.fst e
      simpa using (show decide (A i ≤ -1/2) = true ↔ decide (A j ≤ -1/2) = true by rw [E])
    have sv : 0 ≤ B i ↔ 0 ≤ B j := by
      have E : decide (0 ≤ B i) = decide (0 ≤ B j) := congrArg Prod.snd e
      simpa using (show decide (0 ≤ B i) = true ↔ decide (0 ≤ B j) = true by rw [E])
    by_contra ne
    have hlt : A i*A j+B i*B j < 1/2 := (rot i j).trans_lt (dot i si j sj ne)
    have ai : A i < 1/2 := dot i si p hp ip
    have aj : A j < 1/2 := dot j sj p hp jp
    by_cases t : 0 ≤ B i
    · exact hlt.not_ge (disk_half (norm i si) (norm j sj) t (sv.mp t) ai aj sh)
    have u := mt sv.mpr t
    have hm := disk_half (a := A i) (b := -B i) (c := A j) (d := -B j)
      (by simpa using norm i si) (by simpa using norm j sj)
      (by linarith) (by linarith) ai aj sh
    linarith only [hlt,hm]
  have bound : (S.erase p).card ≤ 4 := by
    rw [← Finset.card_image_of_injOn inj]
    exact (Finset.card_le_univ _).trans (by simp)
  rw [Finset.card_erase_of_mem hp] at bound
  omega
#print axioms open_disk_five
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
