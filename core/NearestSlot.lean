import Apex

/-!
## Nearest corner assignments

Choose a largest barycentric coordinate in each occupied face, preferring
index zero when it ties. The resulting choice has multiplicity at most two
even for faces that meet only at a single vertex.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

def Preferred (f g : ℝ) (j : Fin 3) : Prop :=
  (∀ i, bary f g i ≤ bary f g j) ∧ (bary f g 0 = bary f g j → j = 0)

theorem exists_preferred (f g : ℝ) : ∃ j, Preferred f g j := by
  obtain ⟨j,_,hi⟩ := univ.exists_max_image (bary f g) univ_nonempty
  by_cases eq : bary f g 0 = bary f g j
  · exact ⟨0,fun i => (hi i (mem_univ _)).trans_eq eq.symm,fun _ => rfl⟩
  exact ⟨j,fun i => hi i (mem_univ _),fun h => (eq h).elim⟩
#print axioms exists_preferred

theorem sector_radius {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ab : b ≤ a) (ac : c ≤ a) (sum : a+b+c = 1) :
    12*(b^2+b*c+c^2)+(3*a-1)^2 ≤ 4 := by
  have eq : a = 1-b-c := by linarith only [sum]
  rw [eq] at ab ac ⊢
  linarith only [mul_le_mul_of_nonneg_right ab hb,mul_le_mul_of_nonneg_right ac hc,
    sq_nonneg (b-c)]
#print axioms sector_radius

noncomputable def cornerD (x y : ℝ) (p : ℕ × ℕ) :=
  (x-p.1-p.2/2)^2 + (y-Real.sqrt 3*p.2/2)^2

set_option maxHeartbeats 800000 in
theorem preferred_radius {x y f g : ℝ} {t : Face} {j : Fin 3}
    (h : FacePosition x y t.1 t.2.1 t.2.2 f g) (pref : Preferred f g j) :
    12*cornerD x y (apex t j)+(3*bary f g j-1)^2 ≤ 4 := by
  rcases t with ⟨i,k,o⟩
  obtain ⟨a,b,c,rfl,rfl,_⟩ := h
  have d : 0 ≤ 1-f-g := by linarith
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have l := pref.1 0
  have m := pref.1 1
  have n := pref.1 2
  fin_cases j <;> norm_num [bary] at l m n ⊢
  · have bd := sector_radius a b m n (by ring)
    cases o <;> norm_num [apex,cornerD] <;>
      linarith only [bd,congrArg (fun t : ℝ => t*g^2) r]
  · have bd := sector_radius d b (by linarith only [l]) n (by ring)
    cases o <;> norm_num [apex,cornerD] <;>
      linarith only [bd,congrArg (fun t : ℝ => t*g^2) r]
  · have bd := sector_radius d a (by linarith only [l]) m (by ring)
    cases o <;> norm_num [apex,cornerD] <;>
      linarith only [bd,congrArg (fun t : ℝ => t*(1-g)^2) r]
#print axioms preferred_radius

theorem preferred_rigid {f g : ℝ} {j : Fin 3} (pref : Preferred f g j)
    (eq : 3*bary f g j = 1) : j = 0 := by
  apply pref.2
  have sum : bary f g 0 + bary f g 1 + bary f g 2 = 1 := by
    norm_num [bary]
    ring
  linarith only [sum,pref.1 0,pref.1 1,pref.1 2,eq]
#print axioms preferred_rigid

theorem variance_rigid {p : ℕ × ℕ} {x y u v z w a b c : ℝ}
    (hx : 12*cornerD x y p + (3*a-1)^2 ≤ 4)
    (hu : 12*cornerD u v p + (3*b-1)^2 ≤ 4)
    (hz : 12*cornerD z w p + (3*c-1)^2 ≤ 4)
    (xu : 1 ≤ (x-u)^2+(y-v)^2) (xz : 1 ≤ (x-z)^2+(y-w)^2)
    (uz : 1 ≤ (u-z)^2+(v-w)^2) :
    3*a = 1 ∧ 3*b = 1 ∧ 3*c = 1 := by
  unfold cornerD at hx hu hz
  have total : (3*a-1)^2+(3*b-1)^2+(3*c-1)^2 ≤ 0 := by
    linarith only [hx,hu,hz,xu,xz,uz,sq_nonneg (x+u+z-3*p.1-3*p.2/2),
      sq_nonneg (y+v+w-3*Real.sqrt 3*p.2/2)]
  refine ⟨?_,?_,?_⟩
  all_goals apply sub_eq_zero.mp; apply sq_eq_zero_iff.mp
  all_goals linarith only [total,sq_nonneg (3*a-1),sq_nonneg (3*b-1),sq_nonneg (3*c-1)]
#print axioms variance_rigid

theorem preferred_block {x y f g u v a b : ℝ} {t r : Face} {j k : Fin 3}
    (h : FacePosition x y t.1 t.2.1 t.2.2 f g)
    (l : FacePosition u v r.1 r.2.1 r.2.2 a b)
    (pref : Preferred a b k) (eq : apex t j = apex r k)
    (sep : 1 ≤ (x-u)^2+(y-v)^2) :
    3*(bary f g j)^2 ≤ 1 := by
  have bd := preferred_radius l pref
  have rad := radial_apex h j
  dsimp only at rad
  rw [eq] at rad
  unfold cornerD at bd
  have ub : (u-(apex r k).1-(apex r k).2/2)^2 +
      (v-Real.sqrt 3*(apex r k).2/2)^2 ≤ (Real.sqrt (1/3))^2 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
    linarith only [bd,sq_nonneg (3*bary a b k-1)]
  have low := unit_share rad.1 (Real.sqrt_nonneg _) rad.2 ub (by linarith only [sep])
  have aa : 0 ≤ bary f g j := by
    fin_cases j <;> norm_num [bary] <;> linarith only [h.1,h.2.1,h.2.2.1]
  have t' : bary f g j ≤ Real.sqrt (1/3) := by linarith only [low]
  linarith only [pow_le_pow_left₀ aa t' 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
#print axioms preferred_block
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
