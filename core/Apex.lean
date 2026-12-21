import ForestLimit
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

def bary (f g : ℝ) : Fin 3 → ℝ := ![1-f-g,f,g]

def apex (t : Face) (j : Fin 3) : ℕ × ℕ :=
  if t.2.2 then ![(t.1,t.2.1),(t.1+1,t.2.1),(t.1,t.2.1+1)] j
  else ![(t.1+1,t.2.1+1),(t.1,t.2.1+1),(t.1+1,t.2.1)] j

theorem radial_apex {x y f g : ℝ} {t : Face}
    (h : FacePosition x y t.1 t.2.1 t.2.2 f g) (j : Fin 3) :
    let p := apex t j
    0 ≤ 1-bary f g j ∧
    (x-p.1-p.2/2)^2 + (y-Real.sqrt 3*p.2/2)^2 ≤ (1-bary f g j)^2 := by
  rcases t with ⟨i,k,o⟩
  obtain ⟨a,b,c,rfl,rfl,_⟩ := h
  have d : 0 ≤ 1-f-g := by linarith
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  cases o <;> fin_cases j <;> norm_num [bary,apex] <;>
    constructor
  all_goals first
    | linarith only [a,b,c]
    | linarith only [mul_nonneg a b,mul_nonneg a d,mul_nonneg b d,
        congrArg (fun t : ℝ => t*g^2) r,congrArg (fun t : ℝ => t*(1-g)^2) r,
        congrArg (fun t : ℝ => t*(k:ℝ)^2) r]
#print axioms radial_apex

theorem unit_share {a b x y z w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x^2+y^2 ≤ a^2) (k : z^2+w^2 ≤ b^2) (e : 1 ≤ (x-z)^2+(y-w)^2) :
    1 ≤ a+b := by
  have bd : (x*z+y*w)^2 ≤ (a*b)^2 := by
    linarith only [sq_nonneg (x*w-y*z),mul_le_mul h k (by positivity) (by positivity)]
  have low : -(a*b) ≤ x*z+y*w := by
    by_contra! n
    have h' : a*b < -(x*z+y*w) := by linarith only [n]
    linarith only [bd,pow_lt_pow_left₀ h' (mul_nonneg ha hb) (by decide : 2 ≠ 0)]
  by_contra! n
  linarith only [e,h,k,low,pow_lt_pow_left₀ n (add_nonneg ha hb) (by decide : 2 ≠ 0)]
#print axioms unit_share
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
