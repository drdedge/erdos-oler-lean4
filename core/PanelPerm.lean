import Mathlib

/-! A single boundary cycle with k panels of n links each. -/
namespace ErdosOlerCore.Delaunay
open scoped Fin.CommRing

def panelSucc (k n : ℕ) [NeZero k] [NeZero n] : Equiv.Perm (Fin k × Fin n) :=
  finProdFinEquiv.trans ((Equiv.addRight 1).trans finProdFinEquiv.symm)

variable {k n : ℕ} [NeZero k] [NeZero n]

theorem panelSucc_flat (x : Fin k × Fin n) :
    finProdFinEquiv (panelSucc k n x) = finProdFinEquiv x + 1 := by
  exact finProdFinEquiv.apply_symm_apply _

#print axioms panelSucc_flat

theorem panelSucc_step (i : Fin k) (j : Fin n) (h : j.val+1<n) :
    panelSucc k n (i,j) = (i,⟨j.val+1,h⟩) := by
  apply finProdFinEquiv.injective
  rw [panelSucc_flat]
  have he : (finProdFinEquiv (i,j)).val + 1 < k*n := by
    rw [finProdFinEquiv_apply_val]
    have h1 := Nat.mul_le_mul_left n i.isLt
    simp only [Nat.mul_succ] at h1
    rw [Nat.mul_comm k n]
    change j.val + n*i.val + 1 < n*k
    omega
  apply Fin.ext
  rw [Fin.val_add_one_of_lt' he,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val]
  change j.val + n*i.val + 1 = j.val + 1 + n*i.val
  omega

#print axioms panelSucc_step

theorem panel_val (i : Fin k) : (i+1).val = (i.val + 1) % k := by
  have he := congrArg Fin.val (show (Nat.cast (i.val+1) : Fin k) = i+1 by
    rw [Nat.cast_add,Fin.cast_val_eq_self,Nat.cast_one])
  exact he.symm

#print axioms panel_val

theorem panelSucc_wrap (i : Fin k) (j : Fin n) (h : j.val+1=n) :
    panelSucc k n (i,j) = (i+1,0) := by
  apply finProdFinEquiv.injective
  rw [panelSucc_flat]
  apply Fin.ext
  rw [panel_val,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val]
  change (j.val + n*i.val + 1) % (k*n) = 0 + n*(i+1).val
  rw [panel_val,zero_add,← Nat.mul_mod_mul_left, Nat.mul_comm k n]
  congr 1
  rw [Nat.mul_add,Nat.mul_one]
  omega

#print axioms panelSucc_wrap

theorem panelSucc_cycle (x y : Fin k × Fin n) :
    ∃ r : ℕ, ((panelSucc k n)^[r]) x = y := by
  have he (r : ℕ) :
      finProdFinEquiv ((panelSucc k n)^[r] x) = finProdFinEquiv x + (Nat.cast r : Fin (k*n)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply',panelSucc_flat,ih,Nat.cast_succ,add_assoc]
  refine ⟨(finProdFinEquiv y - finProdFinEquiv x).val,finProdFinEquiv.injective ?_⟩
  rw [he,Fin.cast_val_eq_self,add_sub_cancel]

#print axioms panelSucc_cycle

end ErdosOlerCore.Delaunay
