import FlipAtlas
import WallCycle

/-!
# Lattice directions along the physical boundary

The reference rhombus in `rho` starts at an acute corner. The wall frame
starts at an obtuse corner. Shifting the panel index by one aligns those
corners and preserves the total determinant. The triangle needs no shift.
-/

namespace ErdosOlerCore.HighDefect.FlipDeficit
open Delaunay
open scoped Fin.CommRing
noncomputable section

def rhoOrder (n : ℕ) : Equiv.Perm (Fin 4 × Fin n) :=
  Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _)

def rhoShift (n : ℕ) (p : Fin 4 × Fin n) : Eis × Eis :=
  rho n (rhoOrder n p)

theorem rhoShift_sum (n : ℕ) :
    ∑ i, det (rhoShift n) i = ∑ i, rhombus n i := by
  change ∑ i, det (rho n) (rhoOrder n i) = _
  rw [Equiv.sum_comp (rhoOrder n) (det (rho n)), rho_det]

#print axioms rhoShift_sum

theorem rhoShift_area {V : Type} [Fintype V] (k : ℕ) (hk : 4 ≤ k)
    (hm : Fintype.card V + 1 = k^2) :
    ∑ i, det (rhoShift (k-1)) i =
      2 * (Fintype.card V : ℤ) - Fintype.card (Fin 4 × Fin (k-1)) := by
  rw [rhoShift_sum]
  exact rhombus_area k hk hm

#print axioms rhoShift_area

def triCode : Fin 3 → ZMod 6 := ![0,2,4]
def rhoCode : Fin 4 → ZMod 6 := ![1,3,4,0]

variable {n : ℕ}

theorem tri_step (p : Fin 3 × Fin n) :
    (tri n p).2 - (tri n p).1 =
      eisDir ⟨(triCode p.1).val,ZMod.val_lt _⟩ := by
  have h (i : Fin 3) : eisDir ⟨(triCode i).val,ZMod.val_lt _⟩ =
      (![ (1,0), (-1,1), (0,-1) ] : Fin 3 → Eis) i := by
    fin_cases i <;> decide
  rw [h]
  rcases p with ⟨i,j⟩
  fin_cases i <;> apply Prod.ext <;> norm_num [tri,Prod.fst_sub,Prod.snd_sub]

#print axioms tri_step

theorem rho_step (p : Fin 4 × Fin n) :
    (rhoShift n p).2 - (rhoShift n p).1 =
      eisDir ⟨(rhoCode p.1).val,ZMod.val_lt _⟩ := by
  have h (i : Fin 4) : eisDir ⟨(rhoCode i).val,ZMod.val_lt _⟩ =
      (![ (0,1), (-1,0), (0,-1), (1,0) ] : Fin 4 → Eis) i := by
    fin_cases i <;> decide
  rw [h]
  rcases p with ⟨i,j⟩
  change (rho n (i+1,j)).2 - (rho n (i+1,j)).1 = _
  fin_cases i <;> apply Prod.ext <;>
    norm_num [rho,Fin.reduceAdd,Prod.fst_sub,Prod.snd_sub]

#print axioms rho_step

variable [NeZero n]

theorem tri_next (p : Fin 3 × Fin n) :
    (tri n (panelSucc 3 n p)).1 = (tri n p).2 := by
  rcases p with ⟨i,j⟩
  by_cases h : j.val+1<n
  · rw [panelSucc_step i j h]
    fin_cases i <;> norm_num [tri] <;> omega
  rw [panelSucc_wrap i j (by omega)]
  fin_cases i <;> norm_num [tri,Fin.reduceAdd] <;> omega

#print axioms tri_next

theorem rho_next (p : Fin 4 × Fin n) :
    (rhoShift n (panelSucc 4 n p)).1 = (rhoShift n p).2 := by
  rcases p with ⟨i,j⟩
  by_cases h : j.val+1<n
  · rw [panelSucc_step i j h]
    change (rho n (i+1,⟨j.val+1,h⟩)).1 = (rho n (i+1,j)).2
    fin_cases i <;> norm_num [rho,Fin.reduceAdd] <;> omega
  rw [panelSucc_wrap i j (by omega)]
  change (rho n (i+1+1,0)).1 = (rho n (i+1,j)).2
  fin_cases i <;> norm_num [rho,Fin.reduceAdd] <;> omega

#print axioms rho_next

/-- An edge within a panel keeps its heading. On the wrap edge the
new panel's corner angle determines the increment. -/
theorem panel_turn {k : ℕ} [NeZero k] (d : Fin k → ZMod 6) (N : Fin k → ℕ)
    (turn : ∀ i, d (i+1) - d i = 3 - (N (i+1) : ZMod 6))
    (p : Fin k × Fin n) :
    d p.1 - d ((panelSucc k n).symm p).1 =
      3 - ((if p.2 = 0 then N p.1 else 3 : ℕ) : ZMod 6) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (panelSucc k n).surjective p
  rw [Equiv.symm_apply_apply]
  by_cases h : j.val+1<n
  · have hn : (⟨j.val+1,h⟩ : Fin n) ≠ 0 :=
      fun he => Nat.succ_ne_zero _ (congrArg Fin.val he)
    simp [panelSucc_step i j h,hn]
  rw [panelSucc_wrap i j (by omega)]
  simpa using turn i

#print axioms panel_turn

variable {V T I : Type}

theorem tri_boundary {M : Mesh V T I (Fin 3 × Fin n)} {L : Walls M}
    (hs : M.s = panelSucc 3 n)
    (ht : ∀ i, L.t (M.w i) = if i.2 = 0 then 1 else 3) :
    ∃ d : Fin 3 × Fin n → ZMod 6,
      (∀ i, d i - d (M.s.symm i) = 3 - (L.t (M.w i) : ZMod 6)) ∧
      ∀ i, (tri n (M.s i)).1 - (tri n i).1 =
        eisDir ⟨(d i).val,ZMod.val_lt _⟩ := by
  refine ⟨fun i => triCode i.1,?_,?_⟩
  · intro i
    rw [hs,ht]
    exact panel_turn triCode (fun _ => 1) (by intro j; fin_cases j <;> decide) i
  · intro i
    rw [hs,tri_next]
    exact tri_step i

#print axioms tri_boundary

theorem rho_boundary {M : Mesh V T I (Fin 4 × Fin n)} {L : Walls M}
    (hs : M.s = panelSucc 4 n)
    (ht : ∀ i, L.t (M.w i) = if i.2 = 0 then rhoN i.1 else 3) :
    ∃ d : Fin 4 × Fin n → ZMod 6,
      (∀ i, d i - d (M.s.symm i) = 3 - (L.t (M.w i) : ZMod 6)) ∧
      ∀ i, (rhoShift n (M.s i)).1 - (rhoShift n i).1 =
        eisDir ⟨(d i).val,ZMod.val_lt _⟩ := by
  refine ⟨fun i => rhoCode i.1,?_,?_⟩
  · intro i
    rw [hs,ht]
    exact panel_turn rhoCode rhoN (by intro j; fin_cases j <;> decide) i
  · intro i
    rw [hs,rho_next]
    exact rho_step i

#print axioms rho_boundary

end
end ErdosOlerCore.HighDefect.FlipDeficit
