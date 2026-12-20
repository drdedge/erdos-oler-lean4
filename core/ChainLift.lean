import BankRotation

/-! Route the compensating sixth-turn along an injective path. -/
namespace ErdosOlerCore.Delaunay.Mesh.Seam
noncomputable section
variable {V T I W : Type*} {M : Mesh V T I W} {n : ℕ}

theorem route (p : Fin (n+1) → V) (e : Fin n → Bank I W)
    (a : ∀ i, M.origin (e i) = p i.castSucc) (b : ∀ i, M.target (e i) = p i.succ)
    (k : Fin (n+1)) : M.Route (Set.range (fun i => (e i).1)) (p 0) (p k) := by
  intro P z step
  induction k using Fin.induction with
  | zero => exact z
  | succ i ih =>
    rw [← a i] at ih
    rw [← b i]
    have h := step _ ⟨i,rfl⟩
    unfold origin at ih
    unfold target
    split
    · rename_i he
      rw [ite_eq_left he] at ih
      exact h.mpr ih
    · rename_i he
      rw [ite_eq_right he] at ih
      exact h.mp ih

#print axioms route

variable [DecidableEq V] [Fintype I] [Fintype W]

theorem path_chain (p : Fin (n+1) → V) (e : Fin n → Bank I W)
    (hp : Function.Injective p) (he : Function.Injective (fun i => (e i).1))
    (a : ∀ i, M.origin (e i) = p i.castSucc) (b : ∀ i, M.target (e i) = p i.succ) :
    ∃ C : Cut M, ∃ S : Chain C (Fin n), M.divMap S.jump = flow (p 0) (p (Fin.last n)) 1 := by
  let C : Cut M := {
    edges := Set.range (fun i => (e i).1)
    root := p 0
    connected := by
      rintro _ ⟨i,rfl⟩
      by_cases h : (e i).2 = true
      · have eq := b i
        rw [target,ite_eq_left h] at eq
        rw [eq]
        exact route p e a b _
      · have eq := a i
        rw [origin,ite_eq_right h] at eq
        rw [eq]
        exact route p e a b _
  }
  let S : Chain C (Fin n) := {
    side := e
    distinct := he
    entries := by
      intro i j h
      change M.origin (e i) = M.origin (e j) at h
      rw [a,a] at h
      exact Fin.castSucc_injective _ (hp h)
    exits := by
      intro i j h
      change M.target (e i) = M.target (e j) at h
      rw [b,b] at h
      exact Fin.succ_injective _ (hp h)
    cover := rfl
  }
  refine ⟨C,S,?_⟩
  let f (i : Fin (n+1)) := Pi.single (M := fun _ => Sixth) (p i) 1
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [S.jump_div]
  change ∑ i, flow (M.origin (e i)) (M.target (e i)) 1 = _
  simp_rw [a,b,flow,Finset.sum_sub_distrib]
  change (∑ i : Fin n, f i.castSucc) - ∑ i : Fin n, f i.succ = f 0 - f (Fin.last n)
  rw [show (∑ i : Fin n, f i.castSucc) = f 0 + (∑ i : Fin n, f i.succ) - f (Fin.last n)
    from eq_sub_of_add_eq h.symm]
  abel

#print axioms path_chain
end
end ErdosOlerCore.Delaunay.Mesh.Seam
