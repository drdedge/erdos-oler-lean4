import WallCycle

/-! Simultaneous lower bound on the height mass of all panels.
The nonlinear bound is sharp for a chain with a single raised point. -/
namespace ErdosOlerCore.Delaunay
variable {V T I : Type} {z : V → Point} {L : ℝ} {k n : ℕ} {A D : Point}

theorem Row.height_mass (R : Row z L n A D)
    (hu : ∀ i : Fin n, 1 ≤ (R.x i.succ-R.x i.castSucc)^2 +
      (R.u i.succ-R.u i.castSucc)^2) :
    Real.sqrt ((n-L)-(n-L)^2/4) ≤ ∑ i : Fin n, R.u i.castSucc := by
  let Y := ∑ i, R.u i
  let δ := (n:ℝ)-L
  have nn (i) := (R.low i).1
  have hY : 0 ≤ Y := Finset.sum_nonneg fun i _ => nn i
  have left : ∑ i : Fin n, R.u i.castSucc = Y := by
    unfold Y
    rw [Fin.sum_univ_castSucc R.u,R.last.2,add_zero]
  have right : ∑ i : Fin n, R.u i.succ = Y := by
    unfold Y
    rw [Fin.sum_univ_succ R.u,R.first.2,zero_add]
  rw [left]
  apply (Real.sqrt_le_iff.mpr ⟨hY,?_⟩)
  by_contra! small
  change Y^2 < δ-δ^2/4 at small
  have single (i) : R.u i ≤ Y :=
    Finset.single_le_sum (f := R.u) (fun j _ => nn j) (Finset.mem_univ i)
  have link (i : Fin n) :
      (2-δ/2)*(1-(R.x i.succ-R.x i.castSucc)) ≤ Y*(R.u i.succ+R.u i.castSucc) := by
    let g := R.x i.succ - R.x i.castSucc
    let t := R.u i.succ - R.u i.castSucc
    have h₁ : 1 ≤ g^2+t^2 := hu i
    have h₂ : 0 < g := by unfold g; linarith only [R.gap i,r_pos]
    have h₃ : |t| ≤ Y := abs_le.mpr
      ⟨by unfold t; linarith only [nn i.succ,single i.castSucc],
       by unfold t; linarith only [nn i.castSucc,single i.succ]⟩
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
    rw [sq_abs] at h₄
    have h₅ : 1-δ/2 < g := by
      by_contra! h
      nlinarith only [pow_le_pow_left₀ h₂.le h 2,small,h₁,h₄]
    change (2-δ/2)*(1-g) ≤ _
    have hi : t^2 ≤ Y*(R.u i.succ+R.u i.castSucc) := by
      unfold t
      nlinarith only [mul_le_mul_of_nonneg_right (single i.succ) (nn i.succ),
        mul_le_mul_of_nonneg_right (single i.castSucc) (nn i.castSucc),
        mul_nonneg (nn i.succ) (nn i.castSucc)]
    by_cases hg : g ≤ 1
    · linarith only [hi,h₁,mul_le_mul_of_nonneg_right h₅.le (sub_nonneg.mpr hg)]
    · have hδ : 0 ≤ 2-δ/2 := by nlinarith only [small,sq_nonneg Y,sq_nonneg (δ-4)]
      exact (mul_nonpos_of_nonneg_of_nonpos hδ (by linarith only [hg])).trans
        (mul_nonneg hY (add_nonneg (nn i.succ) (nn i.castSucc)))
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => link i
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,R.sum_gap,← Finset.mul_sum,
    Finset.sum_add_distrib,left,right] at sum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at sum
  change (2-δ/2)*δ ≤ Y*(Y+Y) at sum
  linarith only [sum,small]

#print axioms Row.height_mass

variable [NeZero k] [NeZero n]
theorem Circuit.height_mass (C : Circuit z L k n) (M : Mesh V T I (Fin k × Fin n))
    (hz : M.coord = z) (hw : M.w = C.w) (hs : M.s = panelSucc k n) :
    k * Real.sqrt ((n-L)-(n-L)^2/4) ≤ ∑ i, (C.walls M hz hw hs).u i := by
  change _ ≤ ∑ i, C.u i
  rw [Fintype.sum_prod_type]
  have h (i : Fin k) : Real.sqrt ((n-L)-(n-L)^2/4) ≤ ∑ j, C.u (i,j) := by
    apply (C.row i).height_mass
    intro j
    have hp := (C.walls M hz hw hs).pyth (i,j)
    change M.len (i,j)^2 = C.g (i,j)^2 + (C.u (M.s (i,j)) - C.u (i,j))^2 at hp
    rw [hs,(C.next i j).2] at hp
    exact (show 1 ≤ M.len (i,j)^2 by nlinarith only [M.len_ge (i,j)]).trans_eq hp
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
#print axioms Circuit.height_mass
end ErdosOlerCore.Delaunay
