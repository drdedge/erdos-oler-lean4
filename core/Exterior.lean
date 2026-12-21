import TriangleWeights
import WallCorrection

/-! Exterior summation in Section 9. Interior edges occur twice. A side with
one exterior incident face is either a wall or an interface with the patch.
Patch walls have no occurrence in the exterior incidence bijection. -/
namespace ErdosOlerCore.Exterior
noncomputable section
variable {F I W R M : Type*} [Fintype F] [Fintype I] [Fintype W] [Fintype R] [Fintype M]

/-- A coefficient cap of zero retains the full H saving.
A cap of one retains just the opposite p term. -/
def rim (x θ cap : ℝ) := pFn x θ + (cap - 1) * Hsq x

structure Across (x a b q cap : ℝ) : Prop where
  q_le : max 0 q ≤ cap
  angle : b ≤ 120
  delaunay : a + b ≤ 180
  cosine : b > 90 → 2 + 2 * Real.sin ((b - 90) * Real.pi / 180) ≤ x

theorem interface {x a b q cap : ℝ} (hx : 1 ≤ x) (ha : a ≤ 120)
    (ca : a > 90 → 2 + 2 * Real.sin ((a - 90) * Real.pi / 180) ≤ x)
    (h : Across x a b q cap) :
    -rim x b cap ≤ edgeCharge x a q := by
  have hh : 0 ≤ Hsq x := mul_nonneg (by norm_num) (le_min (by linarith) (by norm_num))
  unfold rim edgeCharge
  linarith [p_pair_nonneg ha h.angle h.delaunay ca h.cosine,
    mul_le_mul_of_nonneg_right h.q_le hh]

#print axioms interface

theorem patch_wall {l θ cap : ℝ} (hl : 1 ≤ l) (hc : 0 ≤ cap) (ha : θ ≤ 120)
    (ca : θ > 90 → 2 + 2 * Real.sin ((θ - 90) * Real.pi / 180) ≤ l^2) :
    0 ≤ 100 * (l - 1) + rim (l^2) θ cap := by
  have hh : 0 ≤ Hsq (l^2) := mul_nonneg (by norm_num) (le_min (by nlinarith) (by norm_num))
  have h := boundary_loss_bound hl
  unfold rim
  linarith [(abs_le.mp (abs_pFn_le ha ca)).1, mul_nonneg hc hh]

#print axioms patch_wall

variable (e : (F × Fin 3) ≃ ((I × Bool) ⊕ (W ⊕ R)))
    (X θ : F × Fin 3 → ℝ) (area : F → ℝ) (A : F × Fin 3 → ℝ)
    (len : W → ℝ) (b cap : R → ℝ)

def edge (r : R) := e.symm (.inr (.inr r))

structure Tests : Prop where
  metric : DiskMetric X θ area
  hw : ∀ p, oppositeWeight A p ≤ 2
  shared : ∀ i, X (e.symm (.inl (i,true))) = X (e.symm (.inl (i,false)))
  angle : ∀ i, θ (e.symm (.inl (i,true))) + θ (e.symm (.inl (i,false))) ≤ 180
  weights : ∀ i, oppositeWeight A (e.symm (.inl (i,true))) +
      oppositeWeight A (e.symm (.inl (i,false))) ≤ 2
  lengths : ∀ w, X (e.symm (.inr (.inl w))) = len w ^ 2
  unit : ∀ w, 1 ≤ len w
  across : ∀ r, Across (X (edge e r)) (θ (edge e r)) (b r) (oppositeWeight A (edge e r)) (cap r)

def raw := ∑ f, ∑ j, A (f,j)*(60-θ (f,j))

theorem faces (h : Tests e X θ area A len b cap) :
    raw θ A ≤ 100 * ((∑ f, (area f - 1)) + ∑ w, (len w - 1)) +
      ∑ r, rim (X (edge e r)) (b r) (cap r) := by
  let charge := fun p => edgeCharge (X (e.symm p)) (θ (e.symm p)) (oppositeWeight A (e.symm p))
  let cost : W ⊕ R → ℝ := Sum.elim len (fun r => 1 + rim (X (edge e r)) (b r) (cap r) / 100)
  have hs := disk_sum e charge (fun f => ∑ j, A (f,j)*(60-θ (f,j))) area cost
  have hf : ∀ f, (∑ j, A (f,j)*(60-θ (f,j))) + ∑ j, charge (e (f,j)) ≤
      100*(area f-1) := by
    intro f
    simp only [charge, Equiv.symm_apply_apply]
    exact h.metric.local_bound h.hw f
  have hi : ∀ i, 0 ≤ charge (.inl (i,true)) + charge (.inl (i,false)) := by
    intro i
    obtain ⟨hx,ha,hca⟩ := h.metric.side (e.symm (.inl (i,true)))
    obtain ⟨_,hb,hcb⟩ := h.metric.side (e.symm (.inl (i,false)))
    unfold charge
    rw [← h.shared i] at hcb ⊢
    exact interior_charge hx ha hb (h.angle i) hca hcb (h.hw _) (h.hw _) (h.weights i)
  have hw : ∀ w, -100*(cost w-1) ≤ charge (.inr w) := by
    rintro (w|r)
    · obtain ⟨_,ha,hca⟩ := h.metric.side (e.symm (.inr (.inl w)))
      unfold charge
      rw [h.lengths w] at hca ⊢
      exact boundary_charge (h.unit w) ha hca (h.hw _)
    · obtain ⟨hx,ha,hca⟩ := h.metric.side (edge e r)
      have hr := interface hx ha hca (h.across r)
      change -100*(1 + rim (X (edge e r)) (b r) (cap r)/100-1) ≤
        edgeCharge (X (edge e r)) (θ (edge e r)) (oppositeWeight A (edge e r))
      linarith
  specialize hs hf hi hw
  rw [Fintype.sum_sum_type] at hs
  simp only [cost, Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left, ← Finset.sum_div] at hs
  unfold raw
  linarith

#print axioms faces

/-- The wall allowance covers the mixed spoke even at maximal drop 7/3. -/
theorem wall_reserve {height Eb J : ℝ} (hh : 0 ≤ height)
    (he : 2 * (Real.sqrt 3 - 1) * height ≤ Eb)
    (hj : J ≤ 2 * (2 - Real.sqrt 3) * height) :
    140 * height + 10 * J ≤ 100 * Eb := by
  have hc : 140 + 20*(2 - Real.sqrt 3) ≤ 200*(Real.sqrt 3 - 1) :=
    by linarith [fan_leftover_coeff]
  linarith [mul_le_mul_of_nonneg_right hc hh]

#print axioms wall_reserve

/-- The correction uses all wall vertices, including those absent from
the exterior subcomplex. Set J to zero if there is no mixed spoke. -/
structure WallData (V : Type*) [Fintype V] (Eb J : ℝ) where
  s : Equiv.Perm V
  weight : V → ℝ
  ψ : V → ℝ
  height : V → ℝ
  length : V → ℝ
  nonneg : ∀ i, 0 ≤ height i
  small : ∀ i, |ψ i| ≤ 30
  unit : ∀ i, 1 ≤ length i
  rise : ∀ i, height (s i) - height i = length i * Real.sin (ψ i * Real.pi / 180)
  drop : ∀ i, 0 < height i →
    max 0 (weight i - weight (s i)) + max 0 (weight i - weight (s.symm i)) ≤ 7 / 3
  budget : 2 * (Real.sqrt 3 - 1) * (∑ i, height i) ≤ Eb
  mixed : J ≤ 2 * (2 - Real.sqrt 3) * (∑ i, height i)

variable {V : Type*} [Fintype V] {Eb J : ℝ}

def WallData.correction (d : WallData V Eb J) :=
  ∑ i, d.weight i * (d.ψ (d.s.symm i) - d.ψ i)

theorem WallData.reserve (d : WallData V Eb J) :
    d.correction + 10 * J ≤ 100 * Eb := by
  have hr := wall_reserve (Finset.sum_nonneg (fun i _ => d.nonneg i)) d.budget d.mixed
  have hw := wall_correction d.s d.weight d.ψ d.height d.length (7/3)
    d.nonneg d.small d.unit d.rise d.drop
  unfold correction
  linarith

#print axioms WallData.reserve

/-- Boundary sides belonging only to the patch, with their opposite angle. -/
structure Missing where
  l : ℝ
  angle : ℝ
  cap : ℝ
  unit : 1 ≤ l
  nonneg : 0 ≤ cap
  small : angle ≤ 120
  cosine : angle > 90 → 2 + 2 * Real.sin ((angle - 90) * Real.pi / 180) ≤ l^2

def Missing.cost (m : Missing) := rim (m.l^2) m.angle m.cap

theorem corrected (h : Tests e X θ area A len b cap) (d : WallData V Eb J)
    (m : M → Missing) {S Wstar Rsum : ℝ}
    (hs : S = raw θ A + d.correction)
    (hw : Wstar = (∑ f, (area f-1)) + (∑ w, (len w-1)) +
      (∑ i, ((m i).l-1)) + Eb + J)
    (hr : Rsum = (∑ r, rim (X (edge e r)) (b r) (cap r)) + ∑ i, (m i).cost) :
    S ≤ 100 * Wstar - 110 * J + Rsum := by
  have hm := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    patch_wall (m i).unit (m i).nonneg (m i).small (m i).cosine)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
  unfold Missing.cost at hr
  linarith [faces e X θ area A len b cap h, d.reserve]

#print axioms corrected

end
end ErdosOlerCore.Exterior
