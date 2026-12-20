import Oler

/-! A container-independent estimate for a finite triangulation.
We use the triangle, flip, and triangulation lemmas of OlerProof (the
public R1.H1 development). Here we sum over all oriented pairs of indices
and keep the boundary contributions explicit for later specializations. -/

open OlerProof
noncomputable section
namespace PolygonOler

variable {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)} {F : Finset (Tri m)}

def charge (q : Fin m → P2) (t : Tri m) (e : Fin m × Fin m) : ℝ :=
  edgeTau (q e.1) (q e.2) (q (oppIdx t e))

def total (q : Fin m → P2) (F : Finset (Tri m)) (e : Fin m × Fin m) : ℝ :=
  ∑ t ∈ F.filter (fun t => e ∈ triEdges t), charge q t e

def allowance (q : Fin m → P2) (B : Finset (Fin m × Fin m)) (e : Fin m × Fin m) : ℝ :=
  if e ∈ B then (dist (q e.1) (q e.2) - 1)/2 else 0

def Minimal (q : Fin m → P2) (B : Finset (Fin m × Fin m)) (F : Finset (Tri m)) : Prop :=
  ∀ G, IsValidTri q B G → G.card = F.card → psi q F ≤ psi q G

theorem paired (v : IsValidTri q B F) (h : Minimal q B F)
    (s : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j))
    (e : Fin m × Fin m) {t u : Tri m} (ht : t ∈ F) (hu : u ∈ F)
    (a : e ∈ triEdges t) (b : e.swap ∈ triEdges u) :
    charge q t e + charge q u e.swap ≤ 0 := by
  obtain ⟨htp,htc⟩ := oppIdx_spec v ht a
  obtain ⟨hup,huc⟩ := oppIdx_spec v hu b
  have hc : 0 ≤ cosAngle (q e.1) (q e.2) (q (oppIdx t e)) +
      cosAngle (q e.2) (q e.1) (q (oppIdx u e.swap)) := by
    by_contra! hn
    obtain ⟨h₁,h₂,h₃⟩ := delaunay_flip_algebra htp hup hn
    obtain ⟨G,hG,hcard,hlt⟩ := flip_valid v ht hu htp hup htc huc h₁ h₂ h₃
    exact (h G hG hcard).not_gt hlt
  have hd := sub_nonneg.mpr (s _ _ (tri_distinct_of_det2_pos htp).1)
  simp only [charge,edgeTau,Prod.fst_swap,Prod.snd_swap]
  rw [dist_comm (q e.2) (q e.1)]
  linarith only [mul_nonneg hd hc]

#print axioms paired

theorem boundary (v : IsValidTri q B F) (s : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j))
    {e : Fin m × Fin m} (he : e ∈ B) :
    total q F e + total q F e.swap ≤ allowance q B e + allowance q B e.swap := by
  obtain ⟨h₁,h₂⟩ := v.edge_bdry e he
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp h₁
  have hmem := Finset.mem_filter.mp (ht.symm ▸ Finset.mem_singleton_self t :
    t ∈ F.filter (fun u => e ∈ triEdges u))
  have ho := (oppIdx_spec v hmem.1 hmem.2).1
  have hn : e.swap ∉ B := fun ha => by
    have := (v.edge_bdry e.swap ha).1
    omega
  simp only [total,ht,Finset.card_eq_zero.mp h₂,Finset.sum_singleton,Finset.sum_empty,
    allowance, ite_eq_left he, ite_eq_right hn,charge]
  linarith only [edgeTau_le_boundary ho (s _ _ (tri_distinct_of_det2_pos ho).1)]

#print axioms boundary

theorem charge_bound (v : IsValidTri q B F) (h : Minimal q B F)
    (s : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)) (e : Fin m × Fin m) :
    total q F e + total q F e.swap ≤ allowance q B e + allowance q B e.swap := by
  by_cases a : e ∈ B
  · exact boundary v s a
  by_cases b : e.swap ∈ B
  · have hh := boundary v s b
    rw [Prod.swap_swap] at hh
    linarith only [hh]
  simp only [allowance,ite_eq_right a,ite_eq_right b,add_zero,total]
  have h₁ := v.edge_int e a b
  rcases Nat.eq_zero_or_pos (F.filter (fun t => e ∈ triEdges t)).card with hz|hp
  · rw [Finset.card_eq_zero.mp hz,Finset.card_eq_zero.mp (h₁.symm.trans hz)]
    simp
  have hc := le_antisymm (v.edge_le_one e) hp
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hc
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (h₁.symm.trans hc)
  rw [ht,hu,Finset.sum_singleton,Finset.sum_singleton]
  have htm : t ∈ F.filter (fun r => e ∈ triEdges r) := by rw [ht]; simp
  have hum : u ∈ F.filter (fun r => e.swap ∈ triEdges r) := by rw [hu]; simp
  obtain ⟨htf,hte⟩ := Finset.mem_filter.mp htm
  obtain ⟨huf,hue⟩ := Finset.mem_filter.mp hum
  exact paired v h s e htf huf hte hue

#print axioms charge_bound


theorem sum_charge (v : IsValidTri q B F) (h : Minimal q B F)
    (s : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)) :
    ∑ t ∈ F, ∑ e ∈ triEdges t, charge q t e ≤
      ((∑ e ∈ B, dist (q e.1) (q e.2)) - B.card)/2 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun e _ => charge_bound v h s e)
  have swap_sum (f : Fin m × Fin m → ℝ) : ∑ e : Fin m × Fin m, f e.swap = ∑ e, f e :=
    Equiv.sum_comp (Equiv.prodComm _ _) f
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, swap_sum,swap_sum] at hs
  have ht : ∑ e, total q F e = ∑ t ∈ F, ∑ e ∈ triEdges t, charge q t e := by
    simp only [total,Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter]
    simp
  have ha : ∑ e, allowance q B e = ((∑ e ∈ B, dist (q e.1) (q e.2)) - B.card)/2 := by
    unfold allowance
    rw [← Finset.sum_filter, ← Finset.sum_div,Finset.sum_sub_distrib]
    simp
  linarith only [hs,ht,ha]

#print axioms sum_charge

theorem face_estimate (v : IsValidTri q B F)
    (s : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)) (t : Tri m) (ht : t ∈ F) :
    (1 : ℝ)/2 ≤ (1 / Real.sqrt 3) * det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1) +
      ∑ e ∈ triEdges t, charge q t e := by
  have ho := v.orient t ht
  obtain ⟨a,b,c⟩ := tri_distinct_of_det2_pos ho
  have h := folkman_graham_local_ineq ho (s _ _ b) (s _ _ c) (s _ _ a)
  rw [sum_triEdges a b c]
  simp only [charge,oppIdx,Prod.mk.injEq,a.symm,c.symm,b.symm,false_and, and_self, ite_true, ite_false]
  rw [edgeTau_symm (q t.1) (q t.2.2)]
  unfold triAreaPt at h
  ring_nf at h ⊢
  linarith only [h]

#print axioms face_estimate

/-- Polygonal Oler estimate for any valid triangulation with the Euler count.
No supporting-half-plane or general position hypothesis is needed here. -/
theorem polygon_bound (v : IsValidTri q B F) (he : 2*m = 2 + F.card + B.card)
    (s : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)) (o : P2) :
    (m : ℝ) ≤ 1 + (1/Real.sqrt 3) * ∑ e ∈ B, crossO o (q e.1) (q e.2) +
      (∑ e ∈ B, dist (q e.1) (q e.2))/2 := by
  classical
  let R := Finset.univ.filter (fun G : Finset (Tri m) => IsValidTri q B G ∧ G.card = F.card)
  have hf : F ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,rfl⟩
  obtain ⟨G,hg,hmin⟩ := Finset.exists_min_image R (psi q) ⟨F,hf⟩
  obtain ⟨vg,hc⟩ := (Finset.mem_filter.mp hg).2
  have hm : Minimal q B G := fun U u hU =>
    hmin U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hU.trans hc⟩)
  have hs := Finset.sum_le_sum (s := G) (face_estimate vg s)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, valid_shoelace_sum vg o,
    Finset.sum_const,nsmul_eq_mul,hc] at hs
  have he' : 2*(m : ℝ) = 2 + F.card + (B.card : ℝ) := by exact_mod_cast he
  linarith only [hs,he',sum_charge vg hm s]

#print axioms polygon_bound

/-- Supporting boundary data for a convex hull in general position. -/
structure Hull (q : Fin m → P2) (B : Finset (Fin m × Fin m)) : Prop where
  gp : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0
  distinct : ∀ e ∈ B, e.1 ≠ e.2
  balanced : ∀ w, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card
  support : ∀ e ∈ B, ∀ i, 0 ≤ det2 (q e.2 - q e.1) (q i - q e.1)

theorem hull_bound (hm : 3 ≤ m) (s : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j))
    (hx : ∀ i j, i < j → (q i) 0 < (q j) 0)
    (hp : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) :
    ∃ B, Hull q B ∧ ∀ o : P2,
      (m : ℝ) ≤ 1 + (1/Real.sqrt 3) * ∑ e ∈ B, crossO o (q e.1) (q e.2) +
      (∑ e ∈ B, dist (q e.1) (q e.2))/2 := by
  obtain ⟨F,B,v,a,b,c,d⟩ := exists_initial_triangulation hm hx hp
  exact ⟨B,⟨hp,a,b,c⟩,polygon_bound v d s⟩

#print axioms hull_bound


/-- First dilate to create slack in the separation, then perturb and sort.
This works independently of the shape of the container. -/
theorem nearby_hull (hm : 3 ≤ m) (s : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (p : Fin m → P2) (B : Finset (Fin m × Fin m)), Hull p B ∧
      (∀ i, ∃ j, ‖p i - (1+2*δ) • q j‖ ≤ δ) ∧
      ∀ o : P2, (m : ℝ) ≤ 1 + (1/Real.sqrt 3) * ∑ e ∈ B, crossO o (p e.1) (p e.2) +
        (∑ e ∈ B, dist (p e.1) (p e.2))/2 := by
  let z (i : Fin m) := (1+2*δ) • q i
  obtain ⟨t,ht,hx,hg⟩ := perturb_prefix z hd m le_rfl
  have hclose (i : Fin m) : dist (t i) (z i) ≤ δ := by rw [dist_eq_norm]; exact ht i
  have hs (i j : Fin m) (h : i ≠ j) : 1 ≤ dist (t i) (t j) := by
    have hsc : 1+2*δ ≤ dist (z i) (z j) := by
      unfold z
      rw [dist_smul₀,Real.norm_of_nonneg (by positivity : 0 ≤ 1+2*δ)]
      exact le_mul_of_one_le_right (by positivity) (s i j h)
    have hi := hclose i
    rw [dist_comm] at hi
    linarith only [dist_triangle (z i) (t i) (z j),dist_triangle (t i) (t j) (z j),hi,
      hclose j,hsc]
  let f := Tuple.sort (fun i => (t i) 0)
  have hm' : Monotone (fun i => (t (f i)) 0) := Tuple.monotone_sort (fun i => (t i) 0)
  obtain ⟨B,hB,hbound⟩ := hull_bound (q := fun i => t (f i)) hm
    (fun i j h => hs _ _ (f.injective.ne h))
    (fun i j h => (hm' h.le).lt_of_ne (hx _ _ (f.injective.ne h.ne)))
    (fun i j k a b c => hg _ _ _ (f.injective.ne a) (f.injective.ne b) (f.injective.ne c))
  exact ⟨_,B,hB,fun i => ⟨f i,ht (f i)⟩,hbound⟩

#print axioms nearby_hull

end PolygonOler
