import BankPotential
import RootPattern

/-!
# Cancellation across a single chain

At each original vertex the signed point masses contributed by the
two banks have zero total divergence. Injectivity of the starting
vertices and of the ending vertices allows the determinant potential
to be applied to these masses before summing.
-/
namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section
open DefectClassification
variable {V T I W N : Type*} {M : Mesh V T I W} {C : Cut M}
  {u : W → Eis}

namespace Seam

structure Chain (C : Cut M) (N : Type*) where
  side : N → Bank I W
  distinct : Function.Injective (fun i => (side i).1)
  entries : Function.Injective (fun i => M.origin (side i))
  exits : Function.Injective (fun i => M.target (side i))
  cover : C.edges = Set.range (fun i => (side i).1)

/-- Local drawings need the right signed area, even when an old
diagonal is replaced by the long diagonal of a unit rhombus. -/
structure Drawing (C : Cut M) (u : W → Eis) where
  z : T × Fin 3 → Eis
  glued : C.Glued z u
  unit : ∀ t, ∑ i, eisCross (finish z (t,i)) (start z (t,i)) = -1

namespace Drawing
variable (D : Drawing C u)

def point (b : Bank I W) := (M.bank D.z u b).1
def tip (b : Bank I W) := (M.bank D.z u b).2

theorem off {i : Edge I W} (hi : i ∉ C.edges) :
    M.bank D.z u (i,true) = Prod.swap (M.bank D.z u (i,false)) := by
  cases i with
  | inl j => exact Prod.ext (D.glued.1 j hi).2 (D.glued.1 j hi).1
  | inr j => exact Prod.ext (D.glued.2 j hi).2 (D.glued.2 j hi).1

#print axioms off

theorem bank_area [Fintype T] [Fintype I] [Fintype W] :
    (∑ i, signedEdge (M.bank D.z u i)) = M.exteriorArea u - Fintype.card T := by
  let g := fun c => eisCross (finish D.z c) (start D.z c)
  have eq := M.regroup g
  unfold g at eq
  simp_rw [D.unit] at eq
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_bool,bank]
  change (∑ i, (g (M.left i) + g (M.right i))) +
    ∑ i, (g (M.link i) + eisCross (u i) (u (M.s i))) = _
  rw [Finset.sum_add_distrib (f := fun i => g (M.link i)),← add_assoc]
  unfold g
  rw [eq,exteriorArea]
  simp [sub_eq_add_neg,add_comm]

#print axioms bank_area
end Drawing

variable (D : Drawing C u) [DecidableEq V]

def bankFlux (D : Drawing C u) (a : Bank I W) : V → Mass :=
  flux (M.origin a) (M.target a) (delta (D.point a)) (delta (D.tip a))

theorem balance [Fintype T] [Fintype I] [Fintype W] :
    ∑ a, bankFlux D a = 0 := by
  let g := fun c => flux (M.dst c) (M.src c) (delta (finish D.z c)) (delta (start D.z c))
  have eq := M.regroup g
  have hz (t : T) : ∑ j, g (t,j) = 0 := by
    let f (k : Fin 3) := Pi.single (M := fun _ => Mass) (M.p (t,k)) (delta (D.z (t,k)))
    rw [Fin.sum_univ_three]
    change (f 2 - f 1) + (f 0 - f 2) + (f 1 - f 0) = 0
    abel
  have hw : (∑ i, flux (M.src (M.link i)) (M.dst (M.link i))
      (delta (u i)) (delta (u (M.s i)))) = 0 := by
    rw [M.cyclic_load (fun i => delta (u i)) (fun i => delta (u (M.s i)))]
    simp
  simp_rw [hz,Finset.sum_const_zero] at eq
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  have inner (i : I) : bankFlux D (.inl i,false) = g (M.right i) := by
    unfold g
    rw [M.src_right,M.dst_right]
    rfl
  simp only [Fintype.sum_bool,inner]
  change (∑ i, (g (M.left i)+g (M.right i))) + ∑ i, (g (M.link i) +
    flux (M.src (M.link i)) (M.dst (M.link i)) (delta (u i)) (delta (u (M.s i)))) = 0
  rw [Finset.sum_add_distrib (f := fun i => g (M.link i)),hw,add_zero,eq]

#print axioms balance

theorem mates (a : Bank I W) :
    bankFlux D a + bankFlux D (mate a) =
    flux (M.origin a) (M.target a) (pair (D.point a) (D.tip (mate a)))
      (pair (D.tip a) (D.point (mate a))) := by
  have h : M.origin (mate a) = M.target a ∧ M.target (mate a) = M.origin a := by
    rcases a with ⟨e,k⟩
    cases k <;> exact ⟨rfl,rfl⟩
  simp only [bankFlux,flux,h.1,h.2,pair,Pi.single_sub]
  abel

#print axioms mates

theorem flux_off (e : Edge I W) (he : e ∉ C.edges) :
    bankFlux D (e,true) + bankFlux D (e,false) = 0 := by
  simp [bankFlux,flux,origin,target,Drawing.point,Drawing.tip,D.off he,sub_eq_add_neg]

#print axioms flux_off

omit [DecidableEq V] in
theorem signed_off (e : Edge I W) (he : e ∉ C.edges) :
    signedEdge (M.bank D.z u (e,true)) + signedEdge (M.bank D.z u (e,false)) = 0 := by
  rw [D.off he]
  exact add_eq_zero_iff_eq_neg.mpr (det_swap _ _)

#print axioms signed_off

namespace Chain
variable [Fintype N] [Fintype I] [Fintype W] (S : Chain C N)

include S in
omit [DecidableEq V] in
theorem regroup {A : Type*} [AddCommGroup A] (f : Bank I W → A)
    (off : ∀ e ∉ C.edges, f (e,true) + f (e,false) = 0) :
    ∑ a, f a = ∑ i, (f (S.side i) + f (mate (S.side i))) := by
  classical
  rw [Fintype.sum_prod_type]
  let e (i : N) := (S.side i).1
  let g (a : Edge I W) := ∑ k, f (a,k)
  have sub : (∑ a ∈ Finset.univ.image e, g a) = ∑ a, g a := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    rw [show g a = f (a,true) + f (a,false) from Fintype.sum_bool _]
    apply off
    rw [S.cover]
    exact fun ⟨i,hi⟩ => ha (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
  change ∑ a, g a = _
  rw [← sub,Finset.sum_image S.distinct.injOn]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [Fintype.sum_bool]
  rcases S.side i with ⟨a,k⟩
  cases k
  · exact add_comm _ _
  · rfl

#print axioms regroup

variable [Fintype T] [Fintype V]

theorem zero (rotation : ∀ i, let a := S.side i
      D.point (mate a) - D.tip (mate a) = rot60 (D.tip a - D.point a)) :
    M.exteriorArea u = Fintype.card T := by
  have mass := balance D
  rw [S.regroup _ (flux_off D)] at mass
  simp_rw [mates] at mass
  have h := telescope S.entries S.exits _ _ mass
  have e := D.bank_area
  rw [S.regroup _ (signed_off D)] at e
  apply sub_eq_zero.mp
  rw [← e,← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [energy_pair,energy_pair,← difference (rotation i)]
  change eisCross _ _ + eisCross _ _ = eisCross _ _ - eisCross _ _
  rw [sub_eq_add_neg,det_swap (D.tip (mate (S.side i)))]
  simp [Drawing.tip,Drawing.point]

#print axioms zero
end Chain
end Seam
end
end ErdosOlerCore.Delaunay.Mesh
