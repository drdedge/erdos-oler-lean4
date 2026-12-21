import CutAtlas
import SingleRoot

/-!
# Signed area on the exposed banks

Count the two banks of every cut edge in the direction opposite the
oriented faces. A wall edge also has two banks, one in the physical
face and the other on the reference polygon. The sum of their
determinants is the boundary area minus the triangle count.
-/

namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section
open DefectClassification

abbrev Bank (I W : Type*) := Edge I W × Bool

variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}

def reverseSide (z : T × Fin 3 → Eis) (c : T × Fin 3) := (finish z c, start z c)

def bank (M : Mesh V T I W) (z : T × Fin 3 → Eis) (u : W → Eis) :
    Bank I W → Eis × Eis
  | (.inl i,true) => reverseSide z (M.left i)
  | (.inl i,false) => reverseSide z (M.right i)
  | (.inr i,true) => reverseSide z (M.link i)
  | (.inr i,false) => (u i, u (M.s i))

def span (e : Eis × Eis) : Eis := e.2 - e.1
def signedEdge (e : Eis × Eis) : ℤ := eisCross e.1 e.2

def exteriorArea [Fintype W] (M : Mesh V T I W) (u : W → Eis) : ℤ :=
  ∑ i, eisCross (u i) (u (M.s i))

namespace Cut.Atlas

variable {C : Cut M} {u : W → Eis} (D : Atlas C u)

theorem off {i : Edge I W} (hi : i ∉ C.edges) :
    M.bank D.z u (i,true) = Prod.swap (M.bank D.z u (i,false)) := by
  have glue : C.Glued D.z u := D.glued
  cases i with
  | inl j => exact Prod.ext (glue.1 j hi).2 (glue.1 j hi).1
  | inr j => exact Prod.ext (glue.2 j hi).2 (glue.2 j hi).1

#print axioms off

theorem reverse_signed (c : T × Fin 3) :
    signedEdge (reverseSide D.z c) = -D.side c := det_swap _ _

#print axioms reverse_signed

variable [Fintype T] [Fintype I] [Fintype W]

theorem bank_area :
    (∑ i, signedEdge (M.bank D.z u i)) = M.exteriorArea u - Fintype.card T := by
  have eq := M.regroup D.side
  simp_rw [D.unit] at eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at eq
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_bool,bank,D.reverse_signed]
  change (∑ i, (-D.side (M.left i) + -D.side (M.right i))) +
    (∑ i, (-D.side (M.link i) + eisCross (u i) (u (M.s i)))) = _
  rw [← eq,exteriorArea]
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib]
  abel

#print axioms bank_area

theorem bank_closed :
    (∑ i, span (M.bank D.z u i)) = 0 := by
  let g := fun c => span (reverseSide D.z c)
  have eq := M.regroup g
  have h (t : T) : ∑ i, g (t,i) = 0 := by
    rw [Fin.sum_univ_three]
    change (D.z (t,1) - D.z (t,2)) + (D.z (t,2) - D.z (t,0)) +
      (D.z (t,0) - D.z (t,1)) = 0
    abel
  simp_rw [h,Finset.sum_const_zero] at eq
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_bool,bank]
  change (∑ i, (g (M.left i) + g (M.right i))) +
    ∑ i, (g (M.link i) + (u (M.s i) - u i)) = 0
  rw [Finset.sum_add_distrib (f := fun i => g (M.link i)),Finset.sum_sub_distrib,
    Equiv.sum_comp M.s u,sub_self,add_zero,eq]

#print axioms bank_closed

end Cut.Atlas

namespace Cut

/-- An enumeration of both banks of the cut, in traversal order. -/
structure Banks (C : Cut M) where
  route : List (Bank I W)
  nodup : route.Nodup
  covers : ∀ i, i ∈ route ↔ i.1 ∈ C.edges

namespace Banks
variable {C : Cut M} (B : Banks C) {u : W → Eis} (D : Atlas C u)

def trace (B : Banks C) (D : Atlas C u) := B.route.map (M.bank D.z u)

variable [Fintype T] [Fintype I] [Fintype W]

omit [Fintype T] in
theorem reduce {A : Type*} [AddCommGroup A] (f : Eis × Eis → A)
    (rev : ∀ p, f (Prod.swap p) = -f p) :
    ((B.trace D).map f).sum = ∑ i, f (M.bank D.z u i) := by
  classical
  rw [trace,List.map_map,← List.sum_toFinset _ B.nodup]
  have h : B.route.toFinset = Finset.univ.filter (fun i : Bank I W => i.1 ∈ C.edges) := by
    ext i
    simp [B.covers]
  rw [h,Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,Fintype.sum_bool]
  by_cases hi : i ∈ C.edges
  · simp [hi]
  · simp [hi,D.off hi,rev]

#print axioms reduce

theorem area :
    ((B.trace D).map signedEdge).sum = M.exteriorArea u - Fintype.card T := by
  rw [B.reduce D signedEdge (fun p => det_swap _ _),D.bank_area]

#print axioms area

theorem closed : ((B.trace D).map span).sum = 0 := by
  rw [B.reduce D span (by intro p; exact (neg_sub _ _).symm),D.bank_closed]

#print axioms closed

end Banks
end Cut
end
end ErdosOlerCore.Delaunay.Mesh
