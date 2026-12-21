import FlipAtlas

/-! Reattach the sides of every flipped quadrilateral. Keeping the old edge
indices permits repeated endpoint pairs after simultaneous exchanges. -/
namespace ErdosOlerCore.HighDefect.FlipDeficit
open Delaunay
noncomputable section
variable {V T I W : Type} [DecidableEq V] {M : Mesh V T I W} [Fintype T]
  {L : Walls M} {k : ℕ} (F : Fin k → Move L)

def localPerm : Equiv.Perm (Bool × Fin 3) where
  toFun x := if x.2 = 0 then (x.1,1) else if x.2 = 1 then (!x.1,0) else x
  invFun x := if x.2 = 0 then (!x.1,1) else if x.2 = 1 then (x.1,0) else x
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide

def pos (u : Fin k × Bool) (j : Fin 3) : T × Fin 3 :=
  ((corner F u).1,(corner F u).2 + j)

def embed (hd : Distinct F) : Fin k × (Bool × Fin 3) ↪ (T × Fin 3) where
  toFun x := pos F (x.1,x.2.1) x.2.2
  inj' := by
    rintro ⟨i,b,j⟩ ⟨i',b',j'⟩ h
    change pos F (i,b) j = pos F (i',b') j' at h
    have h1 : (corner F (i,b)).1 = (corner F (i',b')).1 := by
      have e := congrArg Prod.fst h
      exact e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (face_injective F hd h1)
    have e := congrArg Prod.snd h
    have he : j = j' := add_left_cancel (show (corner F (i,b)).2 + j =
        (corner F (i,b)).2 + j' from e)
    rw [he]

def reindex (hd : Distinct F) : Equiv.Perm (T × Fin 3) :=
  Equiv.Perm.viaEmbedding (Equiv.prodCongr (Equiv.refl (Fin k)) localPerm)  (embed F hd)

variable (hd : Distinct F)

theorem reindex_on (u : Fin k × Bool) (j : Fin 3) :
    reindex F hd (pos F u j) =
      pos F (u.1,(localPerm (u.2,j)).1) (localPerm (u.2,j)).2 :=
  Equiv.Perm.viaEmbedding_apply (Equiv.prodCongr (Equiv.refl (Fin k)) localPerm) (embed F hd) (u.1,u.2,j)

#print axioms reindex_on

include hd in
theorem stable (u : Fin k × Bool) (j : Fin 3) (hj : j ≠ 2) :
    exchanged F (pos F u j) = M.p (pos F u j) := by
  apply preserved
  intro v h
  have h1 : (corner F v).1 = (corner F u).1 := by
    have e := congrArg Prod.fst h
    exact e
  obtain rfl := face_injective F hd h1
  have e := congrArg Prod.snd h.symm
  exact hj (add_left_cancel (show (corner F v).2 + j = (corner F v).2 + 2 from e))

#print axioms stable

def other (u : Fin k × Bool) : Fin k × Bool := (u.1,!u.2)

theorem back (u : Fin k × Bool) : M.src (corner F (other u)) = M.dst (corner F u) := by
  rcases u with ⟨i,_|_⟩
  · exact (M.dst_right (ed F i)).symm
  · exact M.src_right (ed F i)

#print axioms back

theorem pieces (u : Fin k × Bool) (j : Fin 3) :
    segment (exchanged F) (reindex F hd (pos F u j)) =
      if j = 0 then (newTip F u,M.p (corner F u))
      else segment M.p (pos F u j) := by
  rw [reindex_on]
  have e0 (x : Fin k × Bool) : exchanged F (pos F x 0) = M.p (corner F x) := by
    rw [stable F hd _ _ (by decide)]
    simp [pos]
  have e1 (x : Fin k × Bool) : exchanged F (pos F x 1) = M.src (corner F x) :=
    stable F hd _ _ (by decide)
  have e2 (x : Fin k × Bool) : exchanged F (pos F x 2) = newTip F x := changed F hd x
  have s (p : T × Fin 3 → V) (x : Fin k × Bool) (j : Fin 3) :
      segment p (pos F x j) = (p (pos F x (j+1)),p (pos F x (j+2))) := by
    simp [segment,pos,add_assoc]
  fin_cases j
  · change segment (exchanged F) (pos F u 1) = (newTip F u,M.p (corner F u))
    rw [s]
    exact Prod.ext (e2 u) (e0 u)
  · change segment (exchanged F) (pos F (other u) 0) = segment M.p (pos F u 1)
    rw [s,s]
    have e : newTip F (other u) = M.p (corner F u) := by simp [newTip,other]
    have eq : pos F u (1+2) = corner F u := by
      rw [show (1:Fin 3)+2 = 0 by decide]; simp [pos]
    rw [eq]
    exact Prod.ext ((e1 _).trans (back F u)) ((e2 _).trans e)
  · change segment (exchanged F) (pos F u 2) = segment M.p (pos F u 2)
    rw [s,s]
    exact Prod.ext (stable F hd _ _ (by decide)) (stable F hd _ _ (by decide))

#print axioms pieces

theorem unselected (c : T × Fin 3) (hc : ∀ u, corner F u ≠ c) :
    segment (exchanged F) (reindex F hd c) = segment M.p c := by
  by_cases h : c ∈ Set.range (embed F hd)
  · obtain ⟨⟨i,b,j⟩,rfl⟩ := h
    change segment (exchanged F) (reindex F hd (pos F (i,b) j)) = _
    have hn : j ≠ 0 := by
      intro hj
      subst j
      apply hc (i,b)
      change corner F (i,b) = pos F (i,b) 0
      simp [pos]
    exact (pieces F hd (i,b) j).trans (ite_eq_right hn)
  rw [reindex,Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h]
  have hn (j : Fin 3) (u : Fin k × Bool) : slot F u ≠ (c.1,c.2+j) := by
    intro e
    apply h
    refine ⟨(u.1,u.2,c.2 - (corner F u).2),?_⟩
    change pos F u _ = c
    have h1 : (corner F u).1 = c.1 := by have e' := congrArg Prod.fst e; exact e'
    simp [pos,h1]
  rw [segment,segment,preserved _ (hn 1),preserved _ (hn 2)]

#print axioms unselected

theorem interior (i : I) :
    segment (exchanged F) (reindex F hd (M.left i)) =
      (segment (exchanged F) (reindex F hd (M.right i))).swap := by
  by_cases h : ∃ j, ed F j = i
  · obtain ⟨j,rfl⟩ := h
    have e (b : Bool) := pieces F hd (j,b) 0
    simp only [show ∀ u, pos F u 0 = corner F u by simp [pos],ite_true] at e
    rw [show M.left (ed F j) = corner F (j,true) from rfl,
      show M.right (ed F j) = corner F (j,false) from rfl,e,e]
    rfl
  have hn (u : Fin k × Bool) (b : Bool) : corner F u ≠ M.e.symm (.inl (i,b)) := by
    intro e
    apply h
    refine ⟨u.1,?_⟩
    unfold corner Mesh.left Mesh.right at e
    split at e <;> exact (Prod.mk.inj (Sum.inl.inj (M.e.symm.injective e))).1
  rw [unselected F hd (M.left i) (fun u => hn u true),unselected F hd (M.right i) (fun u => hn u false)]
  exact Prod.ext (M.dst_right i).symm (M.src_right i).symm

#print axioms interior

theorem boundary (i : W) :
    segment (exchanged F) (reindex F hd (M.link i)) = (M.w i,M.w (M.s i)) := by
  have hn (u : Fin k × Bool) : corner F u ≠ M.link i := by
    unfold corner Mesh.link Mesh.left Mesh.right
    split <;> simp
  rw [unselected F hd _ hn]
  exact Prod.ext (M.src_link i) (M.dst_link i)

#print axioms boundary

/-- The same interior and boundary indices pair every side of the
exchanged triangles. They are incidence indices, even if two new
diagonals happen to have the same endpoints. -/
def attached : (T × Fin 3) ≃ ((I × Bool) ⊕ W) :=
  (reindex F hd).symm.trans M.e

theorem attached_pair (i : I) (b : Bool) :
    segment (exchanged F) ((attached F hd).symm (.inl (i,b))) =
      (segment (exchanged F) ((attached F hd).symm (.inl (i,!b)))).swap := by
  cases b
  · exact (congrArg Prod.swap (interior F hd i)).symm
  · exact interior F hd i

#print axioms attached_pair

theorem attached_link (i : W) :
    segment (exchanged F) ((attached F hd).symm (.inr i)) = (M.w i,M.w (M.s i)) :=
  boundary F hd i

#print axioms attached_link

include hd in
/-- The oriented signed areas of the new faces telescope to the original
wall sum for every assignment of coordinates, without nonoverlap. -/
theorem attached_area [Fintype I] [Fintype W] (p : V → Eis) :
    (∑ t, ∑ i, det (segment (p ∘ exchanged F)) (t,i)) =
      ∑ i, eisCross (p (M.w i)) (p (M.w (M.s i))) := by
  let g := det (segment (p ∘ exchanged F))
  have h := Equiv.sum_comp (attached F hd).symm g
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have inn (i : I) : g ((attached F hd).symm (.inl (i,true))) +
      g ((attached F hd).symm (.inl (i,false))) = 0 := by
    apply reverse_flux
    exact congrArg (Prod.map p p) (attached_pair F hd i true)
  have out (i : W) : g ((attached F hd).symm (.inr i)) =
      eisCross (p (M.w i)) (p (M.w (M.s i))) := by
    have e := congrArg (Prod.map p p) (attached_link F hd i)
    exact congrArg (fun x : Eis × Eis => eisCross x.1 x.2) e
  simp only [Fintype.sum_bool,inn,Finset.sum_const_zero,zero_add,out] at h
  exact h.symm

#print axioms attached_area

end
end ErdosOlerCore.HighDefect.FlipDeficit
