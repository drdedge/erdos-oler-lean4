import MeshExact

/-!
# Transport on an indexed triangulated disk

Solve for a constant per face given local data at each end of every
oriented side. The same transport equation works for the six possible
headings and for integer lattice translations. Values on the exterior
are incorporated into the prescribed jumps along the boundary.
-/

namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
  {A : Type*} [AddCommGroup A]

variable [DecidableEq V]

def flux (s d : V) (x y : A) : V → A := Pi.single s x - Pi.single d y

def source (M : Mesh V T I W) (p q : T × Fin 3 → A) (c : T × Fin 3) : V → A :=
  -flux (M.src c) (M.dst c) (p c) (q c)

def jumpValue (M : Mesh V T I W) (p q : T × Fin 3 → A) (x : Edge I W → A) :
    Edge I W → A
  | .inl i => x (.inl i) - p (M.left i) + q (M.right i)
  | .inr i => x (.inr i) - p (M.link i)

/-- Compatibility of the two endpoint equations for each edge. -/
def Matches (M : Mesh V T I W) (p q : T × Fin 3 → A) (x y : Edge I W → A) : Prop :=
  (∀ i, M.jumpValue p q x (.inl i) = y (.inl i) - q (M.left i) + p (M.right i)) ∧
  (∀ i, M.jumpValue p q x (.inr i) = y (.inr i) - q (M.link i))

variable [Fintype I] [Fintype W] [Fintype T]

def loads (M : Mesh V T I W) (x y : Edge I W → A) : V → A :=
  ∑ i, flux (M.ends i).1 (M.ends i).2 (x i) (y i)

theorem div_jump {p q : T × Fin 3 → A} {x y : Edge I W → A}
    (h : M.Matches p q x y) :
    M.divMap (M.jumpValue p q x) =
      M.loads x y + ∑ t, ∑ i, M.source p q (t,i) := by
  let f := M.jumpValue p q x
  let b := fun e => flux (M.ends e).1 (M.ends e).2 (x e) (y e)
  let g := M.source p q
  have hi (i : I) :
      flow (M.ends (.inl i)).1 (M.ends (.inl i)).2 (f (.inl i)) =
        b (.inl i) + (g (M.left i) + g (M.right i)) := by
    unfold flow
    rw [show (Pi.single (M := fun _ => A) (M.ends (.inl i)).2 (f (.inl i))) =
        Pi.single (M.ends (.inl i)).2 (y (.inl i) - q (M.left i) + p (M.right i))
        from congrArg _ (h.1 i)]
    simp only [b,g,source,flux,ends,f,jumpValue,M.src_right,M.dst_right,
      Pi.single_add,Pi.single_sub]
    abel
  have hw (i : W) :
      flow (M.ends (.inr i)).1 (M.ends (.inr i)).2 (f (.inr i)) =
        b (.inr i) + g (M.link i) := by
    unfold flow
    rw [show (Pi.single (M := fun _ => A) (M.ends (.inr i)).2 (f (.inr i))) =
        Pi.single (M.ends (.inr i)).2 (y (.inr i) - q (M.link i)) from congrArg _ (h.2 i)]
    simp only [b,g,source,flux,ends,f,jumpValue,Pi.single_sub]
    abel
  change (∑ i, flow (M.ends i).1 (M.ends i).2 (f i)) = ∑ i, b i + ∑ t, ∑ i, g (t,i)
  rw [← M.regroup g,Fintype.sum_sum_type,Fintype.sum_sum_type b]
  simp_rw [hi,hw,Finset.sum_add_distrib]
  abel

#print axioms div_jump

/-- A change of frame satisfying both endpoint equations. -/
def Frames (M : Mesh V T I W) (p q : T × Fin 3 → A) (x y : Edge I W → A)
    (b : T → A) : Prop :=
  (∀ i, (b (M.left i).1 + p (M.left i)) - (b (M.right i).1 + q (M.right i)) = x (.inl i) ∧
    (b (M.left i).1 + q (M.left i)) - (b (M.right i).1 + p (M.right i)) = y (.inl i)) ∧
  (∀ i, b (M.link i).1 + p (M.link i) = x (.inr i) ∧
    b (M.link i).1 + q (M.link i) = y (.inr i))

omit [Fintype I] [Fintype W] [Fintype T] [DecidableEq V] in
theorem frames {p q : T × Fin 3 → A} {x y : Edge I W → A}
    (h : M.Matches p q x y) {b : T → A} (hb : M.faceMap b = M.jumpValue p q x) :
    M.Frames p q x y b := by
  constructor
  · intro i
    have he := congrFun hb (.inl i)
    have he' := he.trans (h.1 i)
    simp only [faceMap,jumpValue] at he he'
    constructor
    · rw [add_sub_add_comm,he]
      abel
    · rw [add_sub_add_comm,he']
      abel
  · intro i
    have he := congrFun hb (.inr i)
    have he' := he.trans (h.2 i)
    simp only [faceMap,jumpValue] at he he'
    exact ⟨by rw [he,sub_add_cancel],by rw [he',sub_add_cancel]⟩

#print axioms frames

/- Telescoping endpoint contributions from a cyclic boundary. -/
omit [Fintype I] [Fintype T] in
theorem cyclic_load (M : Mesh V T I W) (u v : W → A) :
    (∑ i, flux (M.src (M.link i)) (M.dst (M.link i)) (u i) (v i)) =
    ∑ i, Pi.single (M.w i) (u i - v (M.s.symm i)) := by
  simp only [flux,M.src_link,M.dst_link,Pi.single_sub,Finset.sum_sub_distrib]
  refine congrArg (_ - ·) ?_
  simpa using Equiv.sum_comp M.s (fun i => Pi.single (M := fun _ => A) (M.w i) (v (M.s.symm i)))

#print axioms cyclic_load

end
end ErdosOlerCore.Delaunay.Mesh
