import CutTranslation

/-!
# A lattice development for a mesh cut through the defects

The exterior is prescribed by a walk of unit steps turning at each
boundary site by its reference exterior angle. The local construction
gives an oriented unit triangle at each face. On every uncut edge
both endpoints agree, including at uncut wall links.
-/

namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}

def axial (d : Sixth) := eisDir ⟨d.val,ZMod.val_lt _⟩

theorem dir_reverse : ∀ d : Sixth, axial (d+3) = -axial d := by decide

#print axioms dir_reverse

def chart (d : Sixth) : Fin 3 → Eis := ![0, axial (d+4), -axial (d+2)]

theorem chart_edge : ∀ (d : Sixth) (i : Fin 3),
    chart d (i+2) - chart d (i+1) = axial (d + 2*(i.val : Sixth)) := by decide

#print axioms chart_edge

theorem chart_area : ∀ d : Sixth, eisCross (chart d 1) (chart d 2) = 1 := by decide

#print axioms chart_area

theorem triangle_sum (a b c : Eis) :
    eisCross (a+b) (a+c) + eisCross (a+c) a + eisCross a (a+b) = eisCross b c := by
  simp only [eisCross,Prod.fst_add,Prod.snd_add]
  ring

#print axioms triangle_sum

def localChart (b : T → Sixth) (c : T × Fin 3) := chart (b c.1) c.2

theorem local_edge (b : T → Sixth) (c : T × Fin 3) :
    finish (localChart b) c - start (localChart b) c = axial (heading b c) :=
  chart_edge _ _

#print axioms local_edge

def BoundaryWalk (L : Walls M) (u : W → Eis) : Prop :=
  ∃ d : W → Sixth,
    (∀ i, d i - d (M.s.symm i) = 3 - (L.t (M.w i) : Sixth)) ∧
    ∀ i, u (M.s i) - u i = axial (d i)

namespace Cut
variable (C : Cut M)

structure Atlas (C : Cut M) (u : W → Eis) where
  b : T → Sixth
  a : T → Eis
  glued : C.Glued (fun c => a c.1 + localChart b c) u

namespace Atlas
variable {C} {u : W → Eis} (D : Atlas C u)

def z (D : Atlas C u) (c : T × Fin 3) := D.a c.1 + localChart D.b c

theorem step (c : T × Fin 3) : finish D.z c - start D.z c = axial (heading D.b c) := by
  change D.a c.1 + finish (localChart D.b) c - (D.a c.1 + start (localChart D.b) c) = _
  rw [add_sub_add_left_eq_sub,local_edge]

#print axioms step

def side (D : Atlas C u) (c : T × Fin 3) : ℤ := eisCross (start D.z c) (finish D.z c)

theorem unit (t : T) : ∑ i, D.side (t,i) = 1 := by
  rw [Fin.sum_univ_three]
  let p := D.a t
  let f := chart (D.b t)
  change eisCross (p + f 1) (p + f 2) + eisCross (p + f 2) (p + f 0) +
    eisCross (p + f 0) (p + f 1) = 1
  rw [show f 0 = 0 from rfl,add_zero,triangle_sum,chart_area]

#print axioms unit
end Atlas

variable [DecidableEq V] [Fintype V] [Fintype T] [Fintype I] [Fintype W]

theorem develop (H : L.Tight) (cycle : ∀ i k, ∃ n : ℕ, (M.s^[n]) i = k)
    (hC : C.Spans L) {u : W → Eis} (walk : BoundaryWalk L u) :
    Nonempty (Atlas C u) := by
  obtain ⟨d,hd,step⟩ := walk
  obtain ⟨b,hi,hw⟩ := C.orient_cut H cycle hC d hd
  have h : C.Parallel (localChart b) u := by
    constructor
    · intro i h
      rw [local_edge,← neg_sub (finish _ (M.right i)),local_edge,← dir_reverse,
        (sub_eq_iff_eq_add.mp (hi i h)),add_comm (3:Sixth)]
    · intro i h
      rw [local_edge,hw i h,step]
  obtain ⟨a,ha⟩ := C.translate H cycle h
  exact ⟨b,a,ha⟩

#print axioms develop
end Cut
end
end ErdosOlerCore.Delaunay.Mesh
