import CutAtlas

/-!
# Local chart of a selected rhombus

Keep the original mesh and draw the two adjacent faces across the
long diagonal. Each is now a 30°–120°–30° triangle of signed area one.
The selected diagonal has vector v + rot60 v. The side following it
advances one extra sixth-turn, accounting for the changed defects.
-/
namespace ErdosOlerCore.Delaunay.Mesh.Seam
noncomputable section

abbrev Shape := Option (Fin 3)

def longFlag (s : Shape) (i : Fin 3) := decide (s = some i)
def extra (s : Shape) (i : Fin 3) : Sixth := if s = some (i+2) then 1 else 0

def vector (long : Bool) (d : Sixth) : Eis :=
  if long then axial d + rot60 (axial d) else axial d

def vec (s : Shape) (d : Sixth) (i : Fin 3) :=
  vector (longFlag s i) (d + 2 * (i.val : Sixth) + extra s i)

def shapeChart (s : Shape) (d : Sixth) : Fin 3 → Eis :=
  ![0,vec s d 2,-vec s d 1]

theorem shape_area (s : Shape) : ∀ d : Sixth,
    eisCross (shapeChart s d 1) (shapeChart s d 2) = 1 := by
  cases s with
  | none => decide
  | some i => fin_cases i <;> decide

#print axioms shape_area

theorem shape_span (s : Shape) : ∀ (d : Sixth) (i : Fin 3),
    shapeChart s d (i+2) - shapeChart s d (i+1) = vec s d i := by
  cases s with
  | none => decide
  | some i => fin_cases i <;> decide

#print axioms shape_span

theorem vector_flip : ∀ (k : Bool) (d : Sixth), vector k (3+d) = -vector k d := by decide
#print axioms vector_flip

theorem vector_forward : ∀ (k : Bool) (d : Sixth),
    vector k (1+3+d) = rot60 (-vector k d) := by decide
#print axioms vector_forward

theorem vector_backward : ∀ (k : Bool) (d : Sixth),
    vector k d = rot60 (-vector k (-1+3+d)) := by decide
#print axioms vector_backward

theorem wall_forward : ∀ d : Sixth, axial (1 + d) = rot60 (axial d) := by decide
#print axioms wall_forward

theorem wall_backward : ∀ d : Sixth, -axial d = rot60 (-axial (-1 + d)) := by decide
#print axioms wall_backward

variable {T : Type*}

def liftFace (s : T → Shape) (b : T → Sixth) (c : T × Fin 3) :=
  shapeChart (s c.1) (b c.1) c.2

def code (s : T → Shape) (b : T → Sixth) (c : T × Fin 3) :=
  heading b c + extra (s c.1) c.2

def long (s : T → Shape) (c : T × Fin 3) := longFlag (s c.1) c.2

theorem edge (s : T → Shape) (b : T → Sixth) (c : T × Fin 3) :
    finish (liftFace s b) c - start (liftFace s b) c = vector (long s c) (code s b c) :=
  shape_span _ _ _

#print axioms edge

theorem area (s : T → Shape) (b : T → Sixth) (a : T → Eis) (t : T) :
    let z := fun c => a c.1 + liftFace s b c
    ∑ i, eisCross (finish z (t,i)) (start z (t,i)) = -1 := by
  intro z
  rw [Fin.sum_univ_three]
  let f := shapeChart (s t) (b t)
  let p := a t
  change eisCross (p + f 2) (p + f 1) + eisCross (p + f 0) (p + f 2) +
    eisCross (p + f 1) (p + f 0) = -1
  rw [show f 0 = 0 from rfl,add_zero]
  have h : eisCross (f 1) (f 2) = 1 := shape_area _ _
  simp only [eisCross,Prod.fst_add,Prod.snd_add] at h ⊢
  linarith

#print axioms area
end
end ErdosOlerCore.Delaunay.Mesh.Seam
