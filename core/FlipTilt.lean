import TiltOrientation
import FlipPairing

/-!
# Local sector corrections for a batch of flips

Mark a single side in each of the affected faces, and increase the
heading of the next side by one. Its divergence contribution moves a
unit of defect from an old endpoint to a tip.
-/

namespace ErdosOlerCore.HighDefect.FlipDeficit
open Delaunay Delaunay.Mesh Delaunay.Mesh.Seam
noncomputable section
open scoped Classical
variable {V T I W : Type} [DecidableEq V] {M : Mesh V T I W} [Fintype T]
  {L : Walls M} {k : ℕ} (F : Fin k → Move L)

def shape : T → Shape :=
  Function.extend (fun u => (corner F u).1) (fun u => some (corner F u).2) (fun _ => none)

theorem shape_on (hd : Distinct F) (u : Fin k × Bool) :
    shape F (corner F u).1 = some (corner F u).2 :=
  (face_injective F hd).extend_apply _ _ _

#print axioms shape_on

theorem shape_iff (hd : Distinct F) (c : T × Fin 3) :
    shape F c.1 = some c.2 ↔ ∃ u, corner F u = c := by
  constructor
  · intro h
    by_cases he : ∃ u, (corner F u).1 = c.1
    · obtain ⟨u,hu⟩ := he
      rw [← hu,shape_on F hd] at h
      exact ⟨u,Prod.ext hu (Option.some.inj h)⟩
    · simp [shape,Function.extend,he] at h
  · rintro ⟨u,rfl⟩
    exact shape_on F hd u

#print axioms shape_iff

theorem shape_bit (u : Fin k × Bool) :
    M.e (corner F u) = .inl (ed F u.1,u.2) := by
  rcases u with ⟨i,_|_⟩ <;> simp [corner,Mesh.left,Mesh.right]

#print axioms shape_bit

theorem shape_matched (hd : Distinct F) : Matched M (shape F) := by
  have h (c : T × Fin 3) : long (shape F) c = true ↔ ∃ u, corner F u = c := by
    simp only [long,longFlag,decide_eq_true_eq]
    exact shape_iff F hd c
  constructor
  · intro i
    apply Bool.eq_iff_iff.mpr
    rw [h,h]
    constructor
    · rintro ⟨u,hu⟩
      have eq := shape_bit F u
      rw [hu,left,Equiv.apply_symm_apply] at eq
      have he := congrArg Prod.fst (Sum.inl.inj eq)
      exact ⟨(u.1,false),by change i = ed F u.1 at he; rw [he]; rfl⟩
    · rintro ⟨u,hu⟩
      have eq := shape_bit F u
      rw [hu,right,Equiv.apply_symm_apply] at eq
      have he := congrArg Prod.fst (Sum.inl.inj eq)
      exact ⟨(u.1,true),by change i = ed F u.1 at he; rw [he]; rfl⟩
  · intro i
    apply Bool.eq_false_iff.mpr
    rw [Ne,h]
    rintro ⟨u,hu⟩
    have eq := shape_bit F u
    rw [hu,link,Equiv.apply_symm_apply] at eq
    contradiction

#print axioms shape_matched

def bumped (u : Fin k × Bool) : T × Fin 3 :=
  ((corner F u).1,(corner F u).2+1)

theorem bump_on (hd : Distinct F) (u : Fin k × Bool) :
    changeDir (shape F) (bumped F u) = 1 := by
  simp only [changeDir,extra,bumped,shape_on F hd]
  rw [show ∀ i : Fin 3, i+1+2 = i by decide,ite_eq_left rfl]

#print axioms bump_on

theorem bump_off (hd : Distinct F) (c : T × Fin 3) (hc : ∀ u, bumped F u ≠ c) :
    changeDir (shape F) c = 0 := by
  unfold changeDir extra
  split
  · rename_i h
    obtain ⟨u,hu⟩ := (shape_iff F hd (c.1,c.2+2)).mp h
    exfalso
    apply hc u
    rw [bumped,hu]
    exact Prod.ext rfl ((show ∀ i : Fin 3, i+2+1 = i by decide) c.2)
  · rfl

#print axioms bump_off

theorem bump_flow (hd : Distinct F) (u : Fin k × Bool) :
    flow (M.dst (bumped F u)) (M.src (bumped F u)) (changeDir (shape F) (bumped F u)) =
    flow (M.p (corner F u)) (M.dst (corner F u)) (1 : Sixth) := by
  rw [bump_on F hd]
  generalize hc : corner F u = c
  unfold bumped
  rw [hc]
  obtain ⟨t,i⟩ := c
  fin_cases i <;> rfl

#print axioms bump_flow

theorem hits (a b v : V) (h : a ≠ b) :
    Pi.single (M := fun _ => Sixth) a 1 v + Pi.single (M := fun _ => Sixth) b 1 v = (hit a b v : Sixth) := by
  unfold hit
  simp only [Pi.single_apply]
  split_ifs <;> norm_num <;> grind

#print axioms hits

variable [Fintype I] [Fintype W]

theorem tilt_div (hd : Distinct F) (v : V) :
    M.divMap (correction M (shape F)) v = (batch F v : Sixth) - (L.defect v : Sixth) := by
  let g := fun c => flow (M.dst c) (M.src c) (changeDir (shape F) c)
  have hi : Function.Injective (bumped F) := fun _ _ h =>
    face_injective F hd (by have e := congrArg Prod.fst h; exact e)
  have hr : ∑ c ∈ Finset.univ.image (bumped F), g c = ∑ c, g c := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    have h : ∀ u, bumped F u ≠ c := fun u e =>
      hc (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,e⟩)
    simp [g,bump_off F hd c h,flow]
  rw [correction_div,← hr,Finset.sum_image hi.injOn,Fintype.sum_prod_type,Finset.sum_apply]
  simp only [batch,Int.cast_sub,Int.cast_add,Int.cast_sum]
  rw [show ∀ a b c : Sixth, a - b + c - a = c - b by intros; abel,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [g,bump_flow F hd]
  change (flow (M.p (M.left (ed F i))) (M.dst (M.left (ed F i))) (1 : Sixth) +
    flow (M.p (M.right (ed F i))) (M.dst (M.right (ed F i))) (1 : Sixth)) v = _
  rw [M.dst_right,← hits _ _ _ (ne_adj (F i).original),
    ← hits _ _ _ (opposite_incidence (F i).edge).1]
  have he := (F i).edge.choose_spec
  change same (M.src (M.left (ed F i))) (M.dst (M.left (ed F i))) (F i).a (F i).b ∧
    same (M.p (M.left (ed F i))) (M.p (M.right (ed F i))) (F i).x (F i).y at he
  simp only [flow,Pi.add_apply,Pi.sub_apply]
  rcases he with ⟨(⟨a,b⟩|⟨a,b⟩),(⟨x,y⟩|⟨x,y⟩)⟩ <;> rw [a,b,x,y] <;> abel

#print axioms tilt_div
end
end ErdosOlerCore.HighDefect.FlipDeficit
