import CutFan

/-! From a list of consecutive banks to the signed moment of its
closed displacement word. This also rules out a flat disk. -/
namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section
open DefectClassification
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}

namespace Cut
variable {C : Cut M} {u : W → Eis}

/-- The route has a fan from the end of each side to the next. -/
def Linked (C : Cut M) (L : Walls M) (w : List (Bank I W)) : Prop :=
  w.IsChain (fun a b => ∃ n, Angle C L a b n)

theorem sum_step (p q r : Eis) :
    eisCross p q + eisCross q r =
      eisCross (q-p) r + eisCross p ((q-p)+r) := by
  simp only [eisCross,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  ring

#print axioms sum_step

theorem signed_walk (D : Atlas C u) (walk : BoundaryWalk L u) (a : Bank I W)
    (t : List (Bank I W)) (ht : C.Linked L (a::t)) :
    ((a::t).map (signedEdge ∘ M.bank D.z u)).sum =
    moment ((a::t).map D.dir) + eisCross (D.point a) ((a::t).map D.dir).sum := by
  induction t generalizing a with
  | nil =>
    simp [moment,signedEdge,Atlas.point,Atlas.dir,span,eisCross]
    ring
  | cons b t ih =>
    obtain ⟨⟨n,h⟩,hk⟩ := List.isChain_cons_cons.mp ht
    have e := (h.fan D walk).1
    rw [List.map_cons,List.sum_cons,ih b hk]
    conv_rhs => rw [List.map_cons,List.sum_cons,moment]
    rw [← e]
    change eisCross (D.point a) (D.tip a) + (moment _ + eisCross (D.tip a) _) =
      eisCross (D.tip a - D.point a) _ + moment _ + eisCross _ ((D.tip a - D.point a) + _)
    rw [add_comm (moment _),← add_assoc,sum_step]
    abel

#print axioms signed_walk

variable [Fintype T] [Fintype I] [Fintype W]

theorem Banks.identities (B : Banks C) (D : Atlas C u) (walk : BoundaryWalk L u)
    (linked : C.Linked L B.route) :
    (B.route.map D.dir).sum = 0 ∧
    moment (B.route.map D.dir) = M.exteriorArea u - Fintype.card T := by
  have h := B.closed D
  have e := B.area D
  rw [Banks.trace,List.map_map] at h e
  change (B.route.map D.dir).sum = 0 at h
  refine ⟨h,?_⟩
  cases eq : B.route with
  | nil => rw [eq] at e; exact e
  | cons a t =>
    rw [eq] at e h linked
    rw [signed_walk D walk a t linked,h] at e
    simpa [eisCross] using e

#print axioms Banks.identities

variable [Fintype V] [DecidableEq V]

def empty (M : Mesh V T I W) (v : V) : Cut M where
  edges := ∅
  root := v
  connected := by simp

theorem defect_exists (H : L.Tight) (cycle : ∀ i k, ∃ n : ℕ, (M.s^[n]) i = k)
    (v : V) (walk : BoundaryWalk L u) (area : M.exteriorArea u ≠ Fintype.card T) :
    ∃ x, L.defect x ≠ 0 := by
  by_contra! hf
  have hs : (empty M v).Spans L := fun x hx => (hx (hf x)).elim
  obtain ⟨D⟩ := (empty M v).develop H cycle hs walk
  let B : Banks (empty M v) := ⟨[],by simp,by simp [empty]⟩
  have h : (0 : ℤ) = M.exteriorArea u - Fintype.card T := B.area D
  exact area (sub_eq_zero.mp h.symm)

#print axioms defect_exists
end Cut
end
end ErdosOlerCore.Delaunay.Mesh
