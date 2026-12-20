import FlipDeficit

/-! Developed coordinates on the exchanged faces. The local data consist
of unit triangular charts, paired sides away from one seam, and prescribed
boundary edges. No area or excess estimate is assumed in these data. -/
namespace ErdosOlerCore.HighDefect.FlipDeficit
open Delaunay
noncomputable section

variable {V T I W : Type} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} {k : ℕ}

def segment {A : Type} (p : T × Fin 3 → A) (c : T × Fin 3) :=
  (p (c.1,c.2+1),p (c.1,c.2+2))

def det {A : Type} (r : A → Eis × Eis) (i : A) := eisCross (r i).1 (r i).2

/-- The explicit axial coordinates at each end of a reference edge. -/
def tri (s : ℕ) (w : Fin 3 × Fin s) : Eis × Eis :=
  let a : ℤ := w.2.val
  let b : ℤ := s
  if w.1 = 0 then ((a,0),(a+1,0))
  else if w.1 = 1 then ((b-a,a),(b-a-1,a+1))
  else ((0,b-a),(0,b-a-1))

def rho (s : ℕ) (w : Fin 4 × Fin s) : Eis × Eis :=
  let a : ℤ := w.2.val
  let b : ℤ := s
  if w.1 = 0 then ((a,0),(a+1,0))
  else if w.1 = 1 then ((b,a),(b,a+1))
  else if w.1 = 2 then ((b-a,b),(b-a-1,b))
  else ((0,b-a),(0,b-a-1))

theorem tri_det (s : ℕ) : det (tri s) = triangle s := by
  funext w
  rcases w with ⟨i,j⟩
  fin_cases i <;> norm_num [det,tri,triangle,eisCross]
  ring

#print axioms tri_det

theorem rho_det (s : ℕ) : det (rho s) = rhombus s := by
  funext w
  rcases w with ⟨i,j⟩
  fin_cases i <;> norm_num [det,rho,rhombus,eisCross] <;> ring

#print axioms rho_det

omit [Fintype T] in
theorem unit_flux (p : T × Fin 3 → Eis) (t : T)
    (unit : hexNorm (p (t,1) - p (t,0)) = 1)
    (turn : p (t,2) = p (t,0) + rot60 (p (t,1) - p (t,0))) :
    ∑ i, det (segment p) (t,i) = 1 := by
  rw [Fin.sum_univ_three]
  change eisCross (p (t,1)) (p (t,2)) + eisCross (p (t,2)) (p (t,0)) +
    eisCross (p (t,0)) (p (t,1)) = 1
  rw [turn,← unit]
  simp only [eisCross,rot60,hexNorm,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  ring

#print axioms unit_flux

omit [Fintype T] in
theorem reverse_flux (p : T × Fin 3 → Eis) {c d : T × Fin 3}
    (rev : segment p c = (segment p d).swap) :
    det (segment p) c + det (segment p) d = 0 := by
  unfold det
  rw [rev]
  simp only [eisCross,Prod.fst_swap,Prod.snd_swap]
  ring

#print axioms reverse_flux

/-- Placement of the original indexed boundary is unconstrained up to
a rigid translation of the reference polygon and reindexing its links. -/
structure Atlas (F : Fin k → Move L) (r : W → Eis × Eis) where
  m : ℕ
  n : ℕ
  sides : (T × Fin 3) ≃ ((Fin m × Bool) ⊕ W ⊕ (Fin n × Bool))
  paired : ∀ i, segment (exchanged F) (sides.symm (.inl (i,true))) =
    (segment (exchanged F) (sides.symm (.inl (i,false)))).swap
  links : ∀ i, segment (exchanged F) (sides.symm (.inr (.inl i))) = (M.w i,M.w (M.s i))
  seam : ∀ i, segment (exchanged F) (sides.symm (.inr (.inr (i,true)))) =
    (segment (exchanged F) (sides.symm (.inr (.inr (i,false))))).swap
  p : T × Fin 3 → Eis
  unit : ∀ t, hexNorm (p (t,1) - p (t,0)) = 1
  turn : ∀ t, p (t,2) = p (t,0) + rot60 (p (t,1) - p (t,0))
  joined : ∀ i, segment p (sides.symm (.inl (i,true))) =
    (segment p (sides.symm (.inl (i,false)))).swap
  z : Fin (n+1) → Eis
  zero : z 0 = 0
  outward : ∀ i : Fin n, segment p (sides.symm (.inr (.inr (i,false)))) =
    (z i.succ,z i.castSucc)
  inward : ∀ i : Fin n, segment p (sides.symm (.inr (.inr (i,true)))) =
    (CutDisk.turn (z (Fin.last n)) (z i.castSucc),CutDisk.turn (z (Fin.last n)) (z i.succ))
  origin : Eis
  order : Equiv.Perm W
  next : ∀ i, (r (order i)).2 = (r (order (M.s i))).1
  frame : ∀ i, segment p (sides.symm (.inr (.inl i))) =
    (origin + (r (order i)).1,origin + (r (order i)).2)

namespace Atlas
variable {F : Fin k → Move L} {r : W → Eis × Eis} (A : Atlas F r)

def disk : CutDisk T W A.n where
  m := A.m
  e := A.sides
  g := det (segment A.p)
  unit := fun t => unit_flux _ _ (A.unit t) (A.turn t)
  paired := fun i => reverse_flux _ (A.joined i)

omit [Fintype V] [Fintype W] [Fintype I] in
theorem leg : A.disk.Leg := by
  refine ⟨A.z,A.zero,?_⟩
  intro i
  change det (segment A.p) (A.sides.symm (.inr (.inr (i,true)))) = _ ∧
    det (segment A.p) (A.sides.symm (.inr (.inr (i,false)))) = _
  rw [det,det,A.inward,A.outward]
  exact ⟨rfl,rfl⟩

#print axioms leg

omit [Fintype V] [Fintype W] [Fintype I] in
theorem shift (i : W) :
    A.disk.g (A.disk.e.symm (.inr (.inl i))) = det r (A.order i) +
      (eisCross A.origin (r (A.order (M.s i))).1 - eisCross A.origin (r (A.order i)).1) := by
  change det (segment A.p) (A.sides.symm (.inr (.inl i))) = _
  unfold det
  rw [A.frame,← A.next]
  simp only [eisCross,Prod.fst_add,Prod.snd_add]
  ring

#print axioms shift
end Atlas

/-- The reference polygon has a fixed order, independent of the selected
flips. This asks for charts only for a flat mesh or one opposite pair. -/
def Charts (L : Walls M) (r : W → Eis × Eis) : Prop :=
  ∃ order : Equiv.Perm W, ∀ k : ℕ, 2 ≤ k → k ≤ 3 → ∀ F : Fin k → Move L, Distinct F →
    Small (fun v => ((Finset.univ.filter (fun c => exchanged F c = v)).card : ℤ) - L.t v) →
    ∃ A : Atlas F r, A.order = order

theorem bounds (H : L.Tight) {r : W → Eis × Eis} (hc : Charts L r)
    (area : ∑ i, det r i = 2 * (Fintype.card V : ℤ) - Fintype.card W) :
    PairLower L ∧ TripleLower L := by
  obtain ⟨order,h⟩ := hc
  have dev : Develop L (fun i => det r (order i)) := by
    intro k h2 h3 F hd sm
    obtain ⟨A,e⟩ := h k h2 h3 F hd sm
    refine ⟨A.n,A.disk,A.leg,fun i => eisCross A.origin (r (A.order i)).1,fun i => ?_⟩
    rw [← e]
    exact A.shift i
  have a := (Equiv.sum_comp order (det r)).trans area
  exact ⟨pair H dev a,triple H dev a⟩

#print axioms bounds

theorem triangle_bounds {s : ℕ} {M : Mesh V T I (Fin 3 × Fin (s-1))} {L : Walls M}
    (H : L.Tight) (hs : 4 ≤ s) (hm : Fintype.card V = s*(s+1)/2-1)
    (hc : Charts L (tri (s-1))) : PairLower L ∧ TripleLower L := by
  apply bounds H hc
  rw [tri_det]
  simpa only [Fintype.card_fin] using triangle_area s _ hs hm

#print axioms triangle_bounds

theorem rhombus_bounds {s : ℕ} {M : Mesh V T I (Fin 4 × Fin (s-1))} {L : Walls M}
    (H : L.Tight) (hs : 4 ≤ s) (hm : Fintype.card V + 1 = s^2)
    (hc : Charts L (rho (s-1))) : PairLower L ∧ TripleLower L := by
  apply bounds H hc
  rw [rho_det]
  exact rhombus_area s hs hm

#print axioms rhombus_bounds

end
end ErdosOlerCore.HighDefect.FlipDeficit

namespace ErdosOlerCore.Delaunay
open HighDefect HighDefect.FlipDeficit
variable {V T I W : Type} [Fintype V] [DecidableEq V]
  [Fintype T] [Fintype I]
  {z : V → Point} {K : Set Point} {listed : Face → Prop} {A B : ℝ}

theorem Realized.triangle_three {s : ℕ} {M : Mesh V T I (Fin 3 × Fin (s-1))} {L : Walls M}
    (R : Realized z K listed A B M L) (hs : 4 ≤ s) (hm : Fintype.card V = s*(s+1)/2-1)
    (hc : Charts L (tri (s-1)))
    (model : posExcess L.defect = 4 → StripModel L)
    (geo : posExcess L.defect = 4 → LocalPlacements L) : posExcess L.defect ≤ 3 := by
  obtain ⟨p,t⟩ := triangle_bounds R.tight hs hm hc
  exact R.three_local p t model geo

#print axioms Realized.triangle_three

theorem Realized.rhombus_three {s : ℕ} {M : Mesh V T I (Fin 4 × Fin (s-1))} {L : Walls M}
    (R : Realized z K listed A B M L) (hs : 4 ≤ s) (hm : Fintype.card V + 1 = s^2)
    (hc : Charts L (rho (s-1)))
    (model : posExcess L.defect = 4 → StripModel L)
    (geo : posExcess L.defect = 4 → LocalPlacements L) : posExcess L.defect ≤ 3 := by
  obtain ⟨p,t⟩ := rhombus_bounds R.tight hs hm hc
  exact R.three_local p t model geo

#print axioms Realized.rhombus_three
end ErdosOlerCore.Delaunay
