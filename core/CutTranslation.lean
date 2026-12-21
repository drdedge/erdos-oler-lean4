import CutFlow

/-!
# Translation of the oriented faces into a single lattice

After choosing a heading per triangle we know the edge vectors agree
on uncut edges. The following transport argument gives matching vertex
coordinates there. On the outer wall it gives the prescribed lattice
coordinates, up to the edges cut along the wall.
-/

namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}

def start (z : T × Fin 3 → Eis) (c : T × Fin 3) := z (c.1,c.2+1)
def finish (z : T × Fin 3 → Eis) (c : T × Fin 3) := z (c.1,c.2+2)

def basePoint (u : W → Eis) (e : Edge I W) : Eis :=
  match e with
  | .inl _ => 0
  | .inr i => u i

def endpoint (M : Mesh V T I W) (z : T × Fin 3 → Eis) (u : W → Eis) :
    Edge I W → Eis
  | .inl i => M.jumpValue (start z) (finish z) (basePoint u) (.inl i) +
      finish z (M.left i) - start z (M.right i)
  | .inr i => M.jumpValue (start z) (finish z) (basePoint u) (.inr i) +
      finish z (M.link i)

theorem position_match (M : Mesh V T I W) (z : T × Fin 3 → Eis) (u : W → Eis) :
    M.Matches (start z) (finish z) (basePoint u) (M.endpoint z u) := by
  constructor <;> intro i <;> simp only [endpoint] <;> abel

#print axioms position_match

namespace Cut
variable (C : Cut M)

def Parallel (C : Cut M) (z : T × Fin 3 → Eis) (u : W → Eis) : Prop :=
  (∀ i, Sum.inl i ∉ C.edges →
    finish z (M.left i) - start z (M.left i) =
    start z (M.right i) - finish z (M.right i)) ∧
  (∀ i, Sum.inr i ∉ C.edges →
    finish z (M.link i) - start z (M.link i) = u (M.s i) - u i)

def Glued (C : Cut M) (z : T × Fin 3 → Eis) (u : W → Eis) : Prop :=
  (∀ i, Sum.inl i ∉ C.edges →
    start z (M.left i) = finish z (M.right i) ∧
    finish z (M.left i) = start z (M.right i)) ∧
  (∀ i, Sum.inr i ∉ C.edges →
    start z (M.link i) = u i ∧ finish z (M.link i) = u (M.s i))

theorem endpoint_off {z : T × Fin 3 → Eis} {u : W → Eis} (h : C.Parallel z u)
    (e : Edge I W) (he : e ∉ C.edges) : M.endpoint z u e = basePoint (u ∘ M.s) e := by
  cases e with
  | inl i =>
    have hh := h.1 i he
    simp only [endpoint,jumpValue,basePoint]
    rw [show start z (M.right i) = finish z (M.left i) - start z (M.left i) +
      finish z (M.right i) by rw [hh,sub_add_cancel]]
    abel
  | inr i =>
    have hh := h.2 i he
    simp only [endpoint,jumpValue,basePoint,Function.comp_apply]
    rw [show u (M.s i) = finish z (M.link i) - start z (M.link i) + u i
      by rw [hh,sub_add_cancel]]
    abel

#print axioms endpoint_off

variable [DecidableEq V]

theorem source_zero (M : Mesh V T I W) (z : T × Fin 3 → Eis) (t : T) :
    ∑ i, M.source (start z) (finish z) (t,i) = 0 := by
  let f (i : Fin 3) := Pi.single (M := fun _ => Eis) (M.p (t,i)) (z (t,i))
  rw [Fin.sum_univ_three]
  change -(f 1 - f 2) + -(f 2 - f 0) + -(f 0 - f 1) = 0
  abel

#print axioms source_zero

variable [Fintype I] [Fintype W]

theorem exterior_zero (M : Mesh V T I W) (u : W → Eis) :
    M.loads (basePoint u) (basePoint (u ∘ M.s)) = 0 := by
  rw [loads,Fintype.sum_sum_type]
  have h := M.cyclic_load u (u ∘ M.s)
  simp only [ends,basePoint]
  rw [h]
  simp [flux]

#print axioms exterior_zero

variable [Fintype T]

theorem div_off {z : T × Fin 3 → Eis} {u : W → Eis} (h : C.Parallel z u)
    (v : V) (hv : M.divMap (M.jumpValue (start z) (finish z) (basePoint u)) v ≠ 0) :
    C.Covers v := by
  by_contra hn
  apply hv
  rw [div_jump (M.position_match z u)]
  simp_rw [source_zero,Finset.sum_const_zero,add_zero]
  change _ = (0 : V → Eis) v
  rw [← exterior_zero M u,loads,loads,Finset.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ C.edges
  · have ne : v ≠ (M.ends e).2 := by rintro rfl; exact hn (C.last he)
    simp [flux,ne]
  · rw [C.endpoint_off h e he]

#print axioms div_off

variable [Fintype V]

theorem translate (H : L.Tight) (cycle : ∀ i k, ∃ n : ℕ, (M.s^[n]) i = k)
    {z : T × Fin 3 → Eis} {u : W → Eis} (h : C.Parallel z u) :
    ∃ a : T → Eis, C.Glued (fun c => a c.1 + z c) u := by
  obtain ⟨a,ha⟩ := C.extend_eis H cycle _ (C.div_off h)
  refine ⟨a,fun i hi => ?_,fun i hi => ?_⟩
  · have e := ha (.inl i) hi
    simp only [faceMap,jumpValue,basePoint,zero_sub] at e
    have k := h.1 i hi
    change a _ + start z _ = a _ + finish z _ ∧ a _ + finish z _ = a _ + start z _
    constructor
    · rw [← sub_eq_zero,add_sub_add_comm,e]
      abel
    · rw [← sub_eq_zero,add_sub_add_comm,e]
      rw [show finish z (M.left i) = start z (M.right i) - finish z (M.right i) +
        start z (M.left i) by rw [← k,sub_add_cancel]]
      abel
  · have e := ha (.inr i) hi
    simp only [faceMap,jumpValue,basePoint] at e
    have k := h.2 i hi
    change a _ + start z _ = _ ∧ a _ + finish z _ = _
    rw [e,sub_add_cancel,show finish z (M.link i) = u (M.s i) - u i + start z (M.link i)
      by rw [← k,sub_add_cancel]]
    exact ⟨rfl,by abel⟩

#print axioms translate

end Cut
end
end ErdosOlerCore.Delaunay.Mesh
