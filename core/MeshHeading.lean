import MeshTransport

/-!
# Six-direction development with prescribed cut rotations

The jumps of the oriented sides are a flow with divergence minus the
defect at every vertex. Conversely this local equation suffices to
orient every triangle, including when a cut traverses a wall edge.
-/

namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}

abbrev Sixth := ZMod 6

def offset (c : T × Fin 3) : Sixth := 2 * (c.2.val : Sixth)

def heading (b : T → Sixth) (c : T × Fin 3) := b c.1 + offset c

def startHeading (c : T × Fin 3) := offset c - 3

def external (d : W → Sixth) (e : Edge I W) : Sixth :=
  match e with
  | .inl _ => 0
  | .inr i => d i

theorem heading_match (M : Mesh V T I W) (d : W → Sixth) (j : Edge I W → Sixth) :
    M.Matches startHeading offset (j + external (fun i => d i - 3)) (j + external d) := by
  have three : (3 : Sixth) = -3 := by decide
  constructor
  · intro i
    simp only [jumpValue,Pi.add_apply,external,startHeading,add_zero]
    conv_lhs => rw [three]
    abel
  · intro i
    simp only [jumpValue,Pi.add_apply,external,startHeading]
    abel

#print axioms heading_match

variable [DecidableEq V]

theorem offset_face (M : Mesh V T I W) (t : T) :
    (∑ i, M.source startHeading offset (t,i)) =
      ∑ i, Pi.single (M.p (t,i)) (1 : Sixth) := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  let u := M.p (t,0)
  let v := M.p (t,1)
  let w := M.p (t,2)
  change -flux v w (0-3 : Sixth) 0 + -flux w u (2-3 : Sixth) 2 + -flux u v (4-3 : Sixth) 4 =
    Pi.single u 1 + Pi.single v 1 + Pi.single w 1
  have k : (4 : Sixth) = 3 + 1 := by decide
  unfold flux
  rw [show (0-3 : Sixth) = 3 by decide, show (2-3 : Sixth) = -1 by decide,
    show (4-3 : Sixth) = 1 by decide, k]
  simp only [Pi.single_add,Pi.single_zero,Pi.single_neg]
  have hu : Pi.single (M := fun _ => Sixth) u 2 = Pi.single u 1 + Pi.single u 1 := by
    rw [← Pi.single_add]; congr 1
  rw [hu]
  abel

#print axioms offset_face

variable [Fintype I] [Fintype W]

theorem heading_loads (d : W → Sixth) (j : Edge I W → Sixth)
    (hd : ∀ i, d i - d (M.s.symm i) = 3 - (L.t (M.w i) : Sixth)) :
    M.loads (j + external (fun i => d i - 3)) (j + external d) =
      M.divMap j - fun v => (L.t v : Sixth) := by
  have hb : (∑ i : W, flux (M.src (M.link i)) (M.dst (M.link i)) (d i - 3) (d i)) =
      -(fun v => (L.t v : Sixth)) := by
    rw [M.cyclic_load (fun i => d i - 3) d]
    have eq (i : W) : d i - 3 - d (M.s.symm i) = -(L.t (M.w i) : Sixth) := by
      rw [sub_right_comm,hd]
      abel
    simp_rw [eq]
    funext v
    rw [Finset.sum_apply]
    by_cases hv : v ∈ Set.range M.w
    · obtain ⟨i,rfl⟩ := hv
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp
      · intro k _ ne
        exact Pi.single_eq_of_ne (fun e => ne (M.distinct e).symm) _
    · have ne (i : W) : v ≠ M.w i := fun e => hv ⟨i,e.symm⟩
      simp [ne,L.inner v hv,show (6 : Sixth) = 0 by decide]
  rw [sub_eq_add_neg,← hb]
  change (∑ i, flux (M.ends i).1 (M.ends i).2 _ _) =
    (∑ i, flow (M.ends i).1 (M.ends i).2 (j i)) + _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Pi.add_apply,external,add_zero,ends,flow,flux,Pi.single_add]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

#print axioms heading_loads

variable [Fintype T]

theorem heading_div (d : W → Sixth) (j : Edge I W → Sixth)
    (hd : ∀ i, d i - d (M.s.symm i) = 3 - (L.t (M.w i) : Sixth)) :
    M.divMap (M.jumpValue startHeading offset (j + external (fun i => d i - 3))) =
      M.divMap j + fun v => (L.defect v : Sixth) := by
  rw [div_jump (heading_match M d j),heading_loads d j hd]
  simp_rw [M.offset_face]
  funext v
  rw [← Fintype.sum_prod_type (fun c : T × Fin 3 => Pi.single (M := fun _ => Sixth) (M.p c) (1 : Sixth))]
  simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_apply,Pi.single_apply,Walls.defect,
    Int.cast_sub,Int.cast_natCast]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [eq_comm (a := v)]
  abel

#print axioms heading_div

def Oriented (M : Mesh V T I W) (d : W → Sixth) (j : Edge I W → Sixth)
    (b : T → Sixth) : Prop :=
  (∀ i, heading b (M.left i) - heading b (M.right i) = j (.inl i) + 3) ∧
  (∀ i, heading b (M.link i) = j (.inr i) + d i)


variable [Fintype V]

theorem orient (H : L.Tight) (cycle : ∀ i k, ∃ n : ℕ, (M.s^[n]) i = k)
    (base : V) (d : W → Sixth) (j : Edge I W → Sixth)
    (hd : ∀ i, d i - d (M.s.symm i) = 3 - (L.t (M.w i) : Sixth))
    (hj : ∀ v, M.divMap j v = -(L.defect v : Sixth)) :
    ∃ b, M.Oriented d j b := by
  have hz : M.divMap (M.jumpValue startHeading offset (j + external (fun i => d i - 3))) = 0 := by
    rw [heading_div d j hd]
    funext v
    simp [hj]
  obtain ⟨b,hb⟩ := fill_finite H cycle base _ hz
  have h := frames (heading_match M d j) hb
  refine ⟨b,fun i => ?_,fun i => (h.2 i).2⟩
  have he := (h.1 i).1
  simp only [startHeading,Pi.add_apply,external,add_zero] at he
  rw [← he]
  unfold heading
  abel

#print axioms orient

end
end ErdosOlerCore.Delaunay.Mesh
