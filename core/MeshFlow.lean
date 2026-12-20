import MeshConnected

/-! Integer and modular chains on the indexed disk, including absolute
boundary edges. The cycle filling argument uses counting, so the
coefficients need not form a field. -/
namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section
variable {V T I W : Type*} (M : Mesh V T I W)
variable {A : Type*} [AddCommGroup A] [DecidableEq V] [Fintype I] [Fintype W]

def flow (x y : V) (a : A) : V → A := Pi.single x a - Pi.single y a

def divMap : (Edge I W → A) →+ (V → A) where
  toFun f := ∑ i, flow (M.ends i).1 (M.ends i).2 (f i)
  map_zero' := by simp [flow]
  map_add' := by
    intro f g
    simp only [Pi.add_apply, flow, Pi.single_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel

def faceMap (b : T → A) : Edge I W → A
  | .inl i => b (M.left i).1 - b (M.right i).1
  | .inr i => b (M.link i).1

theorem flow_reverse (x y : V) (u : A) : flow y x u = -flow x y u := by
  simp [flow]

theorem one_edge [DecidableEq I] [DecidableEq W] (i : Edge I W) (u : A) :
    M.divMap (Pi.single i u) = flow (M.ends i).1 (M.ends i).2 u := by
  change (∑ j, flow (M.ends j).1 (M.ends j).2 (Pi.single i u j)) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Pi.single_eq_same]
  · intro j _ h
    simp [flow,h]

theorem path_flow (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    [Fintype T] (a b : V) (u : A) : ∃ f, M.divMap f = flow a b u := by
  classical
  let R := fun v => ∃ f, M.divMap f = flow a v u
  have ha : R a := ⟨0, by simp [flow]⟩
  refine M.connected cycle R ?_ a b ha
  rintro x y ⟨c,h⟩ ⟨f,hf⟩
  have step (i : Edge I W) (he : (M.ends i).1 = x ∧ (M.ends i).2 = y ∨
      (M.ends i).1 = y ∧ (M.ends i).2 = x) : R y := by
    rcases he with h|h
    · refine ⟨f + Pi.single i u,?_⟩
      rw [map_add,hf,one_edge,h.1,h.2]
      unfold flow
      abel
    · refine ⟨f - Pi.single i u,?_⟩
      rw [map_sub,hf,one_edge,h.1,h.2]
      unfold flow
      abel
  rcases M.side_cases c with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · exact step (.inl i) h
  · rw [M.src_right,M.dst_right] at h
    exact step (.inl i) (h.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm))
  · exact step (.inr i) h

#print axioms path_flow

variable [Fintype T]

omit [DecidableEq V] in
theorem faceMap_inj : Function.Injective (M.faceMap (A := A)) := by
  intro a b h
  have hh := M.no_closed (fun i => a i ≠ b i)
    (fun i => by
      have e : a (M.left i).1 - a (M.right i).1 =
          b (M.left i).1 - b (M.right i).1 := congrFun h (.inl i)
      exact not_congr ⟨fun he => by rw [he] at e; exact sub_right_inj.mp e,
        fun he => by rw [he] at e; exact sub_left_inj.mp e⟩)
    (fun i => not_not.mpr (congrFun h (.inr i)))
  exact funext fun i => not_not.mp (hh i)

omit [DecidableEq V] in
theorem regroup (g : T × Fin 3 → A) :
    (∑ i, (g (M.left i) + g (M.right i))) + (∑ i, g (M.link i)) =
      ∑ t, ∑ j, g (t,j) := by
  have e := Equiv.sum_comp M.e.symm g
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simp only [Fintype.sum_bool] at e
  exact e

theorem boundary_zero (b : T → A) : M.divMap (M.faceMap b) = 0 := by
  let g := fun c : T × Fin 3 => flow (M.src c) (M.dst c) (b c.1)
  have hh (t) : ∑ j, g (t,j) = 0 := by
    rw [Fin.sum_univ_three]
    change (Pi.single (M := fun _ => A) (M.p (t,1)) (b t) - Pi.single (M := fun _ => A) (M.p (t,2)) (b t)) +
      (Pi.single (M := fun _ => A) (M.p (t,2)) (b t) - Pi.single (M := fun _ => A) (M.p (t,0)) (b t)) +
      (Pi.single (M := fun _ => A) (M.p (t,0)) (b t) - Pi.single (M := fun _ => A) (M.p (t,1)) (b t)) = 0
    abel
  change (∑ i, flow (M.ends i).1 (M.ends i).2 (M.faceMap b i)) = _
  rw [Fintype.sum_sum_type]
  refine Eq.trans ?_ ((M.regroup g).trans (by simp [hh]))
  apply congrArg (· + ∑ i, g (M.link i))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [g,flow,ends,faceMap,M.src_right,M.dst_right,Pi.single_sub]
  abel

#print axioms boundary_zero
end
end ErdosOlerCore.Delaunay.Mesh
