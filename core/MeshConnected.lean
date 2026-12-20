import ChainCount

/-! A component of the vertex graph contains a boundary vertex.
The single cycle of boundary links therefore forces connectivity. -/
namespace ErdosOlerCore.Delaunay.Mesh
variable {V T I W : Type*} (M : Mesh V T I W) [Fintype T] [Fintype I] [Fintype W]

theorem reaches_boundary (R : V → Prop)
    (step : ∀ a b, M.Adj a b → R a → R b) (a : V) (ha : R a) :
    ∃ i, R (M.w i) := by
  let C := fun t => R (M.p (t,0))
  have eq {u v} (h : M.Adj u v) : R u ↔ R v :=
    ⟨step u v h, step v u (M.adj_symm h)⟩
  have all (c : T × Fin 3) : C c.1 ↔ R (M.p c) := by
    obtain ⟨i,j⟩ := c
    fin_cases j
    · exact Iff.rfl
    · exact eq (M.adj_src (i,0))
    · exact eq (M.adj_dst (i,0))
  have side (c) : C c.1 ↔ R (M.src c) := (all c).trans (eq (M.adj_src c))
  have agree (i) : C (M.left i).1 ↔ C (M.right i).1 := by
    rw [side,side,M.src_right]
    exact eq (M.adj_side _)
  by_contra! h
  have hw (i) : ¬ C (M.link i).1 := by rw [side,M.src_link]; exact h i
  obtain ⟨c,rfl⟩ := M.covered a
  exact M.no_closed C agree hw c.1 ((all c).mpr ha)

#print axioms reaches_boundary

theorem connected (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j) :
    ∀ R : V → Prop, (∀ a b : V, M.Adj a b → R a → R b) → ∀ a b, R a → R b := by
  intro R step a b ha
  obtain ⟨i,hi⟩ := M.reaches_boundary R step a ha
  by_contra hb
  obtain ⟨j,hj⟩ := M.reaches_boundary (fun v => ¬ R v)
    (fun u v h hu hv => hu (step _ _ (M.adj_symm h) hv)) b hb
  apply hj
  obtain ⟨n,rfl⟩ := cycle i j
  clear hj
  induction n with
  | zero => exact hi
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step _ _ (M.adj_wall _) ih

#print axioms connected
end ErdosOlerCore.Delaunay.Mesh
