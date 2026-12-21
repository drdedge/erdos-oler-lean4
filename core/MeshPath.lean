import MeshConnected

/-! A boundary cycle connects the mesh. Lift a simple graph path to actual
mesh edges, retaining the sign of every traversal relative to its stored ends. -/
namespace ErdosOlerCore.Delaunay.Mesh
variable {V T I W : Type*} (M : Mesh V T I W)

/-- A path with distinct vertices and distinct oriented edge occurrences.
A true flip means that the stored second endpoint comes first. -/
structure SimplePath (x y : V) where
  n : ℕ
  p : Fin (n+1) → V
  e : Fin n → Edge I W
  flip : Fin n → Bool
  start : p 0 = x
  finish : p (Fin.last n) = y
  inj : Function.Injective p
  unique : Function.Injective e
  entry : ∀ i, p i.castSucc = if flip i then (M.ends (e i)).2 else (M.ends (e i)).1
  exit : ∀ i, p i.succ = if flip i then (M.ends (e i)).1 else (M.ends (e i)).2

theorem adjacent_oriented {x y : V} (h : M.Adj x y) :
    ∃ e : Edge I W, ∃ b : Bool,
      (x = if b then (M.ends e).2 else (M.ends e).1) ∧
      (y = if b then (M.ends e).1 else (M.ends e).2) := by
  obtain ⟨c,hc⟩ := h
  have he : ∃ e, M.ends e = (M.src c,M.dst c) ∨ M.ends e = (M.dst c,M.src c) := by
    obtain ⟨⟨i,b⟩|i,rfl⟩ := M.e.symm.surjective c
    · refine ⟨.inl i,?_⟩
      cases b
      · right
        change _ = (M.dst (M.right i),M.src (M.right i))
        rw [M.dst_right,M.src_right]
        rfl
      · exact Or.inl rfl
    · exact ⟨.inr i,Or.inl rfl⟩
  obtain ⟨e,he⟩ := he
  refine ⟨e,?_⟩
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he with he|he
  · exact ⟨false,by simp [he]⟩
  · exact ⟨true,by simp [he]⟩
  · exact ⟨true,by simp [he]⟩
  · exact ⟨false,by simp [he]⟩

#print axioms adjacent_oriented

theorem path_edges_unique {n : ℕ} {p : Fin (n+1) → V} {e : Fin n → Edge I W}
    (flip : Fin n → Bool) (inj : Function.Injective p)
    (entry : ∀ i, p i.castSucc = if flip i then (M.ends (e i)).2 else (M.ends (e i)).1)
    (exit : ∀ i, p i.succ = if flip i then (M.ends (e i)).1 else (M.ends (e i)).2) :
    Function.Injective e := by
  intro i j he
  have h : p i.castSucc = p j.castSucc ∨
      (p i.castSucc = p j.succ ∧ p i.succ = p j.castSucc) := by
    rw [entry i,entry j,exit i,exit j,he]
    cases flip i <;> cases flip j <;> simp
  rcases h with hs|⟨hs,ht⟩
  · exact Fin.ext (congrArg (@Fin.val (n+1)) (inj hs))
  · have h1 := congrArg Fin.val (inj hs)
    have h2 := congrArg Fin.val (inj ht)
    simp only [Fin.val_castSucc,Fin.val_succ] at h1 h2
    omega

#print axioms path_edges_unique

variable [Fintype T] [Fintype I] [Fintype W]

theorem simple_path (cycle : ∀ i k, ∃ n : ℕ, (M.s^[n]) i = k) (x y : V) :
    Nonempty (SimplePath M x y) := by
  classical
  let G : SimpleGraph V :=
    { Adj := M.Adj
      symm := ⟨fun _ _ h => M.adj_symm h⟩
      loopless := ⟨M.adj_irrefl⟩ }
  have hwalk : Nonempty (G.Walk x y) := by
    apply M.connected cycle (fun a => Nonempty (G.Walk a y)) _ y x ⟨.nil⟩
    rintro a b h ⟨w⟩
    exact ⟨.cons (M.adj_symm h) w⟩
  obtain ⟨w,hw⟩ := hwalk.some.toPath
  let p : Fin (w.length+1) → V := fun i => w.getVert i
  have hinj : Function.Injective p := by
    intro i j h
    exact Fin.ext (hw.getVert_injOn (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt) h)
  have hstep (i : Fin w.length) : M.Adj (p i.castSucc) (p i.succ) :=
    w.adj_getVert_succ i.isLt
  choose e b entry exit using fun i => M.adjacent_oriented (hstep i)
  exact ⟨⟨w.length,p,e,b,by simp [p],by simp [p],hinj,
    M.path_edges_unique b hinj entry exit,entry,exit⟩⟩

#print axioms simple_path
end ErdosOlerCore.Delaunay.Mesh
