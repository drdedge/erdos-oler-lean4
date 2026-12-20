import BankRotation
import LongChart

/-! Orient and place the long-diagonal charts using the corrected
divergence on the original mesh. -/
namespace ErdosOlerCore.Delaunay.Mesh.Seam
noncomputable section

variable {V T I W N : Type*} {M : Mesh V T I W} {L : Walls M}
  {C : Cut M} {u : W → Eis}

def changeDir (s : T → Shape) (c : T × Fin 3) := extra (s c.1) c.2

def correction (M : Mesh V T I W) (s : T → Shape) :=
  M.jumpValue (changeDir s) (changeDir s) 0

def Matched (M : Mesh V T I W) (s : T → Shape) : Prop :=
  (∀ i, long s (M.left i) = long s (M.right i)) ∧
  (∀ i, long s (M.link i) = false)

def SetUp (M : Mesh V T I W) (s : T → Shape) (b : T → Sixth) (d : W → Sixth)
    (j : Edge I W → Sixth) : Prop :=
  (∀ i, code s b (M.left i) = j (.inl i) + 3 + code s b (M.right i)) ∧
  (∀ i, code s b (M.link i) = j (.inr i) + d i)

theorem setup {s : T → Shape} {d : W → Sixth} {j : Edge I W → Sixth} {b : T → Sixth}
    (h : M.Oriented d (j + correction M s) b) : SetUp M s b d j := by
  constructor
  · intro i
    have e := sub_eq_iff_eq_add.mp (h.1 i)
    simp only [Pi.add_apply,correction,jumpValue,Pi.zero_apply,changeDir] at e
    rw [code,code,e]
    abel
  · intro i
    have e := h.2 i
    simp only [Pi.add_apply,correction,jumpValue,Pi.zero_apply,changeDir] at e
    rw [code,e]
    abel

#print axioms setup

variable [Fintype N] (S : Chain C N)

theorem follows {s : T → Shape} {b : T → Sixth} {d : W → Sixth}
    (mat : Matched M s) (h : SetUp M s b d S.jump)
    (step : ∀ i, u (M.s i) - u i = axial (d i)) :
    C.Parallel (liftFace s b) u := by
  constructor
  · intro i hi
    rw [edge,← neg_sub (finish _ (M.right i)),edge,h.1,S.jump_off _ hi,zero_add,
      mat.1,vector_flip]
  · intro i hi
    rw [edge,step,h.2,S.jump_off _ hi,zero_add,mat.2]
    rfl

#print axioms follows

theorem rotation {s : T → Shape} {b : T → Sixth} {d : W → Sixth}
    (mat : Matched M s) (h : SetUp M s b d S.jump) (D : Drawing C u)
    (step : ∀ i, u (M.s i) - u i = axial (d i))
    (hz : ∀ c, finish D.z c - start D.z c = vector (long s c) (code s b c))
    (a : Bank I W) (ha : S.jump a.1 = Chain.sign a.2) :
    D.point (mate a) - D.tip (mate a) = rot60 (D.tip a - D.point a) := by
  rcases a with ⟨i|i,k⟩
  · cases k
    · change S.jump (.inl i) = 1 at ha
      change finish D.z (M.left i) - start D.z (M.left i) =
        rot60 (start D.z (M.right i) - finish D.z (M.right i))
      rw [hz,← neg_sub (finish _ (M.right i)),hz,h.1,ha,mat.1,vector_forward]
    · change S.jump (.inl i) = -1 at ha
      change finish D.z (M.right i) - start D.z (M.right i) =
        rot60 (start D.z (M.left i) - finish D.z (M.left i))
      rw [hz,← neg_sub (finish _ (M.left i)),hz,h.1,ha,mat.1,← vector_backward]
  · cases k
    · change S.jump (.inr i) = 1 at ha
      change finish D.z (M.link i) - start D.z (M.link i) = rot60 (u (M.s i) - u i)
      rw [hz,h.2,ha,step,mat.2,← wall_forward]
      rfl
    · change S.jump (.inr i) = -1 at ha
      change u i - u (M.s i) = rot60 (start D.z (M.link i) - finish D.z (M.link i))
      rw [← neg_sub (u (M.s i)),← neg_sub (finish _ (M.link i)),hz,h.2,ha,step,mat.2,wall_backward]
      rfl

#print axioms rotation

variable [DecidableEq V] [Fintype V] [Fintype I] [Fintype W] [Fintype T]

theorem impossible (H : L.Tight) (cycle : ∀ i k, ∃ n : ℕ, (M.s^[n]) i = k)
    (walk : VacancyWalk L u) {s : T → Shape} (mat : Matched M s)
    (src : ∀ v, M.divMap (S.jump + correction M s) v = -(L.defect v : Sixth)) : False := by
  obtain ⟨⟨d,hd,step⟩,ar⟩ := walk
  obtain ⟨b,ori⟩ := orient H cycle C.root d _ hd src
  have h := setup ori
  obtain ⟨a,ha⟩ := C.translate H cycle (follows S mat h step)
  let D : Drawing C u := ⟨_,ha,area s b a⟩
  have hz (c : T × Fin 3) : finish D.z c - start D.z c = vector (long s c) (code s b c) := by
    change a c.1 + finish (liftFace s b) c - (a c.1 + start (liftFace s b) c) = _
    rw [add_sub_add_left_eq_sub,edge]
  have eq := S.zero D (fun i => rotation S mat h D step hz _ (S.jump_on i))
  omega

#print axioms impossible

omit [Fintype V] in
theorem correction_div (M : Mesh V T I W) (s : T → Shape) :
    M.divMap (correction M s) =
    ∑ c, flow (M.dst c) (M.src c) (changeDir s c) := by
  have hm : M.Matches (changeDir s) (changeDir s) 0 0 := ⟨fun _ => rfl,fun _ => rfl⟩
  rw [correction,div_jump hm,Fintype.sum_prod_type]
  simp [loads,source,flux,flow]

#print axioms correction_div
end
end ErdosOlerCore.Delaunay.Mesh.Seam
