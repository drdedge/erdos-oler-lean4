import CutArea

/-!
# Counting sectors between exposed banks

A face contributes one sector, and the exterior at a boundary site
contributes the complementary number of sectors. Concatenation is
allowed across uncut edges only. These combinatorial data determine
both incidence and the direction of the next bank in the development.
-/

namespace ErdosOlerCore.Delaunay.Mesh
noncomputable section
open DefectClassification
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}

def mate (b : Bank I W) : Bank I W := (b.1,!b.2)
def flag (M : Mesh V T I W) (c : T × Fin 3) : Bank I W :=
  match M.e c with
  | .inl (i,b) => (.inl i,b)
  | .inr i => (.inr i,true)

theorem flag_bank (M : Mesh V T I W) (z : T × Fin 3 → Eis) (u : W → Eis)
    (c : T × Fin 3) : M.bank z u (M.flag c) = reverseSide z c := by
  obtain ⟨⟨i,b⟩|i,rfl⟩ := M.e.symm.surjective c
  · cases b <;> simp only [flag,Equiv.apply_symm_apply] <;> rfl
  · simp only [flag,Equiv.apply_symm_apply]
    rfl

#print axioms flag_bank

namespace Cut

inductive Angle (C : Cut M) (L : Walls M) : Bank I W → Bank I W → ℕ → Prop
  | face (c : T × Fin 3) : Angle C L (M.flag c) (M.flag (c.1,c.2+2)) 1
  | outer (i : W) : Angle C L (.inr i,false) (.inr (M.s i),false) (6-L.t (M.w (M.s i)))
  | chain {a b c : Bank I W} {m n : ℕ} (h : b.1 ∉ C.edges) :
      Angle C L a b m → Angle C L (mate b) c n → Angle C L a c (m+n)

variable {C : Cut M} {u : W → Eis}

namespace Atlas

variable (D : Atlas C u)

def point (b : Bank I W) := (M.bank D.z u b).1
def tip (b : Bank I W) := (M.bank D.z u b).2
def dir (b : Bank I W) := span (M.bank D.z u b)

theorem uncut {b : Bank I W} (hb : b.1 ∉ C.edges) :
    D.tip (mate b) = D.point b ∧ D.dir (mate b) = -D.dir b := by
  obtain ⟨e,k⟩ := b
  have h := D.off (i := e) hb
  cases k <;> simp [point,tip,dir,mate,h,span]

#print axioms uncut

theorem flags (c : T × Fin 3) : D.dir (M.flag c) = -axial (heading D.b c) := by
  rw [dir,flag_bank,← D.step]
  exact (neg_sub _ _).symm

#print axioms flags

theorem unit_dir (walk : BoundaryWalk L u) (b : Bank I W) :
    ∃ i : Fin 6, D.dir b = eisDir i := by
  obtain ⟨d,_,hd⟩ := walk
  have aux (c : T × Fin 3) : ∃ i, span (reverseSide D.z c) = eisDir i := by
    rw [← M.flag_bank D.z u]
    change ∃ i, D.dir _ = eisDir i
    rw [D.flags,← dir_reverse]
    exact ⟨_,rfl⟩
  rcases b with ⟨i|i,k⟩
  · cases k
    · exact aux (M.right i)
    · exact aux (M.left i)
  · cases k
    · exact ⟨_,hd i⟩
    · exact aux (M.link i)

#print axioms unit_dir

end Atlas

theorem heading_turn : ∀ (d : Sixth) (i : Fin 3),
    -axial (d + 2*(((i+2 : Fin 3).val) : Sixth)) = rot60 (axial (d + 2*(i.val : Sixth))) := by
  decide

#print axioms heading_turn

theorem outer_turn : ∀ (d : Sixth) (k : Fin 4),
    axial (3 - (k.val : Sixth) + d) = (rot60^[6-k.val]) (-axial d) := by decide

#print axioms outer_turn

theorem Angle.fan {a b : Bank I W} {n : ℕ} (h : Angle C L a b n)
    (D : Atlas C u) (walk : BoundaryWalk L u) :
    D.tip a = D.point b ∧ D.dir b = (rot60^[n]) (-D.dir a) := by
  induction h with
  | face c =>
    constructor
    · rw [Atlas.tip,Atlas.point,flag_bank,flag_bank]
      rcases c with ⟨t,i⟩
      fin_cases i <;> rfl
    · rw [D.flags,D.flags,neg_neg]
      exact heading_turn _ _
  | outer i =>
    obtain ⟨d,hd,hw⟩ := walk
    refine ⟨rfl,?_⟩
    change u (M.s (M.s i)) - u (M.s i) = (rot60^[_]) (-(u (M.s i) - u i))
    have ht := hd (M.s i)
    rw [Equiv.symm_apply_apply] at ht
    rw [hw,hw,sub_eq_iff_eq_add.mp ht]
    exact outer_turn (d i) ⟨L.t (M.w (M.s i)),Nat.lt_succ_of_le (L.boundary _)⟩
  | @chain a b c m n h _ _ i j =>
    obtain ⟨e,r⟩ := D.uncut (b := b) h
    exact ⟨i.1.trans (e.symm.trans j.1),by rw [j.2,r,neg_neg,i.2,Nat.add_comm,
      Function.iterate_add_apply]⟩

#print axioms Angle.fan
end Cut
end
end ErdosOlerCore.Delaunay.Mesh
