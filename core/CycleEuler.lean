import CycleFill

/-! Every selected component touches the cycle. Indeed a component
avoiding the cycle would be closed under pairing across every side
and could not have a boundary side. The signed area identity rules out
such a component. This gives the lower Euler inequality. -/

namespace ErdosOlerCore.Delaunay
noncomputable section
open Mesh
open scoped Classical
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
variable {k : ℕ} [NeZero k]

namespace Belt
namespace Filling
variable {B : Belt M k} (F : Filling B)
variable [Fintype I] [Fintype W] [DecidableEq V]

def R (v : V) := M.Reached F.links (B.p 0) v

theorem rim_reached (i : Fin k) : F.R (B.p i) := by
  have hs (j : Fin k) (h : F.R (B.p j)) : F.R (B.p (j+1)) :=
    Reached.step h (B.c j) (F.rim_live ((B.mem_edges _).mpr ⟨j,rfl⟩)) (B.sides j)
  have hm (m : ℕ) : ∀ j : Fin k, j.val = m → F.R (B.p j) := by
    induction m with
    | zero => intro j hj; rw [show j = 0 from Fin.ext hj]; exact reach_start
    | succ m ih =>
      intro j hj
      let a : Fin k := ⟨m,by omega⟩
      have he : a + (1 : Fin k) = j := by
        have hk := B.wide
        rw [Fin.ext_iff,Fin.val_add]
        change (m + 1%k)%k = j.val
        rw [Nat.mod_eq_of_lt (by omega : 1 < k),Nat.mod_eq_of_lt (by omega),hj]
      rw [← he]; exact hs a (ih a rfl)
  exact hm _ i rfl


#print axioms rim_reached

theorem corner_step {c : T × Fin 3} (h : F.u c.1 ≠ 0) :
    F.R (M.p c) ↔ F.R (M.src c) := by
  let d := (c.1,c.2+2)
  have he := F.incident d h
  have hd : M.src d = M.p c ∧ M.dst d = M.src c := (M.rotate_two c).2
  exact ⟨fun t => Reached.step t d he (.inl hd),fun t => Reached.step t d he (.inr hd)⟩

#print axioms corner_step

theorem corner_pair {c : T × Fin 3} (h : F.u c.1 ≠ 0) :
    F.R (M.src c) ↔ F.R (M.dst c) :=
  ⟨fun t => Reached.step t c (F.incident c h) (.inl ⟨rfl,rfl⟩),
    fun t => Reached.step t c (F.incident c h) (.inr ⟨rfl,rfl⟩)⟩

#print axioms corner_pair

def cold (t : T) := F.u t ≠ 0 ∧ ∀ i, ¬ F.R (M.p (t,i))

theorem cold_iff (c : T × Fin 3) : F.cold c.1 ↔ F.u c.1 ≠ 0 ∧ ¬ F.R (M.src c) := by
  constructor
  · exact fun h => ⟨h.1,h.2 (c.2+1)⟩
  · rintro ⟨h,hn⟩
    refine ⟨h,?_⟩
    intro j
    have hj : j = c.2 ∨ j = c.2+1 ∨ j = c.2+2 := by
      exact (show ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 by decide) c.2 j
    rcases hj with rfl|rfl|rfl
    · exact mt (F.corner_step h).mp hn
    · exact hn
    · exact mt (F.corner_pair h).mpr hn

#print axioms cold_iff

theorem hot_rim {c : T × Fin 3} (hc : M.edge c ∈ B.edges) : F.R (M.src c) := by
  obtain ⟨i,hi⟩ := (B.mem_rim _).mp (B.edge_rim hc).1
  rw [← hi]
  exact F.rim_reached i

#print axioms hot_rim

theorem cold_pair (i : I) : F.cold (M.left i).1 ↔ F.cold (M.right i).1 := by
  rw [F.cold_iff (M.left i),F.cold_iff (M.right i)]
  have hl : M.edge (M.left i) = .inl i := by simp [edge,left]
  have hr : M.edge (M.right i) = .inl i := by simp [edge,right]
  by_cases h : Sum.inl i ∈ B.edges
  · simp [F.hot_rim (c:=M.left i) (hl.symm ▸ h),F.hot_rim (c:=M.right i) (hr.symm ▸ h)]
  have he := not_not.mp (mt (F.supported (.inl i)).mp h)
  rw [faceChain,cancel_eq] at he
  rw [M.src_right,← he]
  exact and_congr_right fun hu => not_congr (F.corner_pair hu)

#print axioms cold_pair

theorem cold_wall (i : W) : ¬F.cold (M.link i).1 := by
  rw [F.cold_iff (M.link i)]
  rintro ⟨h,hn⟩
  apply hn
  apply F.hot_rim
  rw [show M.edge (M.link i) = .inr i by simp [edge,link]]
  exact (F.supported _).mp h

#print axioms cold_wall

variable [Fintype T]

theorem all_reached (c : T × Fin 3) (h : F.u c.1 ≠ 0) : F.R (M.p c) := by
  have hh := M.no_closed F.cold F.cold_pair F.cold_wall c.1
  rw [F.cold_iff c] at hh
  exact (F.corner_step h).mpr (not_not.mp (fun hn => hh ⟨h,hn⟩))

#print axioms all_reached

variable [Fintype V]

def inner := Finset.univ.filter (fun v : V =>
  v ∉ B.rim ∧ ∃ c : T × Fin 3, M.p c = v ∧ F.u c.1 ≠ 0)

omit [Fintype I] [Fintype W] in
theorem inner_iff (v : V) : v ∈ F.inner ↔
    v ∉ B.rim ∧ ∃ c : T × Fin 3, M.p c = v ∧ F.u c.1 ≠ 0 := by simp [inner]

#print axioms inner_iff

theorem euler_lower : 2*F.inner.card + k ≤ F.triangles.card + 2 := by
  have h : ∀ v ∈ F.inner ∪ B.rim, M.Reached F.links (B.p 0) v := by
    intro v hv
    rcases Finset.mem_union.mp hv with t|t
    · obtain ⟨_,c,rfl,hu⟩ := (F.inner_iff _).mp t
      exact F.all_reached c hu
    · obtain ⟨i,rfl⟩ := (B.mem_rim _).mp t
      exact F.rim_reached i
  have hi := disk_inequality h F.fits
  have hd : Disjoint F.inner B.rim :=
    Finset.disjoint_left.mpr fun v hv => ((F.inner_iff v).mp hv).1
  rw [Finset.card_union_of_disjoint hd,B.rim_card] at hi
  have := F.count
  omega

#print axioms euler_lower

end Filling

end Belt
end
end ErdosOlerCore.Delaunay
