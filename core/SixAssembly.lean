import PositiveShape
import SixGeometry

namespace ErdosOlerCore.HighDefect
open Delaunay Delaunay.Walls
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} (H : L.Tight)

include H in
theorem no_five_center {a b x y z v : V}
    (hab : a ≠ b) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ax : M.Adj a x) (ay : M.Adj a y) (az : M.Adj a z)
    (bx : M.Adj b x) (by' : M.Adj b y) (bz : M.Adj b z)
    (va : M.Adj v a) (vb : M.Adj v b) (vx : M.Adj v x)
    (vy : M.Adj v y) (vz : M.Adj v z) : False := by
  have hd : L.defect v < -1 := lt_of_not_ge fun e =>
    no_square_link H e va vx vb vy ax (M.adj_symm bx) by' (M.adj_symm ay) hab hxy
  have hc : (neighbors M v).card ≤ 4 := by
    by_cases hv : v ∈ Set.range M.w
    · have := (link_card H v).1 hv
      omega
    · have := (link_card H v).2 hv
      omega
  have hs : ({a,b,x,y,z} : Finset V) ⊆ neighbors M v := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [mem_neighbors]
    grind
  have hn {i j : V} (h : M.Adj i j) : i ≠ j := by
    rintro rfl
    exact M.adj_irrefl i h
  have h5 : ({a,b,x,y,z} : Finset V).card = 5 := by
    simp [hab,hxy,hxz,hyz,hn ax,hn ay,hn az,hn bx,hn by',hn bz]
  have := Finset.card_le_card hs
  omega

#print axioms no_five_center

/- Three distinct square centers would form a closed six-cycle with
the three common neighbors in the link at a positive vertex. -/
include H in
theorem SquareCenters.noBiclique (C : SquareCenters L) : NoBiclique L := by
  intro a b x y z ha hb hx hy hz hab hxy hxz hyz ax ay az bx by' bz
  obtain ⟨u,ua,ux,ub,uy⟩ := C a x b y ha hx hb hy ax (M.adj_symm bx) by' (M.adj_symm ay) hab hxy
  obtain ⟨v,va,vy,vb,vz⟩ := C a y b z ha hy hb hz ay (M.adj_symm by') bz (M.adj_symm az) hab hyz
  obtain ⟨w,wa,wx,wb,wz⟩ := C a x b z ha hx hb hz ax (M.adj_symm bx) bz (M.adj_symm az) hab hxz
  have huv : u ≠ v := by
    rintro rfl
    exact no_five_center H hab hxy hxz hyz ax ay az bx by' bz ua ub ux uy vz
  have huw : u ≠ w := by
    rintro rfl
    exact no_five_center H hab hxy hxz hyz ax ay az bx by' bz ua ub ux uy wz
  have hvw : v ≠ w := by
    rintro rfl
    exact no_five_center H hab hxy hxz hyz ax ay az bx by' bz va vb wx vy vz
  let X : Finset V := {x,y,z,u,v,w}
  have hs : X ⊆ neighbors M a := by
    intro i hi
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hi
    rw [mem_neighbors]
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ax
    · exact ay
    · exact az
    · exact M.adj_symm ua
    · exact M.adj_symm va
    · exact M.adj_symm wa
  have hsize : (X.card : ℤ) < L.defect a + 6 := by
    have hc : X.card ≤ 6 := by
      unfold X
      exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ
        ((Finset.card_insert_le ..).trans (Nat.succ_le_succ Finset.card_le_four)))
    omega
  obtain ⟨t,ht,hleaf⟩ := link_leaf H (by simp [X] : X.Nonempty) hs hsize
  simp only [X,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact huw (hleaf _ (by simp [X]) _ (by simp [X]) (M.adj_symm ux) (M.adj_symm wx))
  · exact huv (hleaf _ (by simp [X]) _ (by simp [X]) (M.adj_symm uy) (M.adj_symm vy))
  · exact hvw (hleaf _ (by simp [X]) _ (by simp [X]) (M.adj_symm vz) (M.adj_symm wz))
  · exact hxy (hleaf _ (by simp [X]) _ (by simp [X]) ux uy)
  · exact hyz (hleaf _ (by simp [X]) _ (by simp [X]) vy vz)
  · exact hxz (hleaf _ (by simp [X]) _ (by simp [X]) wx wz)

#print axioms SquareCenters.noBiclique


include H in
theorem six_labeled (hp : posExcess L.defect = 6) (C : SquareCenters L) :
    Nonempty (SixLabels L) := by
  have mk (D : List (Fin 6 × Fin 6)) (h : Pattern L false D)
      (hr : ∀ i, linked D i (i+1) = true)
      (he : ∀ i j, linked D i j = true →
        ∃ e, (i = first e ∧ j = last e) ∨ (j = first e ∧ i = last e)) :
      Nonempty (SixLabels L) := by
    obtain ⟨p,lab,adj⟩ := h
    refine ⟨⟨p,lab.inj,?_,?_,fun i => (adj _ _).mpr (hr i),
      fun i j hij => he i j ((adj _ _).mp hij)⟩⟩
    · intro i
      simp [lab.val,wt]
    · intro x hx
      obtain ⟨i,hi⟩ := lab.all x hx
      exact ⟨i,hi.symm⟩
  rcases six_shapes H hp (C.noBiclique H) with h|h
  · exact mk c₆ h (by decide) (by decide)
  · exact mk theta₆ h (by decide) (by decide)

#print axioms six_labeled

include H in
theorem six_excluded (C : SquareCenters L) (lower : TripleLower L) :
    posExcess L.defect ≠ 6 := by
  intro hp
  obtain ⟨A⟩ := six_labeled H hp C
  exact SixLabels.exclude hp lower C H A

#print axioms six_excluded

end
end ErdosOlerCore.HighDefect
