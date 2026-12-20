import RimSites
import RimFive

namespace ErdosOlerCore.HighDefect
open Delaunay Delaunay.Walls
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} (H : L.Tight)

/- Common-neighbor clauses of Lemma 4.4. The negative test forbids
adjacent vertices of defect minus two. A nonadjacent pair in a
common-neighbor set gives a square and hence a center of defect
minus two. A fourth common neighbor would force a second such
center next to the first one. -/


include H in
theorem tip_nonadjacent (i : I) : ¬ M.Adj (M.p (M.left i)) (M.p (M.right i)) := by
  intro h
  have h1 := M.adj_src (M.right i)
  have h2 := M.adj_dst (M.right i)
  rw [M.src_right] at h1
  rw [M.dst_right] at h2
  exact ring_triangle H (M.adj_src (M.left i)) (M.adj_dst (M.left i)) h (M.adj_side (M.left i))
    (M.adj_symm h1) h2

#print axioms tip_nonadjacent

include H in
theorem adjacent_lower {x y : V} (he : M.Adj x y) : -3 ≤ L.defect x + L.defect y := by
  have hh : (∑ v ∈ (∅ : Finset V), L.defect v) -
      (∑ v ∈ ({x,y} : Finset V), L.defect v) ≤ 3 := by
    apply L.independent_negative H
    · simp
    · simp
    intro i hi hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    have hn := M.opposite_ne i
    have ht := tip_nonadjacent H i
    have he' := M.adj_symm he
    grind
  rw [Finset.sum_empty,Finset.sum_pair (ne_adj he)] at hh
  omega

#print axioms adjacent_lower

variable (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
include H cycle

theorem path_of_nonadjacent {a b x z : V} (hne : a ≠ b) (hn : ¬M.Adj a b)
    (ax : M.Adj a x) (bx : M.Adj b x) (az : M.Adj a z) (bz : M.Adj b z)
    (hxz : x ≠ z) (nxz : ¬M.Adj x z) :
    ∃ y, L.defect y = -2 ∧ M.Adj x y ∧ M.Adj y z ∧
      ∀ w, M.Adj a w ∧ M.Adj b w ↔ w = x ∨ w = y ∨ w = z := by
  obtain ⟨y,ya,yx,yb,yz⟩ := quadrilateral_center H cycle ax (M.adj_symm bx)
    bz (M.adj_symm az) hne hxz hn nxz
  obtain ⟨dy,hy⟩ := center_degree H ax (M.adj_symm bx) bz (M.adj_symm az)
    hne hxz ya yx yb yz
  refine ⟨y,dy,M.adj_symm yx,yz,?_⟩
  intro w
  constructor
  · rintro ⟨aw,bw⟩
    by_contra! ht
    obtain ⟨hwx,hwy,hwz⟩ := ht
    have nyw : ¬M.Adj y w := by
      intro h
      have hmem := mem_neighbors.mpr h
      rw [hy] at hmem
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      exact hmem.elim (ne_adj aw).symm (fun h1 => h1.elim hwx
        (fun h2 => h2.elim (ne_adj bw).symm hwz))
    obtain ⟨t,ta,ty,tb,tw⟩ := quadrilateral_center H cycle (M.adj_symm ya) yb
      bw (M.adj_symm aw) hne hwy.symm hn nyw
    have dt := (center_degree H (M.adj_symm ya) yb bw (M.adj_symm aw) hne
      hwy.symm ta ty tb tw).1
    have hl := adjacent_lower H ty
    omega
  · rintro (rfl|rfl|rfl)
    · exact ⟨ax,bx⟩
    · exact ⟨M.adj_symm ya,M.adj_symm yb⟩
    · exact ⟨az,bz⟩

#print axioms path_of_nonadjacent

theorem common_neighbors {a b : V} (hne : a ≠ b) (hn : ¬M.Adj a b) :
    let X := neighbors M a ∩ neighbors M b
    X.card ≤ 1 ∨
    (∃ x y, X = {x,y} ∧ M.Adj x y) ∨
    (∃ x y z, X = {x,y,z} ∧ x ≠ z ∧ ¬ M.Adj x z ∧ M.Adj x y ∧
      M.Adj y z ∧ L.defect y = -2) := by
  let X := neighbors M a ∩ neighbors M b
  have h (v : V) : v ∈ X ↔ M.Adj a v ∧ M.Adj b v := by
    simp only [X,Finset.mem_inter,mem_neighbors]
  by_cases hs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → M.Adj x y
  · by_cases hc : X.card ≤ 1
    · exact .inl hc
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (lt_of_not_ge hc)
    have he := hs x hx y hy hxy
    refine .inr (.inl ⟨x,y,?_,he⟩)
    ext z
    change z ∈ X ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hz
      by_contra! hne'
      exact ring_triangle H ((h x).mp hx).1 ((h y).mp hy).1 ((h z).mp hz).1 he
        (hs y hy z hz hne'.2.symm) (hs z hz x hx hne'.1)
    · rintro (rfl|rfl) <;> assumption
  push Not at hs
  obtain ⟨x,hx,z,hz,hxz,hnxz⟩ := hs
  obtain ⟨ax,bx⟩ := (h x).mp hx
  obtain ⟨az,bz⟩ := (h z).mp hz
  obtain ⟨y,dy,hxy,hyz,all⟩ := path_of_nonadjacent H cycle hne hn ax bx az bz hxz hnxz
  refine .inr (.inr ⟨x,y,z,?_,hxz,hnxz,hxy,hyz,dy⟩)
  ext v
  change v ∈ X ↔ _
  simp only [h,all,Finset.mem_insert,Finset.mem_singleton]

#print axioms common_neighbors

end
end ErdosOlerCore.HighDefect
