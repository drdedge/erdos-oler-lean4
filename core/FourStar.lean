import FourGeometry

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

/-- The obstruction persists after flipping ab to the diagonal
connecting its two negative opposite vertices. The untouched edge
az still has c and d opposite it. -/
structure StarGap (L : Walls M) where
  a : V
  b : V
  c : V
  d : V
  z : V
  units : L.defect a = 1 ∧ L.defect b = 1 ∧ L.defect c = 1 ∧ L.defect d = 1
  spokes : M.Adj a b ∧ M.Adj a c ∧ M.Adj a d
  leaves : b ≠ c ∧ b ≠ d ∧ c ≠ d
  critical : Cr L a b
  opposite : M.Opposite a z c d
  untouched : ¬M.Adj b z

/-- With two critical spokes and three independent leaves, one of the
two critical edges avoids a gap of two between the other two leaves. -/
theorem star_gap (H : L.Tight) (hp : posExcess L.defect = 4)
    {a b c d : V} (pa : L.defect a = 1) (pb : L.defect b = 1)
    (pc : L.defect c = 1) (pd : L.defect d = 1)
    (ab : M.Adj a b) (ac : M.Adj a c) (ad : M.Adj a d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (h₁ : Cr L a b) (h₂ : Cr L a c) :
    Nonempty (StarGap L) := by
  obtain ⟨x,y,oxy,hx,hy⟩ := h₁
  obtain ⟨u,v,ouv,hu,hv⟩ := h₂
  obtain ⟨xy,xa,xb,ya,yb⟩ := opposite_incidence oxy
  obtain ⟨uv,ua,uc,va,vc⟩ := opposite_incidence ouv
  let S : Finset V := {x,y,u,v}
  have many : 3 ≤ S.card := by
    have alt : (u ≠ x ∧ u ≠ y) ∨ (v ≠ x ∧ v ≠ y) := by
      by_contra! h
      have h' : (u = x ∨ u = y) ∧ (v = x ∨ v = y) := by tauto
      have xc : M.Adj x c := by grind
      have yc : M.Adj y c := by grind
      exact no_square_link H (by omega : -1 ≤ L.defect a) ab (M.adj_symm xa) ac
        (M.adj_symm ya) (M.adj_symm xb) xc (M.adj_symm yc) yb bc xy
    have aux (z : V) (hz : z ∈ S) (zx : z ≠ x) (zy : z ≠ y) : 3 ≤ S.card := by
      have hs : ({z,x,y} : Finset V) ⊆ S := by
        intro w hw
        simp only [Finset.mem_insert,Finset.mem_singleton] at hw
        rcases hw with rfl|rfl|rfl
        · exact hz
        · simp [S]
        · simp [S]
      simpa [zx,zy,xy] using Finset.card_le_card hs
    rcases alt with h|h
    · exact aux u (by simp [S]) h.1 h.2
    · exact aux v (by simp [S]) h.1 h.2
  let R : Finset V := {b,c,d}
  have hr : R.card = 3 := by simp [R,bc,bd,cd]
  have dis : Disjoint R S := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [R,S,Finset.mem_insert,Finset.mem_singleton] at hi hj
    grind
  have hs : R ∪ S ⊆ neighbors M a := by
    intro i hi
    simp only [R,S,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton] at hi
    rw [mem_neighbors]
    have := M.adj_symm xa
    have := M.adj_symm ya
    have := M.adj_symm ua
    have := M.adj_symm va
    grind
  have hm := Finset.card_le_card hs
  have hcard := Finset.card_union_of_disjoint dis
  have inner : a ∉ Set.range M.w := by
    intro hw
    have := (link_card H a).1 hw
    omega
  obtain ⟨j,k,ojk⟩ := interior_opposite inner ad
  obtain ⟨jk,ja,jd,ka,kd⟩ := opposite_incidence ojk
  have touch : j ∈ R ∪ S ∨ k ∈ R ∪ S := by
    have small : (neighbors M a \ (R ∪ S)).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset hs]
      have := (link_card H a).2 inner
      omega
    by_contra! h
    have hj := Finset.mem_sdiff.mpr
      (And.intro (mem_neighbors.mpr (M.adj_symm ja)) h.1)
    have hk := Finset.mem_sdiff.mpr
      (And.intro (mem_neighbors.mpr (M.adj_symm ka)) h.2)
    exact jk (Finset.card_le_one.mp small _ hj _ hk)
  have gap (z : V) (hz : z ∈ R ∪ S) (za : M.Adj z a) (zd : M.Adj z d) :
      Nonempty (StarGap L) := by
    have hz' : z ∈ S := by
      rcases Finset.mem_union.mp hz with h|h
      · have pos : 0 < L.defect z := by
          simp only [R,Finset.mem_insert,Finset.mem_singleton] at h
          grind
        exact (L.triangle_free H hp.ge pos (by omega : 0 < L.defect a)
          (by omega : 0 < L.defect d) za ad (M.adj_symm zd)).elim
      · exact h
    have e : M.Adj z b ∨ M.Adj z c := by
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz'
      grind
    rcases e with h|h
    · have ho := two_common H (M.adj_symm za) (M.adj_symm ab)
        (M.adj_symm h) (M.adj_symm ad) (M.adj_symm zd) bd
      have untouched : ¬M.Adj c z := by
        intro he
        exact ((opposite_full H ho (M.adj_symm ac) he).elim bc.symm cd)
      exact ⟨⟨a,c,b,d,z,⟨pa,pc,pb,pd⟩,⟨ac,ab,ad⟩,⟨bc.symm,cd,bd⟩,
        ⟨u,v,ouv,hu,hv⟩,ho,untouched⟩⟩
    · have ho := two_common H (M.adj_symm za) (M.adj_symm ac)
        (M.adj_symm h) (M.adj_symm ad) (M.adj_symm zd) cd
      have untouched : ¬M.Adj b z := by
        intro he
        exact ((opposite_full H ho (M.adj_symm ab) he).elim bc bd)
      exact ⟨⟨a,b,c,d,z,⟨pa,pb,pc,pd⟩,⟨ab,ac,ad⟩,⟨bc,bd,cd⟩,
        ⟨x,y,oxy,hx,hy⟩,ho,untouched⟩⟩
  exact touch.elim (fun h => gap j h ja jd) (fun h => gap k h ka kd)

#print axioms star_gap

open Delaunay.Walls

theorem pattern_gap (H : L.Tight) (hp : posExcess L.defect = 4)
    (pat : Pattern L false star₄) : Nonempty (StarGap L) := by
  obtain ⟨p,labels,adj⟩ := pat
  have val (i : Fin 4) : L.defect (p i) = 1 := by simp [labels.val,wt]
  let S : Finset V := {p 1,p 2,p 3}
  have leaf (x : V) (hx : x ∈ S) : L.defect x = 1 ∧ M.Adj (p 0) x := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨val _,(adj _ _).mpr (by decide)⟩
    · exact ⟨val _,(adj _ _).mpr (by decide)⟩
    · exact ⟨val _,(adj _ _).mpr (by decide)⟩
  have mass : 4 ≤ ∑ v ∈ insert (p 0) S, L.defect v := by
    norm_num [S,labels.inj.eq_iff,val]
  have marks (x : V) (hx : x ∈ S) : 0 < L.defect x ∧ M.Adj (p 0) x := by
    obtain ⟨h₁,h₂⟩ := leaf x hx
    exact ⟨by omega,h₂⟩
  obtain ⟨b,hb,c,hc,bc,h₁,h₂⟩ := critical_star H (labels.pos 0) marks mass
  have small : ({b,c} : Finset V) ⊂ S := by
    have hs : S.card = 3 := by simp [S,labels.inj.eq_iff]
    exact ⟨Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc),fun h => by
      have := Finset.card_le_card h
      simp [bc,hs] at this⟩
  obtain ⟨d,hd,hne⟩ := Finset.exists_of_ssubset small
  simp only [Finset.mem_insert,Finset.mem_singleton] at hne
  exact star_gap H hp (val 0) (leaf _ hb).1 (leaf _ hc).1 (leaf _ hd).1
    (leaf _ hb).2 (leaf _ hc).2 (leaf _ hd).2 bc (by grind) (by grind) h₁ h₂

#print axioms pattern_gap

end
end ErdosOlerCore.HighDefect
