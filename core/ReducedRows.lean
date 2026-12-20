import StripBridge

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

/-- The elementary index constraints of the strip in Proposition 6.4.
Only the individual positions, not the existence of complete rows
inside the physical disk, are asserted. -/
structure Rows (F : Move L) (u v : V) where
  s : ℤ
  pos : 1 ≤ s
  row : V → ℤ
  idx : V → ℤ
  distinct : ∀ x y, row x = row y → idx x = idx y → x = y
  first : row u = 0 ∧ idx u = 0
  last : row v = 0 ∧ idx v = s
  adjacent : s = 1 → F.Adj u v
  negatives : ∀ x, F.d x < 0 →
    (row x = 1 ∧ idx x = 0) ∨ (row x = -1 ∧ idx x = s)
  vertical : ∀ x y, F.Adj x y → -1 ≤ row x - row y ∧ row x - row y ≤ 1
  along : ∀ x y, F.Adj x y → (-1 ≤ row x ∧ row x ≤ 1) → (-1 ≤ row y ∧ row y ≤ 1) →
    -1 ≤ idx x - idx y ∧ idx x - idx y ≤ 1
  upper : ∀ x y, F.Adj x y → row x = 0 → row y = 1 → 0 < idx x → idx x ≤ idx y
  lower : ∀ x y, F.Adj x y → row x = 0 → row y = -1 → idx x < s → idx y ≤ idx x

namespace Rows
variable {F : Move L} {u v : V} (R : Rows F u v)

omit [Fintype V] [Fintype I] [Fintype W] in
theorem common {z : V} (zu : F.Adj z u) (zv : F.Adj z v) (G : Rows F u v) :
    (G.s = 1 ∧ G.row z = 1 ∧ G.idx z = 1) ∨
    (G.s = 1 ∧ G.row z = -1 ∧ G.idx z = 0) ∨
    (G.s = 2 ∧ G.row z = 0 ∧ G.idx z = 1) := by
  obtain ⟨ru,iu⟩ := G.first
  obtain ⟨rv,iv⟩ := G.last
  have hs := G.pos
  have hz := G.vertical _ _ zu
  have hi := G.along _ _ zu (by omega) (by omega)
  have hj := G.along _ _ zv (by omega) (by omega)
  have ne₁ : G.row z = G.row u → G.idx z ≠ G.idx u := by
    intro h k
    have e := G.distinct _ _ h k
    exact F.simple u (e ▸ zu)
  have ne₂ : G.row z = G.row v → G.idx z ≠ G.idx v := by
    intro h k
    have e := G.distinct _ _ h k
    exact F.simple v (e ▸ zv)
  have pos := G.upper v z (F.adj_symm zv) rv
  have neg := G.lower u z (F.adj_symm zu) ru
  rcases lt_trichotomy (G.row z) 0 with h|h|h
  · have := neg (by omega) (by omega)
    omega
  · have := ne₁ (h.trans ru.symm)
    have := ne₂ (h.trans rv.symm)
    omega
  · have := pos (by omega) (by omega)
    omega

#print axioms common

omit [Fintype I] [Fintype W] in
theorem regular (hp : posExcess L.defect = 4) (hu : 0 < F.d u)
    (hv : 0 < F.d v) (uv : u ≠ v) {z : V} (zu : F.Adj z u) (zv : F.Adj z v)
    (G : Rows F u v) : F.d z = 0 := by
  have hit0 : hit u v z = 0 := by
    unfold hit
    split
    · rename_i h
      rcases h with rfl|rfl
      · exact (F.simple _ zu).elim
      · exact (F.simple _ zv).elim
    · rfl
  have h := two_units _ (F.mass hp) hu hv uv z
  have hc := G.common zu zv
  by_contra ne
  have := G.negatives z (by omega)
  omega

#print axioms regular

omit [Fintype V] [Fintype I] [Fintype W] in
theorem no_pair {z w : V} (zw : F.Adj z w)
    (zu : F.Adj z u) (zv : F.Adj z v) (wu : F.Adj w u) (wv : F.Adj w v)
    (G : Rows F u v) : False := by
  have hz := G.common zu zv
  have hw := G.common wu wv
  have h := G.vertical _ _ zw
  have e := G.distinct z w (by omega) (by omega)
  exact F.simple w (e ▸ zw)

#print axioms no_pair

/- When the two positives are separated by at least two steps,
neither negative has a common neighbor with the far positive. -/
omit [Fintype V] [Fintype I] [Fintype W] in
theorem far {a b z : V} (nuv : ¬F.Adj u v)
    (ua : F.Adj u a) (vb : F.Adj v b) (az : F.Adj a z) (bz : F.Adj b z)
    (G : Rows F u v) : 0 ≤ F.d z := by
  obtain ⟨ru,iu⟩ := G.first
  obtain ⟨rv,iv⟩ := G.last
  have hs := G.pos
  have hn : G.s ≠ 1 := fun h => nuv (G.adjacent h)
  have ra := G.vertical _ _ ua
  have rb := G.vertical _ _ vb
  have ia := G.along _ _ ua (by omega) (by omega)
  have ib := G.along _ _ vb (by omega) (by omega)
  by_contra! h
  rcases G.negatives z h with ⟨rz,iz⟩|⟨rz,iz⟩
  · have rb' := G.vertical _ _ bz
    have ib' := G.along _ _ bz (by omega) (by omega)
    by_cases e : G.row b = 0
    · have := G.upper b z bz e rz (by omega)
      omega
    · have := G.upper v b vb rv (by omega) (by omega)
      omega
  · have ra' := G.vertical _ _ az
    have ia' := G.along _ _ az (by omega) (by omega)
    by_cases e : G.row a = 0
    · have := G.lower a z az e rz (by omega)
      omega
    · have := G.lower u a ua ru (by omega) (by omega)
      omega

#print axioms far

end Rows

/-- Reduced two-site geometry. Only the coarse index constraints of
Proposition 6.4 are required for the common-neighbor arguments. -/
structure StripModel (L : Walls M) : Prop where
  distinct : ∀ (F : Move L) u v, 0 < F.d u → 0 < F.d v → u ≠ v →
    ∃ i j, F.d i < 0 ∧ F.d j < 0 ∧ i ≠ j
  separation : ∀ (F : Move L) u v, 0 < F.d u → 0 < F.d v → u ≠ v → F.Separated
  develop : ∀ (F : Move L) u v, 0 < F.d u → 0 < F.d v → u ≠ v → F.Touch →
    Nonempty (Rows F u v)

theorem Move.positive_edge (F : Move L) (H : L.Tight) {u v : V}
    (hu : 0 < F.d u) (hv : 0 < F.d v) (he : M.Adj u v) : F.Adj u v := by
  refine .inl ⟨he,?_⟩
  have hi (z : V) (hz : 0 < F.d z) (e : z = F.a ∨ z = F.b) : 2 ≤ L.defect z := by
    have := (F.losses z).1
    rw [hit,ite_eq_left e] at this
    omega
  intro h
  unfold same at h
  exact ne_adj he (L.double_unique H (hi _ hu (by tauto)) (hi _ hv (by tauto)))

#print axioms Move.positive_edge

namespace StripModel
variable (G : StripModel L)

theorem rows (H : L.Tight) {F : Move L} {u v : V}
    (hu : 0 < F.d u) (hv : 0 < F.d v) (uv : u ≠ v) (model : StripModel L) :
    Nonempty (Rows F u v) := by
  apply model.develop F u v hu hv uv
  have sep := model.separation F _ _ hu hv uv
  obtain ⟨i,j,hi,hj,ij⟩ := model.distinct F _ _ hu hv uv
  by_cases he : M.Adj u v
  · by_contra h
    exact (sep h).1 u v hu hv (F.positive_edge H hu hv he)
  · exact F.touch H sep hu hv hi hj uv ij he

#print axioms rows

theorem facts (H : L.Tight) (hp : posExcess L.defect = 4)
    (model : StripModel L) : ReducedFacts L where
  distinct := model.distinct
  separation := model.separation
  no_opposite := by
    intro F u v z w hu hv uv zw zu zv wu wv _
    obtain ⟨R⟩ := model.rows H hu hv uv
    exact R.no_pair zw zu zv wu wv
  regular_tip := by
    intro F u v z hu hv uv _ zu zv
    obtain ⟨R⟩ := model.rows H hu hv uv
    exact R.regular hp hu hv uv zu zv

#print axioms facts
end StripModel

omit [Fintype I] [Fintype W] in
theorem middle_tips (S : StripInput L) (R : Rows S.flip S.u S.v)
    (P : Path L S.u S.flip.a S.flip.b S.v) :
    0 ≤ S.flip.d S.flip.x ∧ 0 ≤ S.flip.d S.flip.y := by
  have h : ¬S.flip.Adj S.u S.v := by
    rintro (⟨e,_⟩|e)
    · exact P.nad e
    have := S.flip.nx
    have := S.flip.ny
    have := P.pa
    unfold same at e
    grind
  have u := S.flip.adj_symm (S.flip.keep (ne_adj P.ab) P.ac (M.adj_symm P.ab))
  have v := S.flip.adj_symm (S.flip.keep P.bd.symm (ne_adj P.cd).symm P.cd)
  obtain ⟨_,xa,xb,ya,yb⟩ := opposite_incidence S.flip.edge
  have aux (z : V) (za : M.Adj z S.flip.a) (zb : M.Adj z S.flip.b) : 0 ≤ S.flip.d z := by
    by_contra! hz
    have az := S.flip.survive hz (M.adj_symm za)
    have bz := S.flip.survive hz (M.adj_symm zb)
    exact hz.not_ge (R.far h u v az bz)
  exact ⟨aux _ xa xb,aux _ ya yb⟩

#print axioms middle_tips

/-- Remaining local placements. The isolated and double cases
use thirds. The end-edge flip uses the one-step hexagon model. -/
structure StripPlacements (L : Walls M) : Prop where
  double : ∀ (S : StripInput L) (Q : EndDoubleCase L),
    S.flip.a = Q.p 0 → S.flip.b = Q.p 1 → S.u = Q.p 0 → S.v = Q.p 2 →
    ∀ R : Rows S.flip S.u S.v, 2 ≤ R.s → Nonempty (Buffer L {Q.p 0,Q.p 2})
  isolated : ∀ (S : StripInput L) (Q : ShortCase L),
    S.flip.a = Q.p 0 → S.flip.b = Q.p 1 → S.u = Q.p 2 → S.v = Q.p 3 →
    ∀ R : Rows S.flip S.u S.v, 2 ≤ R.s → Nonempty (Buffer L {Q.p 1,Q.p 2,Q.p 3})
  endpoint : ∀ S : StripInput L, Path L S.flip.a S.flip.b S.u S.v →
    Cr L S.flip.b S.u → ∀ R : Rows S.flip S.u S.v, R.s = 1 → Nonempty (HexLayout S)

omit [Fintype I] [Fintype W] in
theorem strip_spacing (S : StripInput L) (R : Rows S.flip S.u S.v)
    (hn : ¬M.Adj S.u S.v) : 2 ≤ R.s := by
  have h := R.pos
  by_contra! he
  rcases R.adjacent (by omega) with ⟨e,_⟩|e
  · exact hn e
  have pos : 0 < L.defect S.u := by
    have hloss := (S.flip.losses S.u).1
    have := S.left
    unfold hit at hloss
    split at hloss <;> omega
  have := S.flip.nx
  have := S.flip.ny
  unfold same at e
  grind

#print axioms strip_spacing

theorem StripPlacements.toLayouts (H : L.Tight) (model : StripModel L)
    (geo : StripPlacements L) : Layouts L where
  double := by
    intro S Q ha hb hu hv
    obtain ⟨R⟩ := model.develop _ _ _ S.left S.right S.ne S.touch
    apply geo.double S Q ha hb hu hv R
    apply strip_spacing S R
    rw [hu,hv,Q.edges]
    decide
  isolated := by
    intro S Q ha hb hu hv
    obtain ⟨R⟩ := model.develop _ _ _ S.left S.right S.ne S.touch
    apply geo.isolated S Q ha hb hu hv R
    apply strip_spacing S R
    rw [hu,hv,Q.edges]
    decide
  middle := by
    intro S P _ _
    obtain ⟨R⟩ := model.develop _ _ _ S.left S.right S.ne S.touch
    exact middle_tips S R P
  endpoint := by
    intro S P crit
    obtain ⟨R⟩ := model.develop _ _ _ S.left S.right S.ne S.touch
    apply geo.endpoint S P crit R
    have h := S.flip.positive_edge H S.left S.right P.cd
    have p := R.pos
    obtain ⟨ru,iu⟩ := R.first
    obtain ⟨rv,iv⟩ := R.last
    have := R.along S.u S.v h (by omega) (by omega)
    omega

#print axioms StripPlacements.toLayouts

end
end ErdosOlerCore.HighDefect

namespace ErdosOlerCore.Delaunay
open HighDefect
variable {V T I W : Type} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} {z : V → Point} {K : Set Point} {listed : Face → Prop} {A B : ℝ}

theorem Realized.three_from_rows (R : Realized z K listed A B M L)
    (pair : PairLower L) (triple : TripleLower L)
    (model : posExcess L.defect = 4 → StripModel L)
    (geo : posExcess L.defect = 4 → StripPlacements L) : posExcess L.defect ≤ 3 :=
  R.three_from_layouts pair triple (fun hp => (model hp).facts R.tight hp)
    (fun hp => (geo hp).toLayouts R.tight (model hp))

#print axioms Realized.three_from_rows
end ErdosOlerCore.Delaunay
