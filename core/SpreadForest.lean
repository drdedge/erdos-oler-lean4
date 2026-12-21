import ForestLimit
import LeastFailure
import TurnSupport
import FoldWork

/-!
# Limiting forests with simultaneous proper-window constraints

Choose one least failing index and one convergent velocity sequence.
The labels witnessing the support inequalities may depend on the subset,
but the limiting positions, pattern, and normalized velocities do not.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Filter Topology Finset
variable {m k : ℕ}

def AllSpreads (k : ℕ) (X Y a b : Fin m → ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j < k → ∀ S : Finset (Fin m), j*(j+1)/2-1 ≤ S.card → ∀ ω : ℝ,
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
      Real.sqrt 3*((j:ℝ)-1) ≤ supportSpread X Y p q r ∧
      (Real.sqrt 3*((j:ℝ)-1) = supportSpread X Y p q r → 0 ≤ supportSpread (fun i => a i-ω*Y i) (fun i => b i+ω*X i) p q r)

theorem Frozen.spread_test (F : Frozen k m)
    (smaller : ∀ j, 2 ≤ j → j < k → SideBound j) :
    ∃ Z : LimitTest ((k:ℝ)-1) F.X F.Y (pattern (F.packing 0)),
      AllSpreads k F.X F.Y Z.a Z.b ∧ Inward ((k:ℝ)-1) F.X F.Y Z.a Z.b Z.c := by
  have hd := (F.packing 0).pos.trans (F.critical 0).short
  obtain ⟨hi,hs,ht⟩ := packing_limit (x := fun t => (F.packing t).x)
    (y := fun t => (F.packing t).y) F.hx F.hy F.hl hd
    (fun t => (F.packing t).inside) (fun t => (F.packing t).sep)
    (fun t => (F.packing t).sat)
  obtain ⟨φ,s,a,b,c,hφ,hpos,hzero,hc,hn,ha,hb,hL⟩ := velocity_limit
    (x := fun t => (F.packing t).x) (y := fun t => (F.packing t).y)
    F.hx F.hy F.hl (fun t => (F.critical t).short)
  let P := fun t => F.packing (φ t)
  have hx (i) : Tendsto (fun t => (P t).x i) atTop (𝓝 (F.X i)) :=
    (F.hx i).comp hφ.tendsto_atTop
  have hy (i) : Tendsto (fun t => (P t).y i) atTop (𝓝 (F.Y i)) :=
    (F.hy i).comp hφ.tendsto_atTop
  obtain ⟨h1,h2,h3,h4⟩ := tangent_inside (x := fun t => (P t).x)
    (y := fun t => (P t).y) (L := F.length ∘ φ) (s := s) hx hy ha hb hL hpos
    (fun t => (P t).inside) (fun t => (P t).sep)
  obtain ⟨e1,e2,e3,e4⟩ := tangent_contacts (x := fun t => (P t).x)
    (y := fun t => (P t).y) (L := F.length ∘ φ) (s := s) hx hy
    (F.hl.comp hφ.tendsto_atTop) ha hb hL
  refine ⟨⟨a,b,c,hc,hn,hi,hs,ht,h1,h2,h3,h4,?_,?_,?_,?_⟩,?_⟩
  · intro i h
    apply e1 i
    refine (Eventually.of_forall fun t => ?_).frequently
    rw [← F.fixed (φ t)] at h
    exact (mem_filter.mp h).2
  · intro i h
    apply e2 i
    refine (Eventually.of_forall fun t => ?_).frequently
    rw [← F.fixed (φ t)] at h
    exact (mem_filter.mp h).2
  · intro i h
    apply e3 i
    refine (Eventually.of_forall fun t => ?_).frequently
    rw [← F.fixed (φ t)] at h
    exact (mem_filter.mp h).2
  · intro i j h
    apply e4 i j
    refine (Eventually.of_forall fun t => ?_).frequently
    rw [← F.fixed (φ t)] at h
    exact (mem_filter.mp h).2.2.2
  · constructor
    · intro j hj hjk S hs ω
      exact F.turn_tangent hj (smaller j hj hjk) S hs hφ hpos hzero ω ha hb
    · obtain ⟨T⟩ := F.test
      exact F.inward T.drawing hφ hpos ha hb hL
#print axioms Frozen.spread_test

def SpreadForestTest (k m : ℕ) : Prop :=
  6 ≤ k ∧ m = k*(k+1)/2-1 ∧
  ∃ (X Y : Fin m → ℝ) (g : Pattern m) (p q r : Fin m),
    7 ≤ (islands X Y).card ∧ ForestCore (k-1) X Y ∧
    Thin k g ∧ MarkedRadial ((k:ℝ)-1) X Y g ∧ DenseDefect X Y g ∧
    (∃ Z : LimitTest ((k:ℝ)-1) X Y g, AllSpreads k X Y Z.a Z.b ∧
      Inward ((k:ℝ)-1) X Y Z.a Z.b Z.c ∧ FoldBound ((k:ℝ)-1) X Y g) ∧
    (∀ e ∈ g.2.2.2, e.1 < e.2) ∧
    p ∈ g.1 ∧ p ∈ g.2.1 ∧ q ∈ g.1 ∧ q ∈ g.2.2.1 ∧
    r ∈ g.2.1 ∧ r ∈ g.2.2.1 ∧
    ∀ S : Finset (Fin m), (∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) →
      2*S.card ≤ rows g S

theorem spread_forest_of_failure (h : ¬ OMA.R_wp_erdos_oler_conjecture_R1.H3) :
    ∃ k m : ℕ, SpreadForestTest k m := by
  obtain ⟨k,m,smaller,⟨F⟩⟩ := least_frozen h
  let P := F.packing 0
  have hc := F.critical 0
  obtain ⟨p,q,r,hp,hp',hq,hq',hr,hr',_,hcount⟩ := hc.pins
  have hk := hc.large
  have ho : ∀ e ∈ (pattern P).2.2.2, e.1 < e.2 := by
    intro e he
    exact (mem_filter.mp he).2.1
  have pins : p ∈ (pattern P).1 ∧ p ∈ (pattern P).2.1 ∧
      q ∈ (pattern P).1 ∧ q ∈ (pattern P).2.2.1 ∧
      r ∈ (pattern P).2.1 ∧ r ∈ (pattern P).2.2.1 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact mem_filter.mpr ⟨mem_univ _,hp'⟩
    · exact mem_filter.mpr ⟨mem_univ _,by simp only [P,hp,hp',mul_zero]⟩
    · exact mem_filter.mpr ⟨mem_univ _,hq'⟩
    · apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp only [P,hq,hq',sub_self,mul_zero]
    · apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp only [P,hr,hr']
      ring
    · apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp only [P,hr,hr']
      ring
  have rank : ∀ S : Finset (Fin m), (∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) →
      2*S.card ≤ rows (pattern P) S := by
    intro S hS
    rw [rows_eq]
    exact hcount S hS
  obtain ⟨Z,hsp,hw⟩ := F.spread_test smaller
  have hZ : LimitTest (↑(k-1 : ℕ)) F.X F.Y (pattern P) := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    exact Z
  have size : m+1 = (k-1+1)*(k-1+2)/2 := by
    rw [show k-1+1 = k by omega,show k-1+2 = k+1 by omega]
    have hm := hc.size
    have hmul : 2 ≤ k*(k+1) := by nlinarith
    omega
  have dense := hZ.dense size p q r pins ho rank
  obtain ⟨pb,pl,qb,qr,rl,rr⟩ := pins
  have ne : (islands F.X F.Y).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) dense.1)
  exact ⟨k,m,hk,hc.size,F.X,F.Y,pattern P,p,q,r,hZ.seven_sites size ne,
    hZ.forest_core size ne,thin_of_short P (by omega) hc.short,
    F.radial,dense,⟨Z,hsp,hw,F.fold_bound⟩,ho,pb,pl,qb,qr,rl,rr,rank⟩
#print axioms spread_forest_of_failure

theorem reduce_to_spread_forest (h : ∀ k m, ¬ SpreadForestTest k m) :
    OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  by_contra bad
  obtain ⟨k,m,test⟩ := spread_forest_of_failure bad
  exact h k m test
#print axioms reduce_to_spread_forest
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
