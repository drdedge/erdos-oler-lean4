import FrozenContacts
import PackingLimit
import Velocity
import Tangent

/-! Recurrent contacts give equations, new contacts give inequalities.
The normalized deficit c may vanish. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Filter Topology Finset
variable {m k : ℕ}

structure LimitTest (D : ℝ) (X Y : Fin m → ℝ) (g : Pattern m) where
  a : Fin m → ℝ
  b : Fin m → ℝ
  c : ℝ
  nonneg : 0 ≤ c
  nonzero : 0 < c ∨ ∃ i, a i ≠ 0 ∨ b i ≠ 0
  inside : ∀ i, 0 ≤ Y i ∧ Y i ≤ Real.sqrt 3 * X i ∧ Y i ≤ Real.sqrt 3 * (D-X i)
  sep : ∀ i j, i ≠ j → 1 ≤ (X i-X j)^2 + (Y i-Y j)^2
  cover : ∀ u v : ℝ, 0 ≤ v → v ≤ Real.sqrt 3 * u → v ≤ Real.sqrt 3 * (D-u) →
    ∃ i, (u-X i)^2 + (v-Y i)^2 ≤ 1
  base : ∀ i, Y i = 0 → 0 ≤ b i
  left : ∀ i, Y i = Real.sqrt 3 * X i → b i ≤ Real.sqrt 3 * a i
  right : ∀ i, Y i = Real.sqrt 3 * (D-X i) → b i ≤ -Real.sqrt 3 * (a i+c)
  pair : ∀ i j, i ≠ j → (X i-X j)^2+(Y i-Y j)^2 = 1 →
    0 ≤ (X i-X j)*(a i-a j)+(Y i-Y j)*(b i-b j)
  baseEq : ∀ i ∈ g.1, Y i = 0 ∧ b i = 0
  leftEq : ∀ i ∈ g.2.1, Y i = Real.sqrt 3 * X i ∧ b i = Real.sqrt 3 * a i
  rightEq : ∀ i ∈ g.2.2.1, Y i = Real.sqrt 3 * (D-X i) ∧ b i = -Real.sqrt 3 * (a i+c)
  pairEq : ∀ i j, (i,j) ∈ g.2.2.2 → (X i-X j)^2+(Y i-Y j)^2 = 1 ∧
    (X i-X j)*(a i-a j)+(Y i-Y j)*(b i-b j) = 0

theorem Frozen.test (F : Frozen k m) :
    Nonempty (LimitTest ((k:ℝ)-1) F.X F.Y (pattern (F.packing 0))) := by
  have hd := (F.packing 0).pos.trans (F.critical 0).short
  obtain ⟨hi,hs,ht⟩ := packing_limit (x := fun t => (F.packing t).x)
    (y := fun t => (F.packing t).y) F.hx F.hy F.hl hd
    (fun t => (F.packing t).inside) (fun t => (F.packing t).sep)
    (fun t => (F.packing t).sat)
  obtain ⟨φ,s,a,b,c,hφ,hpos,_,hc,hn,ha,hb,hL⟩ := velocity_limit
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
  refine ⟨a,b,c,hc,hn,hi,hs,ht,h1,h2,h3,h4,?_,?_,?_,?_⟩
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
#print axioms Frozen.test
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
