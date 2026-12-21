import Exterior
import FanZigzag
import CentralEars

/-! Section 9. The exposed edges of an interior fan exclude its paired
spokes. An interface edge shared with an exterior face and an edge of
the patch on a wall are counted separately. -/
namespace ErdosOlerCore
namespace Exterior
noncomputable section
open Patch

/-- A patch determines four totals: surplus, mixed length excess,
weighted angular deficit and exposed rim correction. -/
inductive Interior : ℝ → ℝ → ℝ → ℝ → Prop where
  | zigzag (x : Zigzag) :
    Interior x.U 0 x.Sext
      (x.p.linkCost + x.p.right.px + x.q.linkCost + x.q.right.px)
  | full (p q r s : PhysicalPair)
      (h₁ : p.right.Opposed s.right) (h₂ : q.right.Opposed r.right) :
    Interior (Fan.full p q r s).U 0 (Fan.full p q r s).Sext
      (p.linkCost + q.linkCost + r.linkCost + s.linkCost)
  | wall (p q : PhysicalPair) (m : Bank) (h : p.right.Opposed m) :
    Interior (Fan.wall p q m).U (Real.sqrt m.z - 1) (Fan.wall p q m).Sext
      (p.linkCost + q.linkCost + m.py + q.right.px)
  | central {R a b c : ℝ} (u : Central.Ear a (Central.sqSide R a))
      (v : Central.Ear b (Central.sqSide R b)) (w : Central.Ear c (Central.sqSide R c))
      (hR : R ∈ Set.Icc 0 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hs : a+b+c = 180) :
    Interior (Central.patchSurplus u v w) 0 (4/3 * (360 - (u.c + v.c + w.c)))
      (u.rim + v.rim + w.rim)

theorem Interior.bound {U J S total : ℝ} (h : Interior U J S total) :
    200 - S + total ≤ 100 * U + 110 * J := by
  cases h with
  | zigzag x => rw [← x.rim_eq]; simpa using x.interior
  | full p q r s h₁ h₂ => simpa using Fan.full_interior p q r s h₁ h₂
  | wall p q m hm => exact Fan.wall_interior p q m hm
  | central u v w hR ha hb hc hs =>
    linarith only [Central.central_interior u v w hR ha hb hc hs]

#print axioms Interior.bound

variable {V F I W R M B : Type} [Fintype V] [DecidableEq V] [Fintype F]
  [Fintype I] [Fintype W] [Fintype R] [Fintype M] [Fintype B]

/-- At every vertex, exterior sectors comprise the actual exterior
corners together with virtual sectors of sixty degrees. The sum over
empty fibers keeps the fan center even when no exterior face meets it. -/
theorem sectors {Eb J : ℝ} (d : WallData B Eb J)
    (p : F × Fin 3 → V) (w : B → V) (a : V → ℝ) (θ : F × Fin 3 → ℝ)
    (ν : V → ℝ) (virtual count : V → ℕ)
    (hwa : ∀ i, d.weight i = a (w i))
    (hc : ∀ v, (Finset.univ.filter (fun i => p i = v)).card + virtual v = count v)
    (hang : ∀ v, (∑ i with p i = v, θ i) + 60 * virtual v + ν v =
      360 + ∑ i with w i = v, (d.ψ (d.s.symm i) - d.ψ i)) :
    (∑ v, a v * (ν v - (360 - 60 * count v))) =
      raw θ (fun i => a (p i)) + d.correction := by
  have he := weight_by_incidence p a (fun i => 60 - θ i)
  rw [Fintype.sum_prod_type] at he
  unfold raw WallData.correction
  simp only [hwa]
  rw [← he, ← weight_by_incidence w a (fun i => d.ψ (d.s.symm i) - d.ψ i),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_add, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hc v, Nat.cast_add]
  exact congrArg (fun z : ℝ => a v * z) (by linarith [hang v])

#print axioms sectors

/-- Combine the actual local inequalities. The remaining data are
incidences, local metric/weight tests, sector counts and the area split. -/
theorem surplus {Eb J U S total E : ℝ}
    (patch : Interior U J S total)
    (e : (F × Fin 3) ≃ ((I × Bool) ⊕ (W ⊕ R)))
    (X θ : F × Fin 3 → ℝ) (area : F → ℝ)
    (len : W → ℝ) (b cap : R → ℝ) (d : WallData B Eb J) (m : M → Missing)
    (p : F × Fin 3 → V) (w : B → V) (a ν : V → ℝ) (virtual count : V → ℕ)
    (tests : Tests e X θ area (fun i => a (p i)) len b cap)
    (hwa : ∀ i, d.weight i = a (w i))
    (hc : ∀ v, (Finset.univ.filter (fun i => p i = v)).card + virtual v = count v)
    (hang : ∀ v, (∑ i with p i = v, θ i) + 60 * virtual v + ν v =
      360 + ∑ i with w i = v, (d.ψ (d.s.symm i) - d.ψ i))
    (hs : S = ∑ v, a v * (ν v - (360 - 60 * count v)))
    (split : E = U + ((∑ f, (area f-1)) + (∑ w, (len w-1)) +
      (∑ i, ((m i).l-1)) + Eb + J))
    (rimSum : total = (∑ r, rim (X (edge e r)) (b r) (cap r)) + ∑ i, (m i).cost) :
    2 ≤ E := by
  have hout := corrected e X θ area _ len b cap tests d m
    (hs.trans (sectors d p w a θ ν virtual count hwa hc hang)) rfl rimSum
  linarith only [hout, split, patch.bound]

#print axioms surplus
end
end Exterior
end ErdosOlerCore
