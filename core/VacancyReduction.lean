import Vacancy
import Remaining
import WallCounts

namespace ErdosOlerCore.Exterior
noncomputable section

/-- Local data after removing a single classified patch. A and P are
the normalized area and perimeter of the original container. The three
bookkeeping identities distinguish patch faces from mixed wall edges. -/
inductive Assembly (V : Type) [Fintype V] [DecidableEq V] (A P : ℝ) : Prop where
  | build {F I W R M B : Type} [Fintype F] [Fintype I] [Fintype W]
    [Fintype R] [Fintype M] [Fintype B] {Eb J U S total : ℝ}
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
    (rimSum : total = (∑ r, rim (X (edge e r)) (b r) (cap r)) + ∑ i, (m i).cost)
    (nf nj : ℕ)
    (faces : A = U + nf + (∑ f, area f) + Eb)
    (boundary : P = J + nj + (∑ i, len i) + ∑ i, (m i).l)
    (euler : nf + Fintype.card F + nj + Fintype.card W + Fintype.card M + 2 =
      2 * Fintype.card V) : Assembly V A P

theorem Assembly.bound {V : Type} [Fintype V] [DecidableEq V] {A P : ℝ}
    (h : Assembly V A P) : 2 * (Fintype.card V : ℝ) ≤ A + P := by
  cases h with
  | build patch e X θ area len b cap d m p w a ν virtual count tests hwa hc hang hs
      rimSum nf nj faces boundary euler =>
    have eu := congrArg Nat.cast (α := ℕ) (β := ℝ) euler
    push_cast at eu
    have hh := surplus (E := A + P + 2 - 2 * Fintype.card V)
      patch e X θ area len b cap d m p w a ν virtual count tests hwa hc hang hs
      (by simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                     nsmul_eq_mul, mul_one]; linarith only [faces, boundary, eu]) rimSum
    linarith only [hh]

#print axioms Assembly.bound
end
end ErdosOlerCore.Exterior

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
open ErdosOlerCore.Exterior Normalized

/-- The two residual geometric constructions. -/
def TriangleAssembly : Prop :=
  ∀ (k m : ℕ) (L : ℝ) (P : Normalized m L), 4 ≤ k → m = k*(k+1)/2-1 →
    L < (k : ℝ)-1 → (k : ℝ)-1-L < 1/4 → P.Full k →
    Assembly (Fin m) (L^2) (3*L)

def ReflectedAssembly : Prop :=
  ∀ (k m : ℕ) (L : ℝ) (P : Normalized m L), 4 ≤ k → m = k*(k+1)/2-1 →
    L < (k : ℝ)-1 → (k : ℝ)-1-L < 1/4 → P.strip.card + 1 = k →
    Fintype.card P.Copies + 1 = k^2 → (∀ b, (P.outsideWall b).strip.card = k) →
    Assembly P.Copies (2*L^2) (4*L)

theorem from_assemblies (tri : TriangleAssembly) (rh : ReflectedAssembly) : H3 := by
  intro k hk a _ L δ hδ hsmall h
  have kr : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have lt : L < (k : ℝ)-1 := sub_pos.mp hδ
  have pos : 0 < L := by unfold δ at hsmall; linarith
  obtain ⟨P⟩ := h.normalize pos
  change Normalized _ L at P
  rcases P.select_container hk rfl lt with hf|⟨Q, _, hn, hq, hw⟩
  · have hb := (tri k _ L P hk rfl lt hsmall hf).bound
    rw [Fintype.card_fin] at hb
    have hs := surplus_delta_bound_of_nonneg hk pos.le lt (by linarith only [hb])
    exact (not_lt.mpr (by linarith only [hb])) hs.2.2.2
  · have hb := (rh k _ L Q hk rfl lt hsmall hn hq hw).bound
    have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) hq
    push_cast at hc
    nlinarith only [hb, hc, mul_pos (sub_pos.mpr lt)
      (show 0 < (k : ℝ) + (L+1) by linarith)]

theorem reduce_to_assemblies (tri : TriangleAssembly) (rh : ReflectedAssembly) :
    OMA.R_wp_erdos_oler_conjecture_R1.H3 := remaining (from_assemblies tri rh)

#print axioms from_assemblies
#print axioms reduce_to_assemblies
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
