import ContactAssembly

/-! A failure of the one-vacancy bound yields a single labelled contact
pattern recurring along a convergent sequence at the critical length.
Additional contacts at the limiting length are allowed. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Filter Topology Finset

variable {m k : ℕ}

abbrev Pattern (m : ℕ) :=
  Finset (Fin m) × Finset (Fin m) × Finset (Fin m) × Finset (Fin m × Fin m)

noncomputable def pattern {L : ℝ} (P : Normalized m L) : Pattern m :=
  (Active.base univ P.y, Active.left univ P.x P.y,
    Active.right univ L P.x P.y, Active.contacts univ P.x P.y)

structure Frozen (k m : ℕ) where
  denom : ℕ → ℕ
  grows : StrictMono denom
  length : ℕ → ℝ
  packing : ∀ t, Normalized m (length t)
  critical : ∀ t, Critical k (denom t) (packing t)
  fixed : ∀ t, pattern (packing t) = pattern (packing 0)
  X : Fin m → ℝ
  Y : Fin m → ℝ
  hx : ∀ i, Tendsto (fun t => (packing t).x i) atTop (𝓝 (X i))
  hy : ∀ i, Tendsto (fun t => (packing t).y i) atTop (𝓝 (Y i))
  hl : Tendsto length atTop (𝓝 ((k:ℝ)-1))

theorem freeze {d : ℕ → ℕ} (hd : StrictMono d) {L : ℕ → ℝ}
    (P : ∀ t, Normalized m (L t)) (hP : ∀ t, Critical k (d t) (P t)) :
    Nonempty (Frozen k m) := by
  obtain ⟨G,hG⟩ := Finite.exists_infinite_fiber (fun t => pattern (P t))
  obtain ⟨φ,hφ,hf⟩ := Nat.exists_strictMono_subsequence
    (P := fun t => pattern (P t) = G) (fun n => by
      obtain ⟨b,hb,hnb⟩ := (Set.infinite_coe_iff.mp hG).exists_gt n
      exact ⟨b,hnb,hb⟩)
  let z := fun t => ((P (φ t)).x,(P (φ t)).y)
  let K : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    Set.Icc (0,0) ((fun _ => (k:ℝ)), (fun _ => Real.sqrt 3*k))
  have hz (t) : z t ∈ K := by
    have hr : 0 < Real.sqrt 3 := by positivity
    have hx (i) : 0 ≤ (P (φ t)).x i ∧ (P (φ t)).x i ≤ k := by
      obtain ⟨a,b,c⟩ := (P (φ t)).inside i
      have hl := sub_nonneg.mp (nonneg_of_mul_nonneg_right (a.trans c) hr)
      exact ⟨nonneg_of_mul_nonneg_right (a.trans b) hr, by linarith [(hP (φ t)).short]⟩
    exact ⟨⟨fun i => (hx i).1,fun i => ((P (φ t)).inside i).1⟩,fun i => (hx i).2,
      fun i => ((P (φ t)).inside i).2.1.trans (mul_le_mul_of_nonneg_left (hx i).2 hr.le)⟩
  obtain ⟨w,_,ψ,hψ,hw⟩ := (show IsCompact K from isCompact_Icc).tendsto_subseq hz
  let f := φ ∘ ψ
  have hd' : StrictMono (d ∘ f) := hd.comp (hφ.comp hψ)
  have hx := tendsto_pi_nhds.mp hw.fst_nhds
  have hy := tendsto_pi_nhds.mp hw.snd_nhds
  refine ⟨d ∘ f, hd', L ∘ f, fun t => P (f t), fun t => hP (f t),
    fun t => (hf (ψ t)).trans (hf (ψ 0)).symm, w.1,w.2,
    hx,hy,?_⟩
  have eq : L ∘ f = fun t => (k:ℝ)-1-1/(d (f t)) := funext fun t => (hP (f t)).side
  rw [eq]
  have ht : Tendsto (fun t => (d (f t) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd'.tendsto_atTop
  simpa only [sub_zero, one_div, Pi.inv_apply] using
    (tendsto_const_nhds (x := (k:ℝ)-1)).sub ht.inv_tendsto_atTop
#print axioms freeze

/-- A counterexample gives one fixed cardinality and one fixed pattern
of labelled walls and contacts at arbitrarily small positive deficits. -/
theorem frozen_of_failure (bad : ¬ OMA.R_wp_erdos_oler_conjecture_R1.H3) :
    ∃ k m : ℕ, Nonempty (Frozen k m) := by
  classical
  have h : ¬ ∀ k : ℕ, 6 ≤ k → ∀ B : ℕ, ∃ n : ℕ, B < n ∧ AtScale k n :=
    fun q => bad (reduce_to_scales q)
  push Not at h
  obtain ⟨k,hk,B,hB⟩ := h
  let d := fun t : ℕ => B + t + 1
  have hd : StrictMono d := fun _ _ h' => by unfold d; omega
  have hx (t : ℕ) : ∃ L : ℝ, ∃ P : Normalized (k*(k+1)/2-1) L, Critical k (d t) P := by
    by_contra! hno
    apply hB (d t) (by unfold d; omega)
    intro m L P crit
    have hsize := crit.size
    subst m
    exact (hno L P crit).elim
  choose L P hp using hx
  exact ⟨k,_,freeze hd P hp⟩
#print axioms frozen_of_failure
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
