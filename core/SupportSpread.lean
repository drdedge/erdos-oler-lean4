import ProperWindow
import FrozenContacts

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open OMA.S_wp_erdos_oler_conjecture Filter Topology
variable {m j k : ℕ}

noncomputable def supportSpread (x y : Fin m → ℝ) (p q r : Fin m) : ℝ :=
  Real.sqrt 3*(x r-x p)+y r+y p-2*y q

theorem support_spread (hj : 2 ≤ j)
    (small : ∀ a : ℝ, 0 ≤ a → Packs (j*(j+1)/2-1) a → 2*((j:ℝ)-1)+2*Real.sqrt 3 ≤ a)
    {x y : Fin m → ℝ} (sep : ∀ i l, i ≠ l → 1 ≤ (x i-x l)^2+(y i-y l)^2)
    (S : Finset (Fin m)) (hs : j*(j+1)/2-1 ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, Real.sqrt 3*((j:ℝ)-1) ≤ supportSpread x y p q r := by
  have hn : 6 ≤ j*(j+1) := by nlinarith
  have hne := Finset.card_pos.mp (show 0 < S.card by omega)
  let z := Real.sqrt 3
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨p,hp,P⟩ := S.exists_min_image (fun i => z*x i-y i) hne
  obtain ⟨q,hq,Q⟩ := S.exists_min_image y hne
  obtain ⟨r,hr,R⟩ := S.exists_max_image (fun i => z*x i+y i) hne
  refine ⟨p,hp,q,hq,r,hr,?_⟩
  by_contra! he
  have hl : supportSpread x y p q r / z < (j:ℝ)-1 :=
    (div_lt_iff₀ hz).mpr (by rw [mul_comm]; exact he)
  have lim := proper_window hj small sep hl S (x p+(y q-y p)/z) (y q) (by
    intro i hi
    refine ⟨sub_nonneg.mpr (Q i hi),?_,?_⟩
    · change _ ≤ z * _
      rw [mul_sub,mul_add,mul_div_cancel₀ _ hz.ne']
      linarith only [P i hi]
    · change _ ≤ z * _
      rw [mul_sub,mul_div_cancel₀ _ hz.ne',mul_sub,mul_add,mul_div_cancel₀ _ hz.ne']
      unfold supportSpread
      unfold z at *
      linarith only [R i hi])
  omega
#print axioms support_spread

theorem Frozen.support_tangent (F : Frozen k m) (hj : 2 ≤ j)
    (small : ∀ a : ℝ, 0 ≤ a → Packs (j*(j+1)/2-1) a → 2*((j:ℝ)-1)+2*Real.sqrt 3 ≤ a)
    (S : Finset (Fin m)) (hs : j*(j+1)/2-1 ≤ S.card)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {s : ℕ → ℝ} (hpos : ∀ t, 0 < s t)
    {a b : Fin m → ℝ}
    (ha : ∀ i, Tendsto (fun t => ((F.packing (φ t)).x i-F.X i)/s t) atTop (𝓝 (a i)))
    (hb : ∀ i, Tendsto (fun t => ((F.packing (φ t)).y i-F.Y i)/s t) atTop (𝓝 (b i))) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
      Real.sqrt 3*((j:ℝ)-1) ≤ supportSpread F.X F.Y p q r ∧
      (Real.sqrt 3*((j:ℝ)-1) = supportSpread F.X F.Y p q r → 0 ≤ supportSpread a b p q r) := by
  have freq := (Eventually.of_forall (f := (atTop : Filter ℕ)) fun t =>
    support_spread hj small (F.packing (φ t)).sep S hs).frequently
  simp only [frequently_exists_finset] at freq
  obtain ⟨p,hp,q,hq,r,hr,fre⟩ := freq
  have hx (i) := (F.hx i).comp hφ.tendsto_atTop
  have hy (i) := (F.hy i).comp hφ.tendsto_atTop
  have h := (((((hx r).sub (hx p)).const_mul (Real.sqrt 3)).add (hy r)).add
    (hy p)).sub ((hy q).const_mul 2)
  refine ⟨p,hp,q,hq,r,hr,le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds h fre,?_⟩
  intro eq
  have ht := (((((ha r).sub (ha p)).const_mul (Real.sqrt 3)).add (hb r)).add
    (hb p)).sub ((hb q).const_mul 2)
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds ht
  refine fre.mono fun t h' => ?_
  rw [eq] at h'
  have e := div_nonneg (sub_nonneg.mpr h') (hpos t).le
  unfold supportSpread at e
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [e]
#print axioms Frozen.support_tangent
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
