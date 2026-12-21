import SupportSpread
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open OMA.S_wp_erdos_oler_conjecture Filter Topology
variable {m j k : ℕ}


lemma turn_sep {x y : Fin m → ℝ}
    (sep : ∀ i l, i ≠ l → 1 ≤ (x i-x l)^2+(y i-y l)^2) (t : ℝ) :
    ∀ i l, i ≠ l → 1 ≤ ((x i-t*y i)-(x l-t*y l))^2+((y i+t*x i)-(y l+t*x l))^2 := by
  intro i l ne
  linarith only [sep i l ne,sq_nonneg (t*(x i-x l)),sq_nonneg (t*(y i-y l))]

theorem Frozen.turn_tangent (F : Frozen k m) (hj : 2 ≤ j)
    (small : ∀ a : ℝ, 0 ≤ a → Packs (j*(j+1)/2-1) a → 2*((j:ℝ)-1)+2*Real.sqrt 3 ≤ a)
    (S : Finset (Fin m)) (hs : j*(j+1)/2-1 ≤ S.card)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {s : ℕ → ℝ} (hpos : ∀ t, 0 < s t)
    (zero : Tendsto s atTop (𝓝 0)) (ω : ℝ)
    {a b : Fin m → ℝ}
    (ha : ∀ i, Tendsto (fun t => ((F.packing (φ t)).x i-F.X i)/s t) atTop (𝓝 (a i)))
    (hb : ∀ i, Tendsto (fun t => ((F.packing (φ t)).y i-F.Y i)/s t) atTop (𝓝 (b i))) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
      Real.sqrt 3*((j:ℝ)-1) ≤ supportSpread F.X F.Y p q r ∧
      (Real.sqrt 3*((j:ℝ)-1) = supportSpread F.X F.Y p q r → 0 ≤ supportSpread (fun i => a i-ω*F.Y i) (fun i => b i+ω*F.X i) p q r) := by
  have freq := (Eventually.of_forall (f := (atTop : Filter ℕ)) fun t =>
    support_spread hj small (turn_sep (F.packing (φ t)).sep (ω*s t)) S hs).frequently
  simp only [frequently_exists_finset] at freq
  obtain ⟨p,hp,q,hq,r,hr,fre⟩ := freq
  have hx (i) := (F.hx i).comp hφ.tendsto_atTop
  have hy (i) := (F.hy i).comp hφ.tendsto_atTop
  have rx (i) := (hx i).sub ((zero.const_mul ω).mul (hy i))
  have ry (i) := (hy i).add ((zero.const_mul ω).mul (hx i))
  simp only [mul_zero,zero_mul,sub_zero,add_zero] at rx ry
  have da (i) := (ha i).sub ((hy i).const_mul ω)
  have db (i) := (hb i).add ((hx i).const_mul ω)
  have h := (((((rx r).sub (rx p)).const_mul (Real.sqrt 3)).add (ry r)).add
    (ry p)).sub ((ry q).const_mul 2)
  refine ⟨p,hp,q,hq,r,hr,le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds h fre,?_⟩
  intro eq
  have ht := (((((da r).sub (da p)).const_mul (Real.sqrt 3)).add (db r)).add
    (db p)).sub ((db q).const_mul 2)
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds ht
  refine fre.mono fun t h' => ?_
  rw [eq] at h'
  have e := div_nonneg (sub_nonneg.mpr h') (hpos t).le
  unfold supportSpread at e
  have pos := hpos t
  simp only [Function.comp_apply] at *
  field_simp at e ⊢
  linarith only [e]
#print axioms Frozen.turn_tangent
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
