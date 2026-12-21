import NearestSlot
import MixedCount

/-! A crowded opposite corner forces a private corner across the seam. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

theorem third_radius {p : ℕ × ℕ} {x y u v z w a b : ℝ}
    (hx : 12*cornerD x y p + (3*a-1)^2 ≤ 4)
    (hu : 12*cornerD u v p + (3*b-1)^2 ≤ 4)
    (xu : 1 ≤ (x-u)^2+(y-v)^2) (xz : 1 ≤ (x-z)^2+(y-w)^2)
    (uz : 1 ≤ (u-z)^2+(v-w)^2) : 1 ≤ 3*cornerD z w p := by
  unfold cornerD at hx hu ⊢
  linarith only [hx,hu,xu,xz,uz,sq_nonneg (x+u+z-3*p.1-3*p.2/2),
    sq_nonneg (y+v+w-3*Real.sqrt 3*p.2/2),sq_nonneg (3*a-1),sq_nonneg (3*b-1)]
#print axioms third_radius

theorem forced_preferred {f g : ℝ} {i j : Fin 3} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hfg : f+g ≤ 1) (pref : Preferred f g j) (high : 1/2 < bary f g i) : j = i := by
  have le := pref.1 i
  fin_cases j <;> fin_cases i <;> first | rfl | norm_num [bary] at le high; linarith
#print axioms forced_preferred

variable {A : Finset Face} (x y f g : Face → ℝ) (j : Face → Fin 3)
    (h : ∀ t ∈ A, FacePosition (x t) (y t) t.1 t.2.1 t.2.2 (f t) (g t))
    (sep : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → 1 ≤ (x t-x u)^2+(y t-y u)^2)
    (pref : ∀ t ∈ A, Preferred (f t) (g t) (j t))

include h sep pref in
theorem contested_pair {t u : Face} {i : Fin 3} (ht : t ∈ A) (hu : u ∈ A)
    (heavy : 1 < bary (f t) (g t) i + bary (f u) (g u) i)
    (crowd : 2 ≤ (A.filter fun s => s ≠ t ∧ apex s (j s) = apex t i).card) :
    j u = i ∧ ∀ s ∈ A, apex s (j s) = apex u i → s = u := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp crowd
  obtain ⟨ma,at',ea⟩ := mem_filter.mp ha
  obtain ⟨mb,bt,eb⟩ := mem_filter.mp hb
  have da := preferred_radius (h a ma) (pref a ma)
  have db := preferred_radius (h b mb) (pref b mb)
  rw [ea] at da
  rw [eb] at db
  have low := third_radius da db (sep a ma b mb ab) (sep a ma t ht at') (sep b mb t ht bt)
  unfold cornerD at low
  have rad := radial_apex (h t ht) i
  have high : 1 < 3*(bary (f u) (g u) i)^2 := by
    have lt : 1-bary (f t) (g t) i < bary (f u) (g u) i := by linarith only [heavy]
    linarith only [low,rad.2,pow_lt_pow_left₀ lt rad.1 (by decide : 2 ≠ 0)]
  have pos : 0 < bary (f u) (g u) i := by linarith only [heavy,rad.1]
  refine ⟨forced_preferred (h u hu).1 (h u hu).2.1 (h u hu).2.2.1 (pref u hu) ?_,?_⟩
  · by_contra! le
    linarith only [high,pow_le_pow_left₀ pos.le le 2]
  intro s hs eq
  by_contra ne
  exact high.not_ge (preferred_block (h u hu) (h s hs) (pref s hs) eq.symm (sep u hu s hs (Ne.symm ne)))
#print axioms contested_pair

include h sep pref in
theorem contested_seam {e : Seam} (he : e ∈ bridges A) (b : Bool)
    (crowd : 2 ≤ (A.filter fun s =>
      s ≠ (slot (e,b)).1 ∧ apex s (j s) = seamTip e b).card) :
    j (slot (e,!b)).1 = e.2 ∧ ∀ s ∈ A,
      apex s (j s) = seamTip e (!b) → s = (slot (e,!b)).1 := by
  rcases e with ⟨⟨t,u⟩,i⟩
  obtain ⟨hz,ht,hu,h1,h2⟩ := mem_filter.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp hz).1
  change t.2.2 = true at ht
  change u.2.2 = false at hu
  have hne : t ≠ u := fun eq => by rw [eq,hu] at ht; contradiction
  have hA := h t ha
  have hB := h u hb
  rw [ht] at hA
  rw [hu] at hB
  have adj := hA.adjacent hB (sep t ha u hb hne)
  have heavy : 1 < bary (f t) (g t) i + bary (f u) (g u) i := by
    fin_cases i <;> norm_num at h1 h2
    · exact adj.1 h1 h2
    · exact adj.2.1 h1 h2
    · exact adj.2.2 h1 h2
  cases b
  · rw [add_comm] at heavy
    exact contested_pair x y f g j h sep pref hb ha heavy crowd
  · exact contested_pair x y f g j h sep pref ha hb heavy crowd
#print axioms contested_seam

/- Two different seams cannot both force the same opposite face. -/
include h sep pref in
theorem crowded_injective {B : Finset (Seam × Bool)}
    (sub : B ⊆ bridges A ×ˢ univ)
    (crowd : ∀ q ∈ B, 2 ≤ (A.filter fun s =>
      s ≠ (slot q).1 ∧ apex s (j s) = seamTip q.1 q.2).card) :
    Set.InjOn (fun q : Seam × Bool => (slot (q.1,!q.2)).1) B := by
  rintro ⟨e,b⟩ he ⟨r,c⟩ hr eq
  have me := (mem_product.mp (sub he)).1
  have mr := (mem_product.mp (sub hr)).1
  have i := (contested_seam x y f g j h sep pref me b (crowd (e,b) he)).1
  have k := (contested_seam x y f g j h sep pref mr c (crowd (r,c) hr)).1
  change (slot (e,!b)).1 = (slot (r,!c)).1 at eq
  have same : (e,!b) = (r,!c) := by
    apply slot_inj A
    · exact mem_product.mpr ⟨me,mem_univ _⟩
    · exact mem_product.mpr ⟨mr,mem_univ _⟩
    exact Prod.ext eq (i.symm.trans ((congrArg j eq).trans k))
  simpa using same
#print axioms crowded_injective
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
