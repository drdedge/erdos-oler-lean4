import SmallCells
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

set_option maxHeartbeats 800000 in
theorem triple_center {V : Finset (ℕ × ℕ)} (hv : V.card ≤ 7)
    (f g h : ℕ × ℕ → ℤ)
    (sum : ∀ p, f p + g p + h p = 0)
    (inj : ∀ p q, f p = f q → g p = g q → p = q)
    (bad : ¬ (∃ p ∈ V, ∃ u, (u = f ∨ u = g ∨ u = h) ∧
      ((∀ q ∈ V, q ≠ p → u p < u q) ∨ (∀ q ∈ V, q ≠ p → u q < u p)))) :
    ∃ z : ℕ × ℕ, ∀ ⦃a b c : ℕ × ℕ⦄, a ∈ V → b ∈ V → c ∈ V →
      (f a = f c ∧ f a < f b) → (g a = g b ∧ g a < g c) →
      (h b = h c ∧ h b < h a) → z = a ∨ z = b ∨ z = c := by
  classical
  rcases V.eq_empty_or_nonempty with he|hne
  · exact ⟨(0,0),fun _ _ _ ha => by simp [he] at ha⟩
  let low := fun u : (ℕ × ℕ) → ℤ => V.filter fun p => ∀ q ∈ V, u p ≤ u q
  have many (u) (hu : u = f ∨ u = g ∨ u = h) : 2 ≤ (low u).card := by
    obtain ⟨p,hp,hm⟩ := V.exists_min_image u hne
    have hp' : p ∈ low u := mem_filter.mpr ⟨hp,hm⟩
    by_contra! hn
    apply bad
    refine ⟨p,hp,u,hu,.inl ?_⟩
    intro q hq ne
    apply lt_of_le_of_ne (hm q hq)
    intro e
    apply ne
    exact card_le_one.mp (by omega : (low u).card ≤ 1) q
      (mem_filter.mpr ⟨hq,fun z hz => e ▸ hm z hz⟩) p hp'
  have high (u) (hu : u = f ∨ u = g ∨ u = h) (p) (hp : p ∈ V) :
      ∃ q ∈ V, q ≠ p ∧ u p ≤ u q := by
    by_contra! no
    exact bad ⟨p,hp,u,hu,.inr no⟩
  have fg : Disjoint (low f) (low g) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨pV,fp⟩ := mem_filter.mp hp
    obtain ⟨q,qV,ne,he⟩ := high h (by simp) p pV
    have h1 := fp q qV
    have h2 := (mem_filter.mp hq).2 q qV
    exact ne (inj q p (by linarith only [h1,h2,he,sum p,sum q])
      (by linarith only [h1,h2,he,sum p,sum q]))
  have fh : Disjoint (low f) (low h) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨pV,fp⟩ := mem_filter.mp hp
    obtain ⟨q,qV,ne,he⟩ := high g (by simp) p pV
    have h1 := fp q qV
    have h2 := (mem_filter.mp hq).2 q qV
    exact ne (inj q p (by linarith only [h1,h2,he,sum p,sum q])
      (by linarith only [h1,h2,he,sum p,sum q]))
  have gh : Disjoint (low g) (low h) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨pV,fp⟩ := mem_filter.mp hp
    obtain ⟨q,qV,ne,he⟩ := high f (by simp) p pV
    have h1 := fp q qV
    have h2 := (mem_filter.mp hq).2 q qV
    exact ne (inj q p (by linarith only [h1,h2,he,sum p,sum q])
      (by linarith only [h1,h2,he,sum p,sum q]))
  let U := low f ∪ low g ∪ low h
  have sub : U ⊆ V :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have count : 6 ≤ U.card := by
    unfold U
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨fh,gh⟩),card_union_of_disjoint fg]
    have hm := many f (by simp)
    have hn := many g (by simp)
    have ho := many h (by simp)
    omega
  have one : (V \ U).card ≤ 1 := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨z,hz⟩ : ∃ z, ∀ p ∈ V \ U, p = z := by
    rcases (V \ U).eq_empty_or_nonempty with h|⟨z,hz⟩
    · exact ⟨(0,0),by simp [h]⟩
    exact ⟨z,fun p hp => card_le_one.mp one p hp z hz⟩
  refine ⟨z,?_⟩
  intro a b c ha hb hc hf hg hh
  by_contra! hne'
  have cover (p) (hp : p ∈ V) (hne : z ≠ p) : (p ∈ low f ∨ p ∈ low g) ∨ p ∈ low h := by
    have hu : p ∈ U := by
      by_contra h
      exact hne (hz p (mem_sdiff.mpr ⟨hp,h⟩)).symm
    simpa only [U,mem_union] using hu
  have hna : a ∉ low h := fun h => hh.2.not_ge ((mem_filter.mp h).2 b hb)
  have hnb : b ∉ low f := fun h => hf.2.not_ge ((mem_filter.mp h).2 a ha)
  have hnc : c ∉ low g := fun h => hg.2.not_ge ((mem_filter.mp h).2 a ha)
  have transfer (u : ℕ × ℕ → ℤ) {p q} (hq : q ∈ V) (he : u p = u q)
      (hp : p ∈ low u) : q ∈ low u :=
    mem_filter.mpr ⟨hq,fun z hz => he ▸ (mem_filter.mp hp).2 z hz⟩
  rcases (cover a ha hne'.1).resolve_right hna with af|ag
  · have cf := transfer f hc hf.1 af
    rcases cover b hb hne'.2.1 with (bf|bg)|bh
    · exact hnb bf
    · exact disjoint_left.mp fg af (transfer g ha hg.1.symm bg)
    · exact disjoint_left.mp fh cf (transfer h hc hh.1 bh)
  · have bg := transfer g hb hg.1 ag
    rcases cover c hc hne'.2.2 with (cf|cg)|ch
    · exact disjoint_left.mp fg (transfer f ha hf.1.symm cf) ag
    · exact hnc cg
    · exact disjoint_left.mp gh bg (transfer h hb hh.1.symm ch)
#print axioms triple_center
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
