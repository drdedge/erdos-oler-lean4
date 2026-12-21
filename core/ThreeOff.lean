import Mathlib

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

theorem three_le {m : ℕ} (S : Finset (Fin m)) (E : Finset (Fin m × Fin m))
    (hn : S.Nonempty) (ord : ∀ e ∈ E, e.1 < e.2)
    (h : S.card ≤ (E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card) : 3 ≤ S.card := by
  have h2 : 1 < S.card := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hn) h)
    obtain ⟨he, hx, hy⟩ := Finset.mem_filter.mp he
    exact Finset.one_lt_card.mpr ⟨_, hx, _, hy, (ord e he).ne⟩
  by_contra! h3
  obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
  obtain ⟨⟨a,b⟩,he,⟨c,d⟩,hf,hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le h2 h)
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he hf
  have hab : a < b := ord _ he.1
  have hcd : c < d := ord _ hf.1
  grind

#print axioms three_le

theorem two_core {m : ℕ} (S : Finset (Fin m)) (E : Finset (Fin m × Fin m))
    (hn : S.Nonempty) (ord : ∀ e ∈ E, e.1 < e.2)
    (h : S.card ≤ (E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card) :
    ∃ T ⊆ S, 3 ≤ T.card ∧ T.card ≤ (E.filter fun e => e.1 ∈ T ∧ e.2 ∈ T).card ∧
      ∀ x ∈ T, 2 ≤ (E.filter fun e =>
        e.1 ∈ T ∧ e.2 ∈ T ∧ (e.1 = x ∨ e.2 = x)).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h3 := three_le S E hn ord h
    by_cases deg : ∀ x ∈ S, 2 ≤ (E.filter fun e =>
        e.1 ∈ S ∧ e.2 ∈ S ∧ (e.1 = x ∨ e.2 = x)).card
    · exact ⟨S, Finset.Subset.refl _, h3, h, deg⟩
    push Not at deg
    obtain ⟨x,hx,hd⟩ := deg
    have size := Finset.card_erase_of_mem hx
    have pos : (S.erase x).Nonempty := Finset.card_pos.mp (by omega)
    have bound : (S.erase x).card ≤ (E.filter fun e =>
        e.1 ∈ S.erase x ∧ e.2 ∈ S.erase x).card := by
      have cover : (E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) ⊆
          (E.filter fun e => e.1 ∈ S.erase x ∧ e.2 ∈ S.erase x) ∪
          (E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S ∧ (e.1 = x ∨ e.2 = x)) := by
        intro e he
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at *
        grind
      have key := (h.trans (Finset.card_le_card cover)).trans (Finset.card_union_le _ _)
      omega
    obtain ⟨T,hT,hrest⟩ := ih _ (Finset.erase_ssubset hx) pos bound
    exact ⟨T, hT.trans (Finset.erase_subset _ _),hrest⟩

#print axioms two_core
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
