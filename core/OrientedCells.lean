import CellCenter
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

theorem oriented_center {V : Finset (ℕ × ℕ)} {A : Finset (ℕ × ℕ × Bool)}
    (hv : V.card ≤ 7) (ha : ∀ t ∈ A, cell t.1 t.2.1 t.2.2 ⊆ V)
    (hc : 6 ≤ A.card) (up : Bool) :
    ∃ p, ∀ i j, (i,j,up) ∈ A → p ∈ cell i j up := by
  have no (p) (hp : p ∈ V) :
      ¬(tip V p Prod.fst ∨ tip V p Prod.snd ∨ tip V p (fun z => z.1+z.2)) := by
    intro ht
    have hu := tip_unique ha ht
    let B := A.filter fun t => p ∉ cell t.1 t.2.1 t.2.2
    have hs : (A.filter fun t => p ∈ cell t.1 t.2.1 t.2.2).card + B.card = A.card :=
      card_filter_add_card_filter_not _
    have hb : ∀ t ∈ B, cell t.1 t.2.1 t.2.2 ⊆ V.erase p := by
      intro t h x hx
      obtain ⟨ht,hn⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hx),ha t ht hx⟩
    have hc' := card_erase_add_one hp
    have h := small_cells (V := V.erase p) (by omega) hb (card_pos.mp (by omega))
    omega
  cases up
  · obtain ⟨z,hz⟩ := triple_center hv (fun z => -(z.1:ℤ)) (fun z => -(z.2:ℤ))
      (fun z => ((z.1+z.2:ℕ):ℤ)) (by intro; omega)
      (by intro p q h k; exact Prod.ext (by omega) (by omega)) (by
        rintro ⟨p,hp,u,hu,ht⟩
        apply no p hp
        rcases hu with rfl|rfl|rfl
        · exact Or.inl (by simpa [tip] using ht.symm)
        · exact Or.inr (Or.inl (by simpa [tip] using ht.symm))
        · exact Or.inr (Or.inr (by simpa only [tip, Int.ofNat_lt] using ht)))
    refine ⟨z,?_⟩
    intro i j hij
    have sub := ha _ hij
    have e := hz
      (a := (i+1,j+1)) (b := (i,j+1)) (c := (i+1,j))
      (sub (by simp [cell])) (sub (by simp [cell])) (sub (by simp [cell]))
      (by simp) (by simp) (by simp; omega)
    rcases e with rfl|rfl|rfl <;> simp [cell]
  · obtain ⟨z,hz⟩ := triple_center hv (fun z => (z.1:ℤ)) (fun z => (z.2:ℤ))
      (fun z => -((z.1+z.2:ℕ):ℤ)) (by intro; omega)
      (by intro p q h k; exact Prod.ext (by omega) (by omega)) (by
        rintro ⟨p,hp,u,hu,ht⟩
        apply no p hp
        rcases hu with rfl|rfl|rfl
        · exact Or.inl (by simpa [tip] using ht)
        · exact Or.inr (Or.inl (by simpa [tip] using ht))
        · exact Or.inr (Or.inr (by simpa only [tip, neg_lt_neg_iff, Int.ofNat_lt] using ht.symm)))
    refine ⟨z,?_⟩
    intro i j hij
    have sub := ha _ hij
    have e := hz
      (a := (i,j)) (b := (i+1,j)) (c := (i,j+1))
      (sub (by simp [cell])) (sub (by simp [cell])) (sub (by simp [cell]))
      (by simp) (by simp) (by simp; omega)
    rcases e with rfl|rfl|rfl <;> simp [cell]
#print axioms oriented_center
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
