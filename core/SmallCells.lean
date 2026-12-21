import CellExtrema
import Tip
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

theorem cell_tip {V : Finset (ℕ × ℕ)} (hv : V.card ≤ 6)
    {i j : ℕ} {up : Bool} (ha : cell i j up ⊆ V) :
    ∃ p ∈ V, tip V p Prod.fst ∨ tip V p Prod.snd ∨ tip V p (fun z => z.1+z.2) := by
  cases up
  · obtain ⟨p,hp,u,hu,ht⟩ := triple_tip hv (fun z => -(z.1:ℤ)) (fun z => -(z.2:ℤ))
      (fun z => ((z.1+z.2:ℕ):ℤ)) (by intro; omega)
      (by intro p q h k; exact Prod.ext (by omega) (by omega))
      (a := (i+1,j+1)) (b := (i,j+1)) (c := (i+1,j))
      (ha (by simp [cell])) (ha (by simp [cell])) (ha (by simp [cell]))
      (by simp) (by simp) (by simp; omega)
    refine ⟨p,hp,?_⟩
    rcases hu with rfl|rfl|rfl
    · exact Or.inl (by simpa [tip] using ht.symm)
    · exact Or.inr (Or.inl (by simpa [tip] using ht.symm))
    · exact Or.inr (Or.inr (by simpa only [tip, Int.ofNat_lt] using ht))
  · obtain ⟨p,hp,u,hu,ht⟩ := triple_tip hv (fun z => (z.1:ℤ)) (fun z => (z.2:ℤ))
      (fun z => -((z.1+z.2:ℕ):ℤ)) (by intro; omega)
      (by intro p q h k; exact Prod.ext (by omega) (by omega))
      (a := (i,j)) (b := (i+1,j)) (c := (i,j+1))
      (ha (by simp [cell])) (ha (by simp [cell])) (ha (by simp [cell]))
      (by simp) (by simp) (by simp; omega)
    refine ⟨p,hp,?_⟩
    rcases hu with rfl|rfl|rfl
    · exact Or.inl (by simpa [tip] using ht)
    · exact Or.inr (Or.inl (by simpa [tip] using ht))
    · exact Or.inr (Or.inr (by simpa only [tip, neg_lt_neg_iff, Int.ofNat_lt] using ht.symm))
#print axioms cell_tip

/-- Six or fewer sites supporting any elementary cells leave a gap of
at least two between the site count and the cell count. -/
theorem small_cells {V : Finset (ℕ × ℕ)} {A : Finset (ℕ × ℕ × Bool)}
    (hv : V.card ≤ 6) (ha : ∀ t ∈ A, cell t.1 t.2.1 t.2.2 ⊆ V)
    (hne : A.Nonempty) : A.card+2 ≤ V.card := by
  induction V using Finset.strongInductionOn generalizing A with
  | _ V ih =>
    obtain ⟨⟨i,j,b⟩,hij⟩ := hne
    have hc : cell i j b ⊆ V := ha _ hij
    obtain ⟨p,hp,ht⟩ := cell_tip hv hc
    have hu := tip_unique ha ht
    let B := A.filter fun t => p ∉ cell t.1 t.2.1 t.2.2
    have hs : (A.filter fun t => p ∈ cell t.1 t.2.1 t.2.2).card + B.card = A.card :=
      card_filter_add_card_filter_not _
    rcases B.eq_empty_or_nonempty with he|he
    · have h3 : (cell i j b).card = 3 := by cases b <;> simp [cell]
      have hv3 := card_le_card hc
      rw [he,card_empty] at hs
      omega
    · have hb : ∀ t ∈ B, cell t.1 t.2.1 t.2.2 ⊆ V.erase p := by
        intro t h x hx
        obtain ⟨ht,hn⟩ := mem_filter.mp h
        exact mem_erase.mpr ⟨fun e => hn (e ▸ hx),ha t ht hx⟩
      have hc' := card_erase_add_one hp
      have h := ih (V.erase p) (erase_ssubset hp) (by omega) hb he
      omega
#print axioms small_cells
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
