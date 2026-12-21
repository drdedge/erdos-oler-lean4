import Cells

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

/-- A sole minimum or sole maximum along a lattice coordinate. -/
def tip (V : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (f : (ℕ × ℕ) → ℕ) : Prop :=
  (∀ q ∈ V, q ≠ p → f p < f q) ∨ (∀ q ∈ V, q ≠ p → f q < f p)

/-- A strict coordinate extremum can occur in at most one elementary triangle. -/
theorem tip_unique {V : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {A : Finset (ℕ × ℕ × Bool)}
    (ha : ∀ t ∈ A, cell t.1 t.2.1 t.2.2 ⊆ V)
    (ht : tip V p Prod.fst ∨ tip V p Prod.snd ∨ tip V p (fun z => z.1 + z.2)) :
    (A.filter fun t => p ∈ cell t.1 t.2.1 t.2.2).card ≤ 1 := by
  rcases p with ⟨x,y⟩
  let B := A.filter fun t => (x,y) ∈ cell t.1 t.2.1 t.2.2
  suffices h : ∃ t, ∀ u ∈ B, u = t by
    obtain ⟨t, ht⟩ := h
    exact card_le_one.mpr fun a ha b hb => (ht a ha).trans (ht b hb).symm
  have verts (i j : ℕ) (b : Bool) (hu : (i,j,b) ∈ B) :
      (i+1,j) ∈ V ∧ (i,j+1) ∈ V ∧
      (if b then (i,j) else (i+1,j+1)) ∈ V ∧
      (x,y) ∈ cell i j b := by
    obtain ⟨hA, hp⟩ := mem_filter.mp hu
    have hs : cell i j b ⊆ V := ha _ hA
    exact ⟨hs (by cases b <;> simp [cell]), hs (by cases b <;> simp [cell]),
      hs (by cases b <;> simp [cell]), hp⟩
  rcases ht with (h|h)|(h|h)|(h|h)
  · refine ⟨(x,y-1,false), ?_⟩
    rintro ⟨i,j,b⟩ hu
    obtain ⟨ha,hb,hc,hp⟩ := verts i j b hu
    have a := h _ ha
    have b' := h _ hb
    have c := h _ hc
    cases b <;> simp [cell] at a b' c hp ⊢ <;> omega
  · refine ⟨(x-1,y,true), ?_⟩
    rintro ⟨i,j,b⟩ hu
    obtain ⟨ha,hb,hc,hp⟩ := verts i j b hu
    have a := h _ ha
    have b' := h _ hb
    have c := h _ hc
    cases b <;> simp [cell] at a b' c hp ⊢ <;> omega
  · refine ⟨(x-1,y,false), ?_⟩
    rintro ⟨i,j,b⟩ hu
    obtain ⟨ha,hb,hc,hp⟩ := verts i j b hu
    have a := h _ ha
    have b' := h _ hb
    have c := h _ hc
    cases b <;> simp [cell] at a b' c hp ⊢ <;> omega
  · refine ⟨(x,y-1,true), ?_⟩
    rintro ⟨i,j,b⟩ hu
    obtain ⟨ha,hb,hc,hp⟩ := verts i j b hu
    have a := h _ ha
    have b' := h _ hb
    have c := h _ hc
    cases b <;> simp [cell] at a b' c hp ⊢ <;> omega
  · refine ⟨(x,y,true), ?_⟩
    rintro ⟨i,j,b⟩ hu
    obtain ⟨ha,hb,hc,hp⟩ := verts i j b hu
    have a := h _ ha
    have b' := h _ hb
    have c := h _ hc
    cases b <;> simp [cell] at a b' c hp ⊢ <;> omega
  · refine ⟨(x-1,y-1,false), ?_⟩
    rintro ⟨i,j,b⟩ hu
    obtain ⟨ha,hb,hc,hp⟩ := verts i j b hu
    have a := h _ ha
    have b' := h _ hb
    have c := h _ hc
    cases b <;> simp [cell] at a b' c hp ⊢ <;> omega
#print axioms tip_unique
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
