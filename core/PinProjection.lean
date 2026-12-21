import CleanResidue

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

variable {D : ℕ} [NeZero D]

theorem projection_clean (B : Finset (ZMod D)) (a b : ℕ → ℕ → ℝ)
    (hs : 4 * B.card < D)
    (hr : ∀ t : ZMod D, t ∉ B → ∀ i j : ℕ, i+j ≤ D →
      ((i=t.val ∨ i=D-t.val) → -a i j-b i j = 2*a 0 t.val) ∧
      ((j=t.val ∨ j=D-t.val) → 2*a i j = 2*a 0 t.val) ∧
      ((i+j=t.val ∨ i+j=D-t.val) → -a i j+b i j = 2*a 0 t.val))
    (i j : ℕ) (h : i+j ≤ D) (hout : ((i : ZMod D) ∉ B ∧ (j : ZMod D) ∉ B) ∨
      ((i : ZMod D) ∉ B ∧ ((i+j:ℕ) : ZMod D) ∉ B) ∨
      ((j : ZMod D) ∉ B ∧ ((i+j:ℕ) : ZMod D) ∉ B)) :
    a i j = 0 ∧ b i j = 0 := by
  let q := fun t : ZMod D => 2*a 0 t.val
  have triple (x y : ZMod D) (hx : x ∉ B) (hy : y ∉ B) (hz : x+y ∉ B) :
      q (x+y) = -q x - q y := by
    have aux (u v : ℕ) (huv : u+v ≤ D) (hu : u=x.val ∨ u=D-x.val)
        (hv : v=y.val ∨ v=D-y.val) (hw : u+v=(x+y).val ∨ u+v=D-(x+y).val) :
        q (x+y) = -q x - q y := by
      unfold q
      linarith only [(hr x hx u v huv).1 hu, (hr y hy u v huv).2.1 hv,
        (hr (x+y) hz u v huv).2.2 hw]
    rcases lt_or_ge (x.val+y.val) D with lt|ge
    · exact aux _ _ lt.le (.inl rfl) (.inl rfl) (.inl (ZMod.val_add_of_lt lt).symm)
    · have := ZMod.val_add_val_of_le ge
      have h₁ := x.val_lt
      have h₂ := y.val_lt
      exact aux (D-x.val) (D-y.val) (by omega) (.inr rfl) (.inr rfl) (.inr (by omega))
  have zero := clean_zero B q (by rwa [ZMod.card]) triple
  have aux (k : ℕ) (hk : k ≤ D) :
      k = (k : ZMod D).val ∨ k = D - (k : ZMod D).val := by
    rw [ZMod.val_natCast]
    rcases hk.eq_or_lt with rfl|lt
    · simp
    · exact .inl (Nat.mod_eq_of_lt lt).symm
  have hi (h' : (i : ZMod D) ∉ B) : -a i j-b i j = 0 :=
    ((hr i h' i j h).1 (aux i (by omega))).trans (zero _ h')
  have hj (h' : (j : ZMod D) ∉ B) : 2*a i j = 0 :=
    ((hr j h' i j h).2.1 (aux j (by omega))).trans (zero _ h')
  have hk (h' : ((i+j : ℕ) : ZMod D) ∉ B) : -a i j+b i j = 0 :=
    ((hr _ h' i j h).2.2 (aux _ h)).trans (zero _ h')
  rcases hout with ⟨p,r⟩ | ⟨p,r⟩ | ⟨p,r⟩
  · constructor <;> linarith only [hi p,hj r]
  · constructor <;> linarith only [hi p,hk r]
  · constructor <;> linarith only [hj p,hk r]
#print axioms projection_clean

theorem projection_pin (B : Finset (ZMod D)) (a b : ℕ → ℕ → ℝ)
    (hs : 4 * B.card < D)
    (hr : ∀ t : ZMod D, t ∉ B → ∀ i j : ℕ, i+j ≤ D →
      ((i=t.val ∨ i=D-t.val) → -a i j-b i j = 2*a 0 t.val) ∧
      ((j=t.val ∨ j=D-t.val) → 2*a i j = 2*a 0 t.val) ∧
      ((i+j=t.val ∨ i+j=D-t.val) → -a i j+b i j = 2*a 0 t.val))
    (i j : ℕ) (h : i+j ≤ D) (hout : (i,j) ∉ exceptionalSites B) :
    a i j = 0 ∧ b i j = 0 := by
  exact projection_clean B a b hs hr i j h (exceptionalSites_out B i j h hout)
#print axioms projection_pin
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
