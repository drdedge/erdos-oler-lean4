import Mixed

/-!
## Counting occupied seams by endpoint resources

Choose a label for each end of each occupied seam. Two ends with the same
label must share either their occupied triangle or their opposite vertex.
If the two labels on each seam have the same color, peeling the seam at
a private label leaves its color represented by the other end. Thus one
label per color survives, even when the label set contains unused labels.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

theorem mixed_count {A : Finset Face}
    (x y f g : Face → ℝ)
    (h : ∀ t ∈ A, FacePosition (x t) (y t) t.1 t.2.1 t.2.2 (f t) (g t))
    (sep : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → 1 ≤ (x t-x u)^2+(y t-y u)^2)
    {α β : Type} [DecidableEq α] [DecidableEq β]
    (label : Seam → Bool → α) (tint : α → β)
    {B : Finset Seam} (sub : B ⊆ bridges A)
    (coincide : ∀ e ∈ B, ∀ b, ∀ r ∈ B, ∀ c, label e b = label r c →
      (slot (e,b)).1 = (slot (r,c)).1 ∨
      apex (slot (e,b)).1 e.2 = apex (slot (r,c)).1 r.2)
    (mono : ∀ e ∈ B, tint (label e true) = tint (label e false))
    (V : Finset α) (inc : ∀ e ∈ B, ∀ b, label e b ∈ V) :
    B.card + (V.image tint).card ≤ V.card := by
  induction B using Finset.strongInductionOn generalizing V with
  | _ B ih =>
    by_cases ne : B.Nonempty
    · obtain ⟨e,he,b,priv⟩ := mixed_leaf x y f g h sep sub ne
      let w := label e b
      have hw : w ∈ V := inc e he b
      have other : label e (!b) ≠ w := by
        intro eq
        have bad := priv e he (!b) (coincide e he b e he (!b) eq.symm)
        cases b <;> simp at bad
      have same : V.image tint ⊆ (V.erase w).image tint := by
        intro p hp
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
        by_cases eq : a = w
        · subst a
          refine mem_image.mpr ⟨label e (!b),mem_erase.mpr ⟨other,inc e he _⟩,?_⟩
          dsimp [w]
          cases b
          · exact mono e he
          · exact (mono e he).symm
        · exact mem_image_of_mem tint (mem_erase.mpr ⟨eq,ha⟩)
      have rest : ∀ r ∈ B.erase e, ∀ c, label r c ∈ V.erase w := by
        intro r hr c
        obtain ⟨nr,mr⟩ := mem_erase.mp hr
        refine mem_erase.mpr ⟨?_,inc r mr c⟩
        intro eq
        exact nr (congrArg Prod.fst (priv r mr c (coincide e he b r mr c eq.symm))).symm
      have le := ih (B.erase e) (erase_ssubset he) ((erase_subset e B).trans sub)
        (fun r hr c s hs => coincide r (mem_of_mem_erase hr) c s (mem_of_mem_erase hs))
        (fun r hr => mono r (mem_of_mem_erase hr)) (V.erase w) rest
      rw [card_erase_of_mem he,card_erase_of_mem hw] at le
      have := card_le_card same
      have := card_pos.mpr (show V.Nonempty from ⟨w,hw⟩)
      omega
    · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,zero_add]
      exact card_image_le
#print axioms mixed_count

def apexColor (p : ℕ × ℕ) := (p.1 + 2*p.2) % 3

def seamTip (e : Seam) (b : Bool) := apex (slot (e,b)).1 e.2

theorem tip_color {A : Finset Face} {e : Seam} (he : e ∈ bridges A) :
    apexColor (seamTip e true) = apexColor (seamTip e false) := by
  rcases e with ⟨⟨t,u⟩,j⟩
  obtain ⟨_,ht,hu,h1,h2⟩ := mem_filter.mp he
  change t.2.2 = true at ht
  change u.2.2 = false at hu
  fin_cases j <;> norm_num [apexColor,seamTip,apex,slot,ht,hu] at h1 h2 ⊢ <;> omega
#print axioms tip_color

theorem tip_inc {A : Finset Face} {V : Finset (ℕ × ℕ)}
    (ha : ∀ t ∈ A, cornersOf t ⊆ V) {e : Seam} (he : e ∈ bridges A) (b : Bool) :
    seamTip e b ∈ V := by
  have aux (t : Face) (j : Fin 3) : apex t j ∈ cornersOf t := by
    rcases t with ⟨i,k,o⟩
    cases o <;> fin_cases j <;> simp [apex,cornersOf,cell]
  obtain ⟨a,d⟩ := mem_product.mp (mem_product.mp (mem_filter.mp he).1).1
  exact ha (slot (e,b)).1 (by cases b; exact d; exact a) (aux _ _)
#print axioms tip_inc

theorem apex_count {A : Finset Face}
    (x y f g : Face → ℝ)
    (h : ∀ t ∈ A, FacePosition (x t) (y t) t.1 t.2.1 t.2.2 (f t) (g t))
    (sep : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → 1 ≤ (x t-x u)^2+(y t-y u)^2)
    {B : Finset Seam} (sub : B ⊆ bridges A)
    (V : Finset (ℕ × ℕ)) (inc : ∀ e ∈ B, ∀ b, seamTip e b ∈ V) :
    B.card + (V.image apexColor).card ≤ V.card :=
  mixed_count x y f g h sep seamTip apexColor sub (fun _ _ _ _ _ _ eq => .inr eq)
    (fun _ he => tip_color (sub he)) V inc
#print axioms apex_count

theorem corner_colors {V : Finset (ℕ × ℕ)} {t : Face} (ht : cornersOf t ⊆ V) :
    3 ≤ (V.image apexColor).card := by
  have inj : Function.Injective (fun j : Fin 3 => apexColor (apex t j)) := by
    rcases t with ⟨i,k,o⟩
    intro j l eq
    cases o <;> fin_cases j <;> fin_cases l <;> first | rfl | norm_num [apexColor,apex] at eq; omega
  have subset : (univ.image fun j : Fin 3 => apexColor (apex t j)) ⊆ V.image apexColor := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    apply mem_image_of_mem apexColor
    apply ht
    rcases t with ⟨i,k,o⟩
    cases o <;> fin_cases j <;> simp [apex,cornersOf,cell]
  have le := card_le_card subset
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at le
  exact le
#print axioms corner_colors

theorem vacancy_three {A : Finset Face}
    (x y f g : Face → ℝ)
    (h : ∀ t ∈ A, FacePosition (x t) (y t) t.1 t.2.1 t.2.2 (f t) (g t))
    (sep : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → 1 ≤ (x t-x u)^2+(y t-y u)^2)
    {V : Finset (ℕ × ℕ)} (inc : ∀ t ∈ A, cornersOf t ⊆ V) (ne : A.Nonempty) :
    (bridges A).card + 3 ≤ V.card := by
  have le := apex_count x y f g h sep (Finset.Subset.refl (bridges A)) V
    (fun _ he => tip_inc inc he)
  obtain ⟨t,ht⟩ := ne
  have := corner_colors (inc t ht)
  omega
#print axioms vacancy_three
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
