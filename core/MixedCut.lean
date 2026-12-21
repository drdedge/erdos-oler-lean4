import MixedCount

/-!
## One-sided counts and the vacancy core

For any collection of seams, use the face at one end and the opposite
lattice vertex at the other. Either orientation gives a strict inequality.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

theorem one_sided_count {A : Finset Face}
    (x y f g : Face → ℝ)
    (h : ∀ t ∈ A, FacePosition (x t) (y t) t.1 t.2.1 t.2.2 (f t) (g t))
    (sep : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → 1 ≤ (x t-x u)^2+(y t-y u)^2)
    {B : Finset Seam} (sub : B ⊆ bridges A) (ne : B.Nonempty)
    (side : Seam → Bool) :
    B.card < (B.image fun e => seamTip e (side e)).card +
      (B.image fun e => (slot (e,!(side e))).1).card := by
  let P := B.image fun e => seamTip e (side e)
  let F := B.image fun e => (slot (e,!(side e))).1
  let label (e : Seam) (b : Bool) : (ℕ × ℕ) ⊕ Face :=
    if b = side e then .inl (seamTip e b) else .inr (slot (e,b)).1
  have inc (e) (he : e ∈ B) (b) : label e b ∈ P.disjSum F := by
    unfold label
    split
    · rename_i eq
      subst b
      simp [P,show ∃ r ∈ B, seamTip r (side r) = seamTip e (side e) from ⟨e,he,rfl⟩]
    · rename_i eq
      have ex : b = !(side e) := by cases b <;> cases hs : side e <;> simp_all only [Bool.not_true,
        Bool.not_false, Bool.false_eq_true, not_true_eq_false, not_false_eq_true]
      rw [ex]
      simp [F,show ∃ r ∈ B, (slot (r,!(side r))).1 = (slot (e,!(side e))).1 from ⟨e,he,rfl⟩]
  have le := mixed_count x y f g h sep label (fun _ => ()) sub (by
    intro e _ b r _ c eq
    unfold label at eq
    split at eq <;> split at eq
    · exact .inr (Sum.inl.inj eq)
    · contradiction
    · contradiction
    · exact .inl (Sum.inr.inj eq)) (fun _ _ => rfl) (P.disjSum F) inc
  obtain ⟨e,he⟩ := ne
  have pos := card_pos.mpr ((show (P.disjSum F).Nonempty from ⟨_,inc e he true⟩).image
    (fun _ => ()))
  rw [card_disjSum] at le
  change B.card < P.card + F.card
  omega
#print axioms one_sided_count

variable {m n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

theorem LimitTest.bridge_core (Z : LimitTest n X Y g)
    (hm : m+1 = (n+1)*(n+2)/2) (hn : (islands X Y).Nonempty) :
    ∃ W ⊆ vacancies n X Y, ∃ A : Finset Face,
      8 ≤ W.card ∧ W.card ≤ A.card + 1 ∧ A.card ≤ (islands X Y).card ∧
      (∀ t ∈ A, cornersOf t ⊆ W) ∧
      (∀ p ∈ W, 2 ≤ (A.filter fun t => p ∈ cornersOf t).card ∧
        (A.filter fun t => p ∈ cornersOf t).card ≤ 5) ∧
      (bridges A).card + 3 ≤ W.card ∧ (bridges A).card + 2 ≤ A.card ∧
      ∀ B ⊆ bridges A, B.Nonempty → ∀ side : Seam → Bool,
        B.card < (B.image fun e => seamTip e (side e)).card +
          (B.image fun e => (slot (e,!(side e))).1).card := by
  obtain ⟨W,hw,A,large,count,size,inc,cap,⟨owner,f,b,inj,pos⟩,_⟩ := Z.forest_core hm hn
  have ne : A.Nonempty := card_pos.mp (by omega)
  have sep : ∀ t ∈ A, ∀ u ∈ A, t ≠ u →
      1 ≤ (X (owner t)-X (owner u))^2+(Y (owner t)-Y (owner u))^2 :=
    fun _ ht _ hu hne => Z.sep _ _ (fun eq => hne (inj ht hu eq))
  have vd := vacancy_three (X ∘ owner) (Y ∘ owner) f b (fun t ht => (pos t ht).2) sep inc ne
  refine ⟨W,hw,A,large,count,size,inc,cap,vd,by omega,?_⟩
  exact fun _ sub nb => one_sided_count (X ∘ owner) (Y ∘ owner) f b
    (fun t ht => (pos t ht).2) sep sub nb
#print axioms LimitTest.bridge_core
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
