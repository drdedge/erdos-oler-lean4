import ExtremalBridge
import WallDeficit
import VacancyReduction

/-! The two cases use the same denominator. A reflected container
retains the original triangle as well as its chosen frame. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open ErdosOlerCore.Exterior Normalized

structure Critical {m : ℕ} {L : ℝ} (k n : ℕ) (P : Normalized m L) : Prop where
  large : 6 ≤ k
  size : m = k*(k+1)/2-1
  denom : 4 < n
  side : L = (k:ℝ)-1-1/n
  short : L < (k:ℝ)-1
  small : (k:ℝ)-1-L < 1/4
  loss : let δ := (k:ℝ)-1-L
         let b := 1-δ*(2*k+1-δ)/2
         δ ≤ (Real.sqrt 3-1)*b ∧ δ ≤ 2*b^2
  pins : ∃ p q r, P.x p = 0 ∧ P.y p = 0 ∧ P.x q = L ∧ P.y q = 0 ∧
    P.x r = L/2 ∧ P.y r = Real.sqrt 3 * L/2 ∧ Active.Peak L P.x P.y p q r ∧
    ∀ S : Finset (Fin m), (∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) →
      2*S.card ≤ (Active.base S P.y).card + (Active.left S P.x P.y).card +
        (Active.right S L P.x P.y).card + (Active.contacts S P.x P.y).card

def AtScale (k n : ℕ) : Prop :=
  ∀ (m : ℕ) (L : ℝ) (P : Normalized m L), Critical k n P →
    (P.Full k → Assembly (Fin m) (L^2) (3*L)) ∧
    (∀ Q, WallFrame P Q → Q.strip.card + 1 = k →
      Fintype.card Q.Copies + 1 = k^2 → (∀ b, (Q.outsideWall b).strip.card = k) →
      Assembly Q.Copies (2*L^2) (4*L))

theorem side_of_assembly (k : ℕ) (hk : 6 ≤ k)
    (h : ∀ B : ℕ, ∃ n : ℕ, B < n ∧ AtScale k n) : SideBound k := by
  apply side_of_scale full_bound k (by omega)
  intro _ B
  obtain ⟨n,hn,ha⟩ := h (max 4 B)
  have hn4 : 4 < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hr : (4:ℝ) < n := by exact_mod_cast hn4
  refine ⟨n,lt_of_le_of_lt (le_max_right _ _) hn,?_⟩
  intro L
  rintro ⟨x,y,hi,hs,ht,p,q,r,hp,hp',hq,hq',hrx,hry,hpeak⟩
  have hcount := fun S hh => Active.subset_count hpeak (S := S) hh
  have hk4 : 4 ≤ k := by omega
  have kr : (4:ℝ) ≤ k := by exact_mod_cast hk4
  have hsmall : (k:ℝ)-1-L < 1/4 := by
    have hn0 : 0 < (n:ℝ) := by linarith
    have he : 1/(n:ℝ) < 1/4 := (div_lt_iff₀ hn0).mpr (by linarith)
    unfold L
    linarith
  have pos : 0 < L := by linarith
  have lt : L < (k:ℝ)-1 := sub_lt_self _ (by positivity)
  let P : Normalized (k*(k+1)/2-1) L :=
    ⟨x,y,pos,hi,hs,ht,⟨p,hp,hp'⟩,⟨q,hq,hq'⟩,⟨r,hrx,hry⟩⟩
  obtain ⟨tri,rh⟩ := ha _ L P ⟨hk,rfl,hn4,rfl,lt,hsmall,P.deficit_bounds hk4 rfl lt,
    p,q,r,hp,hp',hq,hq',hrx,hry,hpeak,hcount⟩
  rcases P.select_container hk4 rfl lt with hf|⟨Q, frame, hn, hq, hw⟩
  · have hb := (tri hf).bound
    rw [Fintype.card_fin] at hb
    have he := surplus_delta_bound_of_nonneg hk4 pos.le lt (by linarith only [hb])
    exact (not_lt.mpr (by linarith only [hb])) he.2.2.2
  · have hb := (rh Q frame hn hq hw).bound
    have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) hq
    push_cast at hc
    nlinarith only [hb, hc, mul_pos (sub_pos.mpr lt)
      (show 0 < (k : ℝ) + (L+1) by linarith)]

#print axioms side_of_assembly

theorem reduce_to_scales (h : ∀ k : ℕ, 6 ≤ k → ∀ B : ℕ, ∃ n : ℕ, B < n ∧ AtScale k n) :
    OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  intro k hk
  by_cases big : 6 ≤ k
  · exact side_of_assembly k big (h k big)
  exact side_of_scale full_bound k hk (fun h6 => (big h6).elim)
#print axioms reduce_to_scales
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
