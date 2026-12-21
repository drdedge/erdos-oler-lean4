import LimitContacts

/-! A finite necessary test at the exact side length. All positions and
velocities in the test are at the limit. The marked incidence sets may be
strict subsets of the limiting contacts. Counts only use the marked sets. -/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

variable {m k : ℕ}

def rows (g : Pattern m) (S : Finset (Fin m)) : ℕ :=
  (S ∩ g.1).card + (S ∩ g.2.1).card + (S ∩ g.2.2.1).card +
    (g.2.2.2.filter fun e => e.1 ∈ S ∨ e.2 ∈ S).card

theorem rows_eq {L : ℝ} (P : Normalized m L) (S : Finset (Fin m)) :
    rows (pattern P) S =
      (Active.base S P.y).card + (Active.left S P.x P.y).card +
      (Active.right S L P.x P.y).card + (Active.contacts S P.x P.y).card := by
  have e : ((pattern P).2.2.2.filter fun e => e.1 ∈ S ∨ e.2 ∈ S) =
      Active.contacts S P.x P.y := by
    ext z
    simp only [pattern,Active.contacts,mem_filter,mem_univ]
    tauto
  unfold rows
  rw [e]
  simp only [pattern,Active.base,Active.left,Active.right,inter_filter,inter_univ]

/-- The ordered pair convention prevents double-counting a contact.
The two wall labels at each pinned vertex fix its limiting velocity. -/
def StaticTest (k m : ℕ) : Prop :=
  6 ≤ k ∧ m = k*(k+1)/2-1 ∧
  ∃ (X Y : Fin m → ℝ) (g : Pattern m) (p q r : Fin m),
    Nonempty (LimitTest ((k:ℝ)-1) X Y g) ∧
    (∀ e ∈ g.2.2.2, e.1 < e.2) ∧
    p ∈ g.1 ∧ p ∈ g.2.1 ∧ q ∈ g.1 ∧ q ∈ g.2.2.1 ∧
    r ∈ g.2.1 ∧ r ∈ g.2.2.1 ∧
    ∀ S : Finset (Fin m), (∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) →
      2*S.card ≤ rows g S

theorem static_of_failure (h : ¬ OMA.R_wp_erdos_oler_conjecture_R1.H3) :
    ∃ k m : ℕ, StaticTest k m := by
  obtain ⟨k,m,⟨F⟩⟩ := frozen_of_failure h
  let P := F.packing 0
  have hc := F.critical 0
  obtain ⟨p,q,r,hp,hp',hq,hq',hr,hr',_,hcount⟩ := hc.pins
  refine ⟨k,m,hc.large,hc.size,F.X,F.Y,pattern P,p,q,r,F.test,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e he
    exact (mem_filter.mp he).2.1
  · exact mem_filter.mpr ⟨mem_univ _,hp'⟩
  · exact mem_filter.mpr ⟨mem_univ _,by simp only [P,hp,hp',mul_zero]⟩
  · exact mem_filter.mpr ⟨mem_univ _,hq'⟩
  · apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [P,hq,hq',sub_self,mul_zero]
  · apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [P,hr,hr']
    ring
  · apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [P,hr,hr']
    ring
  · intro S hS
    rw [rows_eq]
    exact hcount S hS
#print axioms static_of_failure

theorem reduce_to_static (h : ∀ k m, ¬ StaticTest k m) :
    OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  by_contra bad
  obtain ⟨k,m,hkm⟩ := static_of_failure bad
  exact h k m hkm
#print axioms reduce_to_static
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
