import IslandCount
import ThreeOff

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

def DenseDefect (X Y : Fin m → ℝ) (g : Pattern m) : Prop :=
  let S := islands X Y
  3 ≤ S.card ∧ S.card ≤ (g.2.2.2.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card ∧
    (∀ i ∈ S, externalRows g S i ≤ 1) ∧
    ∃ T ⊆ S, 3 ≤ T.card ∧ ∀ x ∈ T, 2 ≤ (g.2.2.2.filter fun e =>
      e.1 ∈ T ∧ e.2 ∈ T ∧ (e.1 = x ∨ e.2 = x)).card

theorem LimitTest.dense (Z : LimitTest n X Y g)
    (hm : m+1 = (n+1)*(n+2)/2) (p q r : Fin m)
    (pins : p ∈ g.1 ∧ p ∈ g.2.1 ∧ q ∈ g.1 ∧ q ∈ g.2.2.1 ∧ r ∈ g.2.1 ∧ r ∈ g.2.2.1)
    (ord : ∀ e ∈ g.2.2.2, e.1 < e.2)
    (rank : ∀ S : Finset (Fin m), (∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) →
      2*S.card ≤ rows g S) : DenseDefect X Y g := by
  obtain ⟨u,hu⟩ := Z.noncrystal hm p q r pins
  have hn : (islands X Y).Nonempty := ⟨u,(mem_islands u).mpr hu⟩
  obtain ⟨pb,pl,qb,qr,rl,rr⟩ := pins
  have bound := rank (islands X Y) (by
    intro i hi mem
    obtain ⟨bl,br,lr⟩ := Z.corners i mem
    rcases hi with rfl|rfl|rfl
    · exact bl pb pl
    · exact br qb qr
    · exact lr rl rr)
  have ext := Z.external ord
  have he := internal_count bound ext
  obtain ⟨T,sub,hT,_,deg⟩ := two_core _ _ hn ord he
  exact ⟨three_le _ _ hn ord he,he,ext,T,sub,hT,deg⟩
#print axioms LimitTest.dense

def DefectTest (k m : ℕ) : Prop :=
  6 ≤ k ∧ m = k*(k+1)/2-1 ∧
  ∃ (X Y : Fin m → ℝ) (g : Pattern m) (p q r : Fin m),
    Thin k g ∧ MarkedRadial ((k:ℝ)-1) X Y g ∧ DenseDefect X Y g ∧
    Nonempty (LimitTest ((k:ℝ)-1) X Y g) ∧
    (∀ e ∈ g.2.2.2, e.1 < e.2) ∧
    p ∈ g.1 ∧ p ∈ g.2.1 ∧ q ∈ g.1 ∧ q ∈ g.2.2.1 ∧
    r ∈ g.2.1 ∧ r ∈ g.2.2.1 ∧
    ∀ S : Finset (Fin m), (∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) →
      2*S.card ≤ rows g S

theorem defect_of_failure (h : ¬ OMA.R_wp_erdos_oler_conjecture_R1.H3) :
    ∃ k m : ℕ, DefectTest k m := by
  obtain ⟨k,m,⟨F⟩⟩ := frozen_of_failure h
  let P := F.packing 0
  have hc := F.critical 0
  obtain ⟨p,q,r,hp,hp',hq,hq',hr,hr',_,hcount⟩ := hc.pins
  have hk := hc.large
  have ho : ∀ e ∈ (pattern P).2.2.2, e.1 < e.2 := by
    intro e he
    exact (mem_filter.mp he).2.1
  have pins : p ∈ (pattern P).1 ∧ p ∈ (pattern P).2.1 ∧
      q ∈ (pattern P).1 ∧ q ∈ (pattern P).2.2.1 ∧
      r ∈ (pattern P).2.1 ∧ r ∈ (pattern P).2.2.1 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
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
  have rank : ∀ S : Finset (Fin m), (∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) →
      2*S.card ≤ rows (pattern P) S := by
    intro S hS
    rw [rows_eq]
    exact hcount S hS
  obtain ⟨Z⟩ := F.test
  have hZ : LimitTest (↑(k-1 : ℕ)) F.X F.Y (pattern P) := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    exact Z
  have size : m+1 = (k-1+1)*(k-1+2)/2 := by
    rw [show k-1+1 = k by omega,show k-1+2 = k+1 by omega]
    have hm := hc.size
    have hmul : 2 ≤ k*(k+1) := by nlinarith
    omega
  have dense := hZ.dense size p q r pins ho rank
  obtain ⟨pb,pl,qb,qr,rl,rr⟩ := pins
  exact ⟨k,m,hk,hc.size,F.X,F.Y,pattern P,p,q,r,thin_of_short P (by omega) hc.short,
    F.radial,dense,⟨Z⟩,ho,pb,pl,qb,qr,rl,rr,rank⟩
#print axioms defect_of_failure

theorem reduce_to_defects (h : ∀ k m, ¬ DefectTest k m) :
    OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  by_contra bad
  obtain ⟨k,m,hkm⟩ := defect_of_failure bad
  exact h k m hkm
#print axioms reduce_to_defects
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
