import Mathlib

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

def grid (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n+1)).biUnion fun i => (range (n+1-i)).image fun j => (i,j)

theorem grid_mem (n i j : ℕ) : (i,j) ∈ grid n ↔ i+j ≤ n := by
  simp [grid]
  omega

theorem grid_card (n : ℕ) : (grid n).card = (n+1)*(n+2)/2 := by
  unfold grid
  rw [card_biUnion]
  · simp_rw [card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2),card_range]
    rw [← sum_range_reflect]
    simp only [show ∀ i : ℕ, n+1-(n+1-1-i) = min i n + 1 from by intro i; omega]
    have e : ∑ i ∈ range (n+1), (min i n + 1) = ∑ i ∈ range (n+1), (i+1) :=
      sum_congr rfl fun i hi => by rw [min_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [e,sum_add_distrib,Finset.sum_range_id]
    simp
    have : (n+1)*(n+2) = (n+1)*n + 2*(n+1) := by ring
    omega
  · intro i _ j _ h
    rw [Function.onFun,disjoint_left]
    rintro x h1 h2
    obtain ⟨a,_,rfl⟩ := mem_image.mp h1
    obtain ⟨b,_,e⟩ := mem_image.mp h2
    exact h (Prod.mk.inj e).1.symm
#print axioms grid_card
#print axioms grid_mem

/-- Choose one site per label. Distinct labels cannot choose the same
site, so exactly one site remains. The value of f off the occupied sites
is arbitrary. The argument does not assume that each label has a unique
possible site. -/
theorem one_vacancy {m n : ℕ} (hm : m+1 = (n+1)*(n+2)/2) (u₀ : Fin m)
    (P : Fin m → ℕ → ℕ → Prop)
    (located : ∀ u, ∃ i j, i+j ≤ n ∧ P u i j)
    (unique : ∀ u v i j, P u i j → P v i j → u = v) :
    ∃ h k : ℕ, h+k ≤ n ∧ ∃ f : ℕ → ℕ → Fin m,
      (∀ i j, i+j ≤ n → (i,j) ≠ (h,k) → P (f i j) i j) ∧
      (∀ u, ∃ i j, i+j ≤ n ∧ (i,j) ≠ (h,k) ∧ f i j = u) := by
  classical
  choose I J hP using located
  let z : Fin m → ℕ × ℕ := fun u => (I u,J u)
  have hz : Function.Injective z := by
    intro u v he
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (I u,J u) = (I v,J v) from he)
    exact unique u v (I v) (J v) (e₁ ▸ e₂ ▸ (hP u).2) (hP v).2
  have sub : univ.image z ⊆ grid n := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    exact (grid_mem n _ _).mpr (hP u).1
  have hc : (grid n \ univ.image z).card = 1 := by
    rw [card_sdiff_of_subset sub,grid_card,card_image_of_injective _ hz,card_univ,
      Fintype.card_fin,← hm]
    omega
  obtain ⟨⟨h,k⟩,he⟩ := card_eq_one.mp hc
  have hk : (h,k) ∈ grid n \ univ.image z := by rw [he]; exact mem_singleton_self _
  obtain ⟨hk',hno⟩ := mem_sdiff.mp hk
  let f := fun i j => if e : ∃ u, z u = (i,j) then e.choose else u₀
  have fe (u : Fin m) : f (I u) (J u) = u := by
    have e : ∃ v, z v = (I u,J u) := ⟨u,rfl⟩
    unfold f
    rw [dite_eq_left e]
    exact hz e.choose_spec
  refine ⟨h,k,(grid_mem n h k).mp hk',f,?_,?_⟩
  · intro i j hij hne
    have hi : (i,j) ∈ univ.image z := by
      by_contra hni
      have ht := mem_sdiff.mpr ⟨(grid_mem n i j).mpr hij,hni⟩
      rw [he] at ht
      exact hne (mem_singleton.mp ht)
    obtain ⟨u,_,hu⟩ := mem_image.mp hi
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (I u,J u) = (i,j) from hu)
    rw [fe]
    exact (hP u).2
  · intro u
    refine ⟨I u,J u,(hP u).1,?_,fe u⟩
    exact fun e => hno (mem_image.mpr ⟨u,mem_univ u,e⟩)
#print axioms one_vacancy

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
