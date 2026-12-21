import Cells

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

/- Shifting the indices up by one avoids truncated subtraction on the axes. -/
set_option maxHeartbeats 800000 in
theorem incident_six {A : Finset (ℕ × ℕ × Bool)} (hc : 6 ≤ A.card)
    (P Q : ℕ × ℕ) (hu : ∀ i j, (i,j,true) ∈ A → P ∈ cell i j true)
    (hd : ∀ i j, (i,j,false) ∈ A → Q ∈ cell i j false) :
    ∃ x y u v : ℕ, P = (x+1,y+1) ∧ Q = (u+1,v+1) ∧
      (x+1,y+1,true) ∈ A ∧ (x,y+1,true) ∈ A ∧ (x+1,y,true) ∈ A ∧
      (u,v,false) ∈ A ∧ (u+1,v,false) ∈ A ∧ (u,v+1,false) ∈ A := by
  rcases P with ⟨a,b⟩
  rcases Q with ⟨c,d⟩
  let sh : ℕ × ℕ × Bool → ℕ × ℕ × Bool := fun t => (t.1+1,t.2.1+1,t.2.2)
  let S : Finset (ℕ × ℕ × Bool) :=
    {(a+1,b+1,true),(a,b+1,true),(a+1,b,true),(c,d,false),(c+1,d,false),(c,d+1,false)}
  have hi : Function.Injective sh := by
    rintro ⟨i,j,t⟩ ⟨k,l,r⟩
    simp [sh]
  have he : A.image sh = S := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨⟨i,j,t⟩,ht,rfl⟩ := mem_image.mp hz
      cases t
      · have hh := hd i j ht
        simp [cell] at hh
        simp [sh,S]
        omega
      · have hh := hu i j ht
        simp [cell] at hh
        simp [sh,S]
        omega
    · rw [card_image_of_injective _ hi]
      exact le_trans (by simp [S] : S.card ≤ 6) hc
  have take (i j : ℕ) (t : Bool) (h : (i,j,t) ∈ S) :
      ∃ k l : ℕ, i = k+1 ∧ j = l+1 ∧ (k,l,t) ∈ A := by
    rw [← he] at h
    obtain ⟨⟨k,l,r⟩,hm,hs⟩ := mem_image.mp h
    simp [sh] at hs
    exact ⟨k,l,hs.1.symm,hs.2.1.symm,hs.2.2 ▸ hm⟩
  obtain ⟨x,_,rfl,_,_⟩ := take a (b+1) true (by simp [S])
  obtain ⟨_,y,_,rfl,_⟩ := take (x+1+1) b true (by simp [S])
  obtain ⟨u,v,rfl,rfl,_⟩ := take c d false (by simp [S])
  have back (i j : ℕ) (t : Bool) (h : (i+1,j+1,t) ∈ S) : (i,j,t) ∈ A := by
    rw [← he] at h
    obtain ⟨z,hz,heq⟩ := mem_image.mp h
    have heq' : z = (i,j,t) := hi heq
    exact heq' ▸ hz
  refine ⟨x,y,u,v,rfl,rfl,?_,?_,?_,?_,?_,?_⟩ <;> apply back <;> simp [S]
#print axioms incident_six

/- Three up cells sharing P fill its seven-site wheel. The extreme
coordinates of the three down cells then force Q to coincide with P. -/
set_option maxHeartbeats 800000 in
theorem common_seven {V : Finset (ℕ × ℕ)} {A : Finset (ℕ × ℕ × Bool)}
    (hv : V.card ≤ 7) (ha : ∀ t ∈ A, cell t.1 t.2.1 t.2.2 ⊆ V)
    (hc : 6 ≤ A.card) (P Q : ℕ × ℕ)
    (hu : ∀ i j, (i,j,true) ∈ A → P ∈ cell i j true)
    (hd : ∀ i j, (i,j,false) ∈ A → Q ∈ cell i j false) :
    ∃ p, ∀ t ∈ A, p ∈ cell t.1 t.2.1 t.2.2 := by
  obtain ⟨x,y,u,v,hp,hq,h1,h2,h3,h4,h5,h6⟩ := incident_six hc P Q hu hd
  let W : Finset (ℕ × ℕ) :=
    {(x+1,y+1),(x+2,y+1),(x+1,y+2),(x,y+1),(x,y+2),(x+1,y),(x+2,y)}
  have hw : W = V := by
    apply eq_of_subset_of_card_le
    · have e1 : cell (x+1) (y+1) true ⊆ V := ha _ h1
      have e2 : cell x (y+1) true ⊆ V := ha _ h2
      have e3 : cell (x+1) y true ⊆ V := ha _ h3
      simp [cell,insert_subset_iff] at e1 e2 e3
      simp [W,insert_subset_iff,e1,e2,e3]
    · have he : W.card = 7 := by simp [W]
      omega
  have bound (i j : ℕ) (h : (i,j) ∈ V) : x ≤ i ∧ i ≤ x+2 ∧ y ≤ j ∧ j ≤ y+2 := by
    rw [← hw] at h
    simp [W] at h
    omega
  have hd4 : cell u v false ⊆ V := ha _ h4
  have hd5 : cell (u+1) v false ⊆ V := ha _ h5
  have hd6 : cell u (v+1) false ⊆ V := ha _ h6
  have hux := bound u (v+1) (hd4 (by simp [cell]))
  have hvy := bound (u+1) v (hd4 (by simp [cell]))
  have hux' := bound (u+2) (v+1) (hd5 (by simp [cell]))
  have hvy' := bound (u+1) (v+2) (hd6 (by simp [cell]))
  have he : P = Q := by rw [hp,hq]; congr 1 <;> omega
  refine ⟨P,?_⟩
  rintro ⟨i,j,b⟩ h
  cases b
  · rw [he]; exact hd i j h
  · exact hu i j h
#print axioms common_seven

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
