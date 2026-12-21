import FaceCore

/-!
# Counting adjacent pairs of occupied elementary triangles

Each edge has a unique orientation from an up triangle to a down triangle.
Its index records which barycentric coordinate is opposite the shared side,
using the same index at both ends.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

abbrev Seam := (Face × Face) × Fin 3

def bridges (A : Finset Face) : Finset Seam :=
  ((A ×ˢ A) ×ˢ (univ : Finset (Fin 3))).filter fun e =>
    e.1.1.2.2 = true ∧ e.1.2.2.2 = false ∧
    e.1.1.1 = e.1.2.1 + (if e.2 = 1 then 1 else 0) ∧
    e.1.1.2.1 = e.1.2.2.1 + (if e.2 = 2 then 1 else 0)

def slot (p : Seam × Bool) : Face × Fin 3 :=
  (if p.2 then p.1.1.1 else p.1.1.2, p.1.2)

theorem slot_inj (A : Finset Face) :
    Set.InjOn slot (↑(bridges A ×ˢ (univ : Finset Bool)) : Set (Seam × Bool)) := by
  rintro ⟨⟨⟨⟨i,j,u⟩,⟨k,l,v⟩⟩,r⟩,b⟩ h ⟨⟨⟨⟨i',j',u'⟩,⟨k',l',v'⟩⟩,r'⟩,b'⟩ h' e
  obtain ⟨_,rfl,rfl,hi,hj⟩ := mem_filter.mp (mem_product.mp h).1
  obtain ⟨_,rfl,rfl,hi',hj'⟩ := mem_filter.mp (mem_product.mp h').1
  cases b <;> cases b' <;> simp [slot] at e
  all_goals
    simp only [Prod.mk.injEq] at *
    obtain ⟨⟨a,c⟩,rfl⟩ := e
    simp only [and_true]
    omega
#print axioms slot_inj

theorem slot_budget (A : Finset Face) (w : Face → Fin 3 → ℝ)
    (hn : ∀ t ∈ A, ∀ j, 0 ≤ w t j) (hs : ∀ t ∈ A, ∑ j, w t j = 1) :
    (∑ e ∈ bridges A, (w e.1.1 e.2 + w e.1.2 e.2)) ≤ (A.card : ℝ) := by
  let C := bridges A ×ˢ (univ : Finset Bool)
  let D := A ×ˢ (univ : Finset (Fin 3))
  let f := fun p : Face × Fin 3 => w p.1 p.2
  have hsub : C.image slot ⊆ D := by
    intro p hp
    obtain ⟨⟨e,b⟩,he,rfl⟩ := mem_image.mp hp
    have ha := mem_product.mp (mem_product.mp (mem_filter.mp (mem_product.mp he).1).1).1
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    cases b
    · exact ha.2
    · exact ha.1
  have h := sum_le_sum_of_subset_of_nonneg hsub (f := f)
    (fun p hp _ => hn _ (mem_product.mp hp).1 _)
  rw [sum_image (slot_inj A)] at h
  unfold D at h
  rw [sum_product, sum_product] at h
  simp only [f,Fintype.sum_bool,slot,Bool.false_eq_true,↓reduceIte] at h
  rw [sum_congr rfl hs] at h
  simpa using h
#print axioms slot_budget

/-- A strict charge above one on each occupied adjacency prevents a cycle:
the estimate holds for every nonempty subfamily carrying those charges. -/
theorem bridge_count (A : Finset Face) (w : Face → Fin 3 → ℝ)
    (hne : A.Nonempty) (hn : ∀ t ∈ A, ∀ j, 0 ≤ w t j)
    (hs : ∀ t ∈ A, ∑ j, w t j = 1)
    (he : ∀ e ∈ bridges A, 1 < w e.1.1 e.2 + w e.1.2 e.2) :
    (bridges A).card < A.card := by
  rcases (bridges A).eq_empty_or_nonempty with h|h
  · rw [h,card_empty]
    exact card_pos.mpr hne
  have ht := (sum_lt_sum_of_nonempty h he).trans_le (slot_budget A w hn hs)
  rw [sum_const,nsmul_eq_mul,mul_one] at ht
  exact_mod_cast ht
#print axioms bridge_count

theorem bridge_leaf {A : Finset Face} (h : (bridges A).card < A.card) :
    ∃ t ∈ A, ((bridges A).filter fun e => e.1.1 = t ∨ e.1.2 = t).card ≤ 1 := by
  by_contra! bad
  have H : ∑ _t ∈ A, 2 ≤ ∑ t ∈ A,
      ((bridges A).filter fun e => e.1.1 = t ∨ e.1.2 = t).card :=
    sum_le_sum bad
  have eq (t : Face) : ((bridges A).filter fun e => e.1.1 = t ∨ e.1.2 = t).card =
      ∑ e ∈ bridges A, if e.1.1 = t ∨ e.1.2 = t then 1 else 0 := by simp
  simp_rw [eq] at H
  rw [sum_comm] at H
  have lim (e : Seam) :
      (∑ t ∈ A, if e.1.1 = t ∨ e.1.2 = t then 1 else 0) ≤ 2 := by
    simp only [sum_boole,Nat.cast_id]
    have sub : (A.filter fun t => e.1.1 = t ∨ e.1.2 = t) ⊆ {e.1.1,e.1.2} := by
      intro t ht
      rcases (mem_filter.mp ht).2 with rfl|rfl <;> simp
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have hh := H.trans (sum_le_sum fun e _ => lim e)
  simp only [sum_const,smul_eq_mul] at hh
  omega
#print axioms bridge_leaf
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
