import Apex
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

theorem mixed_leaf {A : Finset Face}
    (x y f g : Face → ℝ)
    (h : ∀ t ∈ A, FacePosition (x t) (y t) t.1 t.2.1 t.2.2 (f t) (g t))
    (sep : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → 1 ≤ (x t-x u)^2+(y t-y u)^2)
    {B : Finset Seam} (sub : B ⊆ bridges A) (ne : B.Nonempty) :
    ∃ e ∈ B, ∃ b : Bool, ∀ r ∈ B, ∀ c : Bool,
      (slot (e,b)).1 = (slot (r,c)).1 ∨
      apex (slot (e,b)).1 e.2 = apex (slot (r,c)).1 r.2 → (e,b)=(r,c) := by
  let W (p : Seam × Bool) := bary (f (slot p).1) (g (slot p).1) p.1.2
  have heavy : ∀ e ∈ bridges A, 1 < W (e,true) + W (e,false) := by
    rintro ⟨⟨t,u⟩,j⟩ he
    obtain ⟨hz,ht,hu,h1,h2⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp hz).1
    change t.2.2 = true at ht
    change u.2.2 = false at hu
    have hne : t ≠ u := fun h => by rw [h,hu] at ht; contradiction
    have hA := h t ha
    have hB := h u hb
    rw [ht] at hA
    rw [hu] at hB
    have adj := hA.adjacent hB (sep t ha u hb hne)
    fin_cases j <;> norm_num at h1 h2
    · exact adj.1 h1 h2
    · exact adj.2.1 h1 h2
    · exact adj.2.2 h1 h2
  have force (t u : Face) (ht : t ∈ A) (hu : u ∈ A) (j k : Fin 3)
      (wt : 1 < bary (f t) (g t) j + bary (f u) (g u) k)
      (conf : t = u ∨ apex t j = apex u k) : (t,j)=(u,k) := by
    by_cases eq : t = u
    · subst u
      by_cases jk : j = k
      · rw [jk]
      obtain ⟨a,b,c,_⟩ := h t ht
      fin_cases j <;> fin_cases k <;> norm_num at jk <;> norm_num [bary] at wt <;> linarith only [wt,a,b,c]
    have l := radial_apex (h t ht) j
    have m := radial_apex (h u hu) k
    dsimp only at l m
    rw [conf.resolve_left eq] at l
    have bound := unit_share l.1 m.1 l.2 m.2 (by linarith only [sep t ht u hu eq])
    linarith only [bound,wt]
  have mem (e : Seam) (he : e ∈ B) (b : Bool) : (slot (e,b)).1 ∈ A := by
    obtain ⟨a,d⟩ := mem_product.mp (mem_product.mp (mem_filter.mp (sub he)).1).1
    cases b
    · exact d
    · exact a
  obtain ⟨⟨e,b⟩,he,lo⟩ := (B ×ˢ (univ : Finset Bool)).exists_min_image W
    (ne.product univ_nonempty)
  have em := (mem_product.mp he).1
  refine ⟨e, em, !b, ?_⟩
  intro r hr c conf
  have lt : 1 < W (e,!b)+W (e,b) := by
    cases b
    · exact heavy e (sub em)
    · rw [add_comm]
      exact heavy e (sub em)
  have greater : 1 < W (e,!b)+W (r,c) :=
    lt.trans_le (add_le_add_right (lo (r,c) (mem_product.mpr ⟨hr,mem_univ _⟩)) _)
  apply slot_inj A
  · exact mem_product.mpr ⟨sub em, mem_univ _⟩
  · exact mem_product.mpr ⟨sub hr, mem_univ _⟩
  exact force _ _ (mem e em (!b)) (mem r hr c) e.2 r.2 greater conf
#print axioms mixed_leaf
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
