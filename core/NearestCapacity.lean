import NearestSlot
import MixedCount

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

theorem apex_zero_inj {t u : Face} (hz : apex t 0 = apex u 0)
    (ho : t.2.2 = u.2.2) : t = u := by
  rcases t with ⟨i,j,r⟩
  rcases u with ⟨k,l,s⟩
  change r = s at ho
  subst s
  cases r <;> simp [apex] at hz ⊢ <;> exact hz
#print axioms apex_zero_inj

variable {A : Finset Face} (x y f g : Face → ℝ) (j : Face → Fin 3)
    (h : ∀ t ∈ A, FacePosition (x t) (y t) t.1 t.2.1 t.2.2 (f t) (g t))
    (sep : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → 1 ≤ (x t-x u)^2+(y t-y u)^2)
    (pref : ∀ t ∈ A, Preferred (f t) (g t) (j t))

include h sep pref in
theorem preferred_capacity (p : ℕ × ℕ) :
    (A.filter fun t => apex t (j t) = p).card ≤ 2 := by
  by_contra! bad
  obtain ⟨t,ht,u,hu,r,hr,tu,tr,ur⟩ := two_lt_card.mp bad
  have get (s) (hs : s ∈ A.filter fun v => apex v (j v) = p) :
      12*cornerD (x s) (y s) p + (3*bary (f s) (g s) (j s)-1)^2 ≤ 4 := by
    obtain ⟨a,b⟩ := mem_filter.mp hs
    rw [← b]
    exact preferred_radius (h s a) (pref s a)
  have dt := get t ht
  have du := get u hu
  have dr := get r hr
  obtain ⟨a,at'⟩ := mem_filter.mp ht
  obtain ⟨b,au⟩ := mem_filter.mp hu
  obtain ⟨c,ar⟩ := mem_filter.mp hr
  obtain ⟨it,iu,ir⟩ := variance_rigid dt du dr (sep t a u b tu) (sep t a r c tr) (sep u b r c ur)
  rw [preferred_rigid (pref t a) it] at at'
  rw [preferred_rigid (pref u b) iu] at au
  rw [preferred_rigid (pref r c) ir] at ar
  have nt : t.2.2 ≠ u.2.2 := fun e => tu (apex_zero_inj (at'.trans au.symm) e)
  have nu : t.2.2 ≠ r.2.2 := fun e => tr (apex_zero_inj (at'.trans ar.symm) e)
  have nr : u.2.2 ≠ r.2.2 := fun e => ur (apex_zero_inj (au.trans ar.symm) e)
  revert nt nu nr
  generalize t.2.2 = i
  generalize u.2.2 = k
  generalize r.2.2 = l
  cases i <;> cases k <;> cases l <;> simp
#print axioms preferred_capacity
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
