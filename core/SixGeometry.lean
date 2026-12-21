import HighGeometry

/-! The six-positive-site cases of Lemma 7.3 on a physical disk. -/

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

def first (e : Fin 7) : Fin 6 := ⟨e.val % 6,by omega⟩
def last (e : Fin 7) : Fin 6 := if e = 6 then 3 else first e + 1

theorem ends : ∀ (a : Fin 6) (e : Fin 7), incident a e ↔ a = first e ∨ a = last e := by
  decide

#print axioms ends

theorem matching_covers : ∀ (s : Fin 3) (a : Fin 6), ∃ i, incident a (matching s i) := by
  decide

#print axioms matching_covers

theorem rim_match : ∀ s : Fin 3, s ≠ 2 → ∀ i j : Fin 3, i ≠ j →
    ∃ a : Fin 6, a.val % 2 = s.val ∧ ∀ b : Fin 6,
      (incident b (matching s i) ∨ incident b (matching s j)) ↔
      b = a ∨ b = a+1 ∨ b = a+2 ∨ b = a+3 := by
  decide

#print axioms rim_match

theorem rim_interval : ∀ (a : Fin 6) (e : Fin 7), interval a e →
    e ≠ 6 ∧ ∀ i : Fin 6, incident i e →
      i = a ∨ i = a+1 ∨ i = a+2 ∨ i = a+3 := by
  decide

#print axioms rim_interval

theorem rim_overlap : ∀ (a : Fin 6) (i : Fin 6), i = a ∨ i = a+1 ∨ i = a+2 →
    ∃ e, interval a e ∧ incident i e := by
  decide

#print axioms rim_overlap

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

structure SixLabels (L : Walls M) where
  p : Fin 6 → V
  inj : Function.Injective p
  unit : ∀ i, L.defect (p i) = 1
  full : ∀ x, 0 < L.defect x → ∃ i, x = p i
  rim : ∀ i, M.Adj (p i) (p (i+1))
  edges : ∀ i j, M.Adj (p i) (p j) →
    ∃ e, (i = first e ∧ j = last e) ∨ (j = first e ∧ i = last e)

/-- The post-flip lower bound for three disjoint physical edges. -/
def TripleLower (L : Walls M) : Prop :=
  posExcess L.defect = 6 →
  ∀ (a b : Fin 3 → V) (t : Fin 3 → V × V),
    (∀ i, M.Opposite (a i) (b i) (t i).1 (t i).2) →
    (∀ i, L.defect (a i) = 1 ∧ L.defect (b i) = 1) →
    (∀ i, L.defect (t i).1 < 0 ∧ L.defect (t i).2 < 0) →
    (∀ x, 0 < L.defect x → ∃ i, x = a i ∨ x = b i) →
    2 ≤ posExcess (fun v => min (L.defect v) 0 + uses t v)

namespace SixLabels

variable (A : SixLabels L)

def x (e : Fin 7) := A.p (first e)
def y (e : Fin 7) := A.p (last e)

def active (e : Fin 7) : Prop :=
  ∃ j k, M.Opposite (A.x e) (A.y e) j k ∧ L.defect j < 0 ∧ L.defect k < 0

def Physical (t : Fin 7 → V × V) : Prop :=
  ∀ e, M.Adj (A.x e) (A.y e) → ∀ z, tip t e z ↔ M.Adj z (A.x e) ∧ M.Adj z (A.y e)

variable (H : L.Tight)

include H in
theorem tips_exist : ∃ t, A.Physical t := by
  classical
  have h (e : Fin 7) : ∃ t : V × V, M.Adj (A.x e) (A.y e) → ∀ z,
      z = t.1 ∨ z = t.2 ↔ M.Adj z (A.x e) ∧ M.Adj z (A.y e) := by
    by_cases h : M.Adj (A.x e) (A.y e)
    · obtain ⟨t,ht⟩ := common_pair H _ _ h
      exact ⟨t,fun _ => ht⟩
    · exact ⟨(A.x e,A.y e),fun he => (h he).elim⟩
  choose t ht using h
  exact ⟨t,ht⟩

#print axioms tips_exist

omit [Fintype V] [Fintype I] [Fintype W] in
theorem physical_opposite {t : Fin 7 → V × V} (ht : A.Physical t) {e : Fin 7}
    (he : A.active e) :
    M.Opposite (A.x e) (A.y e) (t e).1 (t e).2 ∧
    L.defect (t e).1 < 0 ∧ L.defect (t e).2 < 0 := by
  obtain ⟨j,k,ho,hj,hk⟩ := he
  obtain ⟨hne,h₁,h₂,h₃,h₄⟩ := opposite_incidence ho
  obtain ⟨i,hi,hik⟩ := ho
  have ha : M.Adj (A.x e) (A.y e) := ⟨_,hi⟩
  have hp := (ht e ha j).mpr ⟨h₁,h₂⟩
  have hq := (ht e ha k).mpr ⟨h₃,h₄⟩
  unfold tip at hp hq
  exact ⟨⟨i,hi,by grind⟩,by grind,by grind⟩

#print axioms physical_opposite

omit [Fintype V] [Fintype I] [Fintype W] in
theorem tip_incident {t : Fin 7 → V × V} (ht : A.Physical t) {v : V} {e : Fin 7}
    (he : M.Adj (A.x e) (A.y e)) (hv : tip t e v)
    {i : Fin 6} (hi : incident i e) : M.Adj v (A.p i) := by
  rcases (ends i e).mp hi with rfl|rfl
  · exact ((ht e he v).mp hv).1
  · exact ((ht e he v).mp hv).2

#print axioms tip_incident

omit [Fintype V] [Fintype I] [Fintype W] in
theorem active_adj {e : Fin 7} (he : A.active e) : M.Adj (A.x e) (A.y e) := by
  obtain ⟨_,_,⟨i,h,_⟩,_⟩ := he
  exact ⟨_,h⟩

#print axioms active_adj

include H in
theorem twice {t : Fin 7 → V × V} (ht : A.Physical t) (s : Fin 3)
    (hp : ∀ i, A.active (matching s i)) (v : V) :
    uses (t ∘ matching s) v ≤ 2 := by
  by_contra! h
  have hv : ∀ i : Fin 3, tip t (matching s i) v := by
    unfold uses at h
    rw [Fin.sum_univ_three] at h
    simp only [incidence,Function.comp_apply] at h
    intro i
    unfold tip
    fin_cases i <;> split_ifs at h <;> first | omega | assumption
  have hn : L.defect v < 0 := by
    have neg := (A.physical_opposite ht (hp 0)).2
    rcases hv 0 with rfl|rfl
    · exact neg.1
    · exact neg.2
  have hs : Finset.univ.image A.p ⊆ neighbors M v := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj⟩ := matching_covers s i
    exact mem_neighbors.mpr (A.tip_incident ht (A.active_adj (hp j)) (hv j) hj)
  have hc := (Finset.card_le_card hs).trans (negative_card H hn)
  rw [Finset.card_image_of_injective _ A.inj,Finset.card_univ,Fintype.card_fin] at hc
  omega

#print axioms twice

def frame {t : Fin 7 → V × V} (ht : A.Physical t) (hp : posExcess L.defect = 6)
    (lower : TripleLower L) : SixFrame (L.graph H) where
  p := A.p
  tips := t
  active := A.active
  unit := A.unit
  labels := by
    intro x y j k h
    obtain ⟨he,ho,hx,hy,hj,hk⟩ := h
    obtain ⟨i,rfl⟩ := A.full _ hx
    obtain ⟨l,rfl⟩ := A.full _ hy
    obtain ⟨e,g⟩ := A.edges i l he
    have ho' : M.Opposite (A.x e) (A.y e) j k := by
      rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ho
      · exact opposite_swap ho
    have ha : A.active e := ⟨j,k,ho',hj,hk⟩
    refine ⟨e,ha,?_,?_⟩
    · intro a h
      rw [ends] at h
      grind
    · intro a h
      have had := (ht e (A.active_adj ha) a).mp h
      exact (opposite_full H ho' had.1 had.2).imp Eq.symm Eq.symm
  flips := by
    intro s hs
    have h (i : Fin 3) := A.physical_opposite ht (hs i)
    refine ⟨fun i => (h i).2,A.twice H ht s hs,?_⟩
    apply lower hp (A.x ∘ matching s) (A.y ∘ matching s) (t ∘ matching s)
      (fun i => (h i).1) (fun i => ⟨A.unit _,A.unit _⟩) (fun i => (h i).2)
    intro x hx
    obtain ⟨i,rfl⟩ := A.full x hx
    obtain ⟨j,hj⟩ := matching_covers s i
    refine ⟨j,?_⟩
    rcases (ends _ _).mp hj with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl

#print axioms frame

omit [Fintype V] [Fintype I] [Fintype W] in
theorem rim_adj {e : Fin 7} (he : e ≠ 6) : M.Adj (A.x e) (A.y e) := by
  unfold x y last
  rw [ite_eq_right_iff.mpr (fun h => (he h).elim)]
  exact A.rim _

#print axioms rim_adj

omit [Fintype V] [Fintype I] [Fintype W] in
theorem repeated_interval {t : Fin 7 → V × V} (ht : A.Physical t)
    {s : Fin 3} (hs : s ≠ 2) (h : ∀ i, A.active (matching s i))
    {v : V} (hv : repeated L.defect (t ∘ matching s) v) :
    ∃ a : Fin 6, a.val % 2 = s.val ∧ ∀ e, interval a e → tip t e v := by
  have ht' : ∃ i j, i ≠ j ∧ tip t (matching s i) v ∧ tip t (matching s j) v := by
    have hk := hv.2
    unfold uses at hk
    rw [Fin.sum_univ_three] at hk
    simp only [incidence,Function.comp_apply] at hk
    split_ifs at hk <;> first
      | omega
      | exact ⟨0,1,by decide,by assumption,by assumption⟩
      | exact ⟨0,2,by decide,by assumption,by assumption⟩
      | exact ⟨1,2,by decide,by assumption,by assumption⟩
  obtain ⟨i,j,hij,hi,hj⟩ := ht'
  obtain ⟨a,ha,h₁⟩ := rim_match s hs i j hij
  refine ⟨a,ha,?_⟩
  intro e he
  obtain ⟨hne,h₂⟩ := rim_interval a e he
  have aux (b : Fin 6) (hb : incident b e) : M.Adj v (A.p b) := by
    rcases (h₁ b).mpr (h₂ b hb) with h'|h'
    · exact A.tip_incident ht (A.active_adj (h i)) hi h'
    · exact A.tip_incident ht (A.active_adj (h j)) hj h'
  exact (ht e (A.rim_adj hne) v).mpr
    ⟨aux _ ((ends _ _).mpr (.inl rfl)),aux _ ((ends _ _).mpr (.inr rfl))⟩

#print axioms repeated_interval

include H in
theorem interval_unique {t : Fin 7 → V × V} (ht : A.Physical t)
    {a : Fin 6} {v w : V} (hv : ∀ e, interval a e → tip t e v)
    (hw : ∀ e, interval a e → tip t e w) : v = w := by
  have had (i : Fin 6) (hi : i = a ∨ i = a+1 ∨ i = a+2) :
      M.Adj v (A.p i) ∧ M.Adj w (A.p i) := by
    obtain ⟨e,he,hie⟩ := rim_overlap a i hi
    have ha := A.rim_adj (rim_interval a e he).1
    exact ⟨A.tip_incident ht ha (hv e he) hie,A.tip_incident ht ha (hw e he) hie⟩
  have h₁ := had a (.inl rfl)
  have h₂ := had (a+1) (.inr (.inl rfl))
  have h₃ := had (a+2) (.inr (.inr rfl))
  have hs : M.Adj (A.p (a+1)) (A.p (a+2)) := by
    rw [show a+2 = a+1+1 by fin_cases a <;> rfl]
    exact A.rim _
  by_contra h
  exact no_square_link H (by rw [A.unit]; decide)
    (M.adj_symm (A.rim a)) (M.adj_symm h₂.1) hs (M.adj_symm h₂.2)
    (M.adj_symm h₁.1) h₃.1 (M.adj_symm h₃.2) h₁.2
    (A.inj.ne (by fin_cases a <;> decide)) h

#print axioms interval_unique

theorem exclude_cycle (hp : posExcess L.defect = 6) (lower : TripleLower L)
    (hc : ¬M.Adj (A.p 0) (A.p 3)) (H : L.Tight) : False := by
  obtain ⟨t,ht⟩ := A.tips_exist H
  apply (A.frame H ht hp lower).cycle _ hp
  constructor
  · exact fun he => hc (A.active_adj he)
  intro s hs h
  have hi (v : V) : ∃ a : Fin 6, repeated L.defect (t ∘ matching s) v →
      a.val % 2 = s.val ∧ ∀ e, interval a e → tip t e v := by
    by_cases hv : repeated L.defect (t ∘ matching s) v
    · obtain ⟨a,ha⟩ := A.repeated_interval ht hs h hv
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h' => (hv h').elim⟩
  choose start hstart using hi
  refine ⟨start,hstart,?_⟩
  intro x y hx hy he
  have hy' := (hstart y hy).2
  rw [← he] at hy'
  exact A.interval_unique H ht (hstart x hx).2 hy'

#print axioms exclude_cycle

end SixLabels

/-- Only existence of a common neighbor is needed from the square
theorem. The defect and the size of the link are consequences. -/
def SquareCenters (L : Walls M) : Prop := ∀ a b c d,
  0 < L.defect a → 0 < L.defect b → 0 < L.defect c → 0 < L.defect d →
  M.Adj a b → M.Adj b c → M.Adj c d → M.Adj d a → a ≠ c → b ≠ d →
  ∃ v, M.Adj v a ∧ M.Adj v b ∧ M.Adj v c ∧ M.Adj v d

namespace SixLabels
variable (A : SixLabels L)

theorem exclude_theta (hp : posExcess L.defect = 6) (lower : TripleLower L)
    (centers : SquareCenters L) (hc : M.Adj (A.p 0) (A.p 3)) (H : L.Tight) : False := by
  obtain ⟨t,ht⟩ := A.tips_exist H
  apply (A.frame H ht hp lower).theta hp
  have center (a b c d : Fin 6) (h₁ : M.Adj (A.p a) (A.p b)) (h₂ : M.Adj (A.p b) (A.p c))
      (h₃ : M.Adj (A.p c) (A.p d)) (h₄ : M.Adj (A.p d) (A.p a)) (h₅ : a ≠ c) (h₆ : b ≠ d) :
      ∃ v, L.defect v ≤ -2 ∧ M.Adj v (A.p a) ∧ M.Adj v (A.p b) ∧
        M.Adj v (A.p c) ∧ M.Adj v (A.p d) := by
    have h (i : Fin 6) : 0 < L.defect (A.p i) := by rw [A.unit]; decide
    obtain ⟨v,hv⟩ := centers _ _ _ _ (h a) (h b) (h c) (h d)
      h₁ h₂ h₃ h₄ (A.inj.ne h₅) (A.inj.ne h₆)
    refine ⟨v,?_,hv⟩
    by_contra! hne
    exact no_square_link H (by omega : -1 ≤ L.defect v)
      hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 h₁ h₂ h₃ h₄ (A.inj.ne h₅) (A.inj.ne h₆)
  obtain ⟨x,hx,x₀,x₁,x₂,x₃⟩ := center 0 1 2 3 (A.rim 0) (A.rim 1) (A.rim 2)
    (M.adj_symm hc) (by decide) (by decide)
  obtain ⟨y,hy,y₃,y₄,y₅,y₀⟩ := center 3 4 5 0 (A.rim 3) (A.rim 4) (A.rim 5)
    hc (by decide) (by decide)
  intro e he
  have h : ∃ v, L.defect v ≤ -2 ∧ M.Adj v (A.x e) ∧ M.Adj v (A.y e) := by
    fin_cases e
    · exact ⟨x,hx,x₀,x₁⟩
    · exact ⟨x,hx,x₁,x₂⟩
    · exact ⟨x,hx,x₂,x₃⟩
    · exact ⟨y,hy,y₃,y₄⟩
    · exact ⟨y,hy,y₄,y₅⟩
    · exact ⟨y,hy,y₅,y₀⟩
    · exact ⟨x,hx,x₀,x₃⟩
  obtain ⟨v,hv,h₁,h₂⟩ := h
  rcases (ht e (A.active_adj he) v).mpr ⟨h₁,h₂⟩ with rfl|rfl
  · exact .inl hv
  · exact .inr hv

#print axioms exclude_theta

theorem exclude (hp : posExcess L.defect = 6) (lower : TripleLower L)
    (centers : SquareCenters L) (H : L.Tight) (B : SixLabels L) : False := by
  by_cases hc : M.Adj (B.p 0) (B.p 3)
  · exact B.exclude_theta hp lower centers hc H
  · exact B.exclude_cycle hp lower hc H

#print axioms exclude

end SixLabels
end
end ErdosOlerCore.HighDefect
