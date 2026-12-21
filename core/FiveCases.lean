import FiveReduction

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

def SeparatedPairs (L : Walls M) : Prop :=
  ∀ a b c d, 0 < L.defect a → 0 < L.defect b → 0 < L.defect c → 0 < L.defect d →
    M.Adj a b → M.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ¬M.Adj a c → ¬M.Adj a d → ¬M.Adj b c → ¬M.Adj b d → Cr L a b ∨ Cr L c d

def IsolatedPath (L : Walls M) : Prop :=
  ∀ a b c d, 0 < L.defect a → 0 < L.defect b → 0 < L.defect c → 0 < L.defect d →
    M.Adj a b → M.Adj b c → a ≠ c → a ≠ d → b ≠ d → c ≠ d →
    ¬M.Adj a c → ¬M.Adj a d → ¬M.Adj b d → ¬M.Adj c d → Cr L a b ∨ Cr L b c

theorem supported_pair (H : L.Tight) (hp : posExcess L.defect = 5) (lower : DoubleLower L)
    {a b c d w : V} (ha : 0 < L.defect a) (hb : 0 < L.defect b)
    (hc : 0 < L.defect c) (hd : 0 < L.defect d) (hw : 0 < L.defect w)
    (hall : ∀ v, 0 < L.defect v → v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = w)
    (hab : M.Adj a b) (hcd : M.Adj c d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (naw : ¬M.Adj a w) (nbw : ¬M.Adj b w) (ncw : ¬M.Adj c w)
    (h₁ : Cr L a b) (h₂ : Cr L c d) : False := by
  obtain ⟨N,hn,na,nb,nc,nd⟩ := shared_five hp lower hac had hbc hbd ha hb hc hd h₁ h₂
  have mark : Marking L 1 := by
    apply fan_marking H (P:={a,b,c,d}) hn hw
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      grind
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton]
      specialize hall v hv
      tauto
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      grind
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · exact ⟨b,by simp,M.adj_symm hab⟩
      · exact ⟨a,by simp,hab⟩
      · exact ⟨d,by simp,M.adj_symm hcd⟩
      · exact ⟨c,by simp,hcd⟩
    · right
      intro x hx y hy h₁ h₂
      have := M.adj_symm h₁
      have := M.adj_symm h₂
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      grind
  have := marked H mark
  omega

#print axioms supported_pair

theorem path_excluded (H : L.Tight) (hp : posExcess L.defect = 5) (lower : DoubleLower L)
    (pairs : SeparatedPairs L) (iso : IsolatedPath L)
    {p : Fin 5 → V} (labels : Walls.Labels L 5 false p)
    (adj : ∀ i j, M.Adj (p i) (p j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val) : False := by
  have pos := labels.pos
  have ne {i j : Fin 5} (h : i ≠ j) := labels.inj.ne h
  have h₁ := pairs _ _ _ _ (pos 0) (pos 1) (pos 3) (pos 4)
    ((adj 0 1).mpr (by decide)) ((adj 3 4).mpr (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (by rw [adj]; decide) (by rw [adj]; decide) (by rw [adj]; decide) (by rw [adj]; decide)
  have h₂ := iso _ _ _ _ (pos 0) (pos 1) (pos 2) (pos 4)
    ((adj 0 1).mpr (by decide)) ((adj 1 2).mpr (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (by rw [adj]; decide) (by rw [adj]; decide) (by rw [adj]; decide) (by rw [adj]; decide)
  have h₃ := iso _ _ _ _ (pos 2) (pos 3) (pos 4) (pos 0)
    ((adj 2 3).mpr (by decide)) ((adj 3 4).mpr (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (by rw [adj]; decide) (by rw [adj]; decide) (by rw [adj]; decide) (by rw [adj]; decide)
  have sep (h : Cr L (p 0) (p 1)) (k : Cr L (p 3) (p 4)) : False := by
    obtain ⟨v,hv,ha,hb,hc,hd⟩ := shared_five hp lower
      (by exact ne (by decide)) (by exact ne (by decide)) (by exact ne (by decide))
      (by exact ne (by decide)) (pos 0) (pos 1) (pos 3) (pos 4) h k
    have hh := four_cross H hv ha hb hc hd
      (ne (by decide)) (ne (by decide)) (ne (by decide))
      (ne (by decide)) (ne (by decide)) (ne (by decide))
    simp only [adj] at hh
    revert hh
    decide
  rcases h₁ with h|h
  · rcases h₃ with k|k
    · apply supported_pair H hp lower (pos 0) (pos 1) (pos 2) (pos 3) (pos 4) ?_
        ((adj 0 1).mpr (by decide)) ((adj 2 3).mpr (by decide))
        (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
        (by rw [adj]; decide) (by rw [adj]; decide) (by rw [adj]; decide) h k
      intro v hv
      obtain ⟨i,rfl⟩ := labels.all v hv
      fin_cases i <;> simp
    · exact sep h k
  · rcases h₂ with k|k
    · exact sep k h
    · apply supported_pair H hp lower (pos 4) (pos 3) (pos 2) (pos 1) (pos 0) ?_
        ((adj 4 3).mpr (by decide)) ((adj 2 1).mpr (by decide))
        (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
        (by rw [adj]; decide) (by rw [adj]; decide) (by rw [adj]; decide) (cr_symm h) (cr_symm k)
      intro v hv
      obtain ⟨i,rfl⟩ := labels.all v hv
      fin_cases i <;> simp

#print axioms path_excluded

theorem no_parallel (H : L.Tight) (hp : posExcess L.defect = 5) (lower : DoubleLower L)
    {a b c d : V} (ha : 0 < L.defect a) (hb : 0 < L.defect b)
    (hc : 0 < L.defect c) (hd : 0 < L.defect d)
    (hab : M.Adj a b) (hbc : M.Adj b c) (hcd : M.Adj c d) (hda : M.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) (h₁ : Cr L a b) (h₂ : Cr L c d) : False := by
  obtain ⟨v,hv,va,vb,vc,vd⟩ := shared_five hp lower hac (ne_adj hda).symm (ne_adj hbc)
    hbd ha hb hc hd h₁ h₂
  exact no_square_link H hv.ge va vb vc vd hab hbc hcd hda hac hbd

#print axioms no_parallel

theorem no_attached (H : L.Tight) (hp : posExcess L.defect = 5) (lower : DoubleLower L)
    (centers : SquareCenters L) {a b c d w : V} (ha : 0 < L.defect a)
    (hb : 0 < L.defect b) (hc : 0 < L.defect c) (hd : 0 < L.defect d) (hw : 0 < L.defect w)
    (hab : M.Adj a b) (hbc : M.Adj b c) (hcd : M.Adj c d) (hda : M.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) (hwb : w ≠ b) (hwc : w ≠ c)
    (h₁ : Cr L a w) (h₂ : Cr L b c) : False := by
  obtain ⟨v,hv,va,_,vb,vc⟩ := shared_five hp lower (ne_adj hab) hac hwb hwc ha hw hb hc h₁ h₂
  obtain ⟨u,ua,ub,uc,ud⟩ := centers a b c d ha hb hc hd hab hbc hcd hda hac hbd
  have huv : v ≠ u := by
    rintro rfl
    exact no_square_link H hv.ge ua ub uc ud hab hbc hcd hda hac hbd
  exact no_square_link H (by omega : -1 ≤ L.defect b) (M.adj_symm hab)
    (M.adj_symm vb) hbc (M.adj_symm ub)
    (M.adj_symm va) vc (M.adj_symm uc) ua hac huv

#print axioms no_attached

theorem two_spokes (H : L.Tight) {a b c : V} (ha : 0 < L.defect a)
    (hb : 0 < L.defect b) (hc : 0 < L.defect c)
    (hab : M.Adj a b) (hac : M.Adj a c) (hbc : b ≠ c)
    (hm : 4 ≤ L.defect a + L.defect b + L.defect c) : Cr L a b ∧ Cr L a c := by
  have hs : ∀ v ∈ ({b,c} : Finset V), 0 < L.defect v ∧ M.Adj a v := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    grind
  have hmass : 4 ≤ ∑ v ∈ insert a ({b,c} : Finset V), L.defect v := by
    rw [Finset.sum_insert (by simp [ne_adj hab, ne_adj hac]),Finset.sum_pair hbc]
    omega
  obtain ⟨x,hx,y,hy,hne,h₁,h₂⟩ := critical_star H ha hs hmass
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  grind

#print axioms two_spokes

theorem double_excluded (H : L.Tight) (hp : posExcess L.defect = 5) (lower : DoubleLower L)
    {p : Fin 4 → V} (labels : Walls.Labels L 4 true p)
    (rim : ∀ i, M.Adj (p i) (p (i+1))) : False := by
  have pos := labels.pos
  have h₀ : L.defect (p 0) = 2 := labels.val 0
  have h₁ := two_spokes H (pos 0) (pos 1) (pos 3) (rim 0) (M.adj_symm (rim 3))
    (labels.inj.ne (by decide)) (by have := pos 1; have := pos 3; omega)
  have h₂ := two_spokes H (pos 1) (pos 0) (pos 2) (M.adj_symm (rim 0)) (rim 1)
    (labels.inj.ne (by decide)) (by have := pos 1; have := pos 2; omega)
  exact no_parallel H hp lower (pos 1) (pos 2) (pos 3) (pos 0)
    (rim 1) (rim 2) (rim 3) (rim 0) (labels.inj.ne (by decide)) (labels.inj.ne (by decide))
    h₂.2 (cr_symm h₁.2)

#print axioms double_excluded

theorem square_excluded (H : L.Tight) (hp : posExcess L.defect = 5) (lower : DoubleLower L)
    (centers : SquareCenters L) (iso : IsolatedPath L)
    {p : Fin 5 → V} (labels : Walls.Labels L 5 false p)
    (rim : ∀ i : Fin 4, M.Adj (p i.castSucc) (p (i+1).castSucc))
    (leaf : ∀ i : Fin 4, M.Adj (p 4) (p i.castSucc) → i = 0) : False := by
  have pos := labels.pos
  have ne {i j : Fin 5} (h : i ≠ j) := labels.inj.ne h
  have e₀ : M.Adj (p 0) (p 1) := rim 0
  have e₁ : M.Adj (p 1) (p 2) := rim 1
  have e₂ : M.Adj (p 2) (p 3) := rim 2
  have e₃ : M.Adj (p 3) (p 0) := rim 3
  have n₁ : ¬M.Adj (p 1) (p 4) := fun h => (by decide : (1:Fin 4) ≠ 0) (leaf 1 (M.adj_symm h))
  have n₂ : ¬M.Adj (p 2) (p 4) := fun h => (by decide : (2:Fin 4) ≠ 0) (leaf 2 (M.adj_symm h))
  have n₃ : ¬M.Adj (p 3) (p 4) := fun h => (by decide : (3:Fin 4) ≠ 0) (leaf 3 (M.adj_symm h))
  have n₀₂ : ¬M.Adj (p 0) (p 2) := fun h =>
    L.triangle_free H (by omega) (pos 0) (pos 1) (pos 2) e₀ e₁ (M.adj_symm h)
  have n₁₃ : ¬M.Adj (p 1) (p 3) := fun h =>
    L.triangle_free H (by omega) (pos 1) (pos 2) (pos 3) e₁ e₂ (M.adj_symm h)
  have h₁ := iso _ _ _ _ (pos 1) (pos 2) (pos 3) (pos 4) e₁ e₂
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) n₁₃ n₁ n₂ n₃
  have p₀ := no_parallel H hp lower (pos 0) (pos 1) (pos 2) (pos 3) e₀ e₁ e₂ e₃
    (ne (by decide)) (ne (by decide))
  have p₁ := no_parallel H hp lower (pos 1) (pos 2) (pos 3) (pos 0) e₁ e₂ e₃ e₀
    (ne (by decide)) (ne (by decide))
  by_cases h : M.Adj (p 0) (p 4)
  · have hn : ¬Cr L (p 0) (p 4) := by
      intro h'
      rcases h₁ with k|k
      · exact no_attached H hp lower centers (pos 0) (pos 1) (pos 2) (pos 3) (pos 4)
          e₀ e₁ e₂ e₃ (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) h' k
      · exact no_attached H hp lower centers (pos 0) (pos 3) (pos 2) (pos 1) (pos 4)
          (M.adj_symm e₃) (M.adj_symm e₂) (M.adj_symm e₁) (M.adj_symm e₀)
          (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) h' (cr_symm k)
    let S : Finset V := {p 1,p 3,p 4}
    have hs : ∀ v ∈ S, 0 < L.defect v ∧ M.Adj (p 0) v := by
      intro v hv
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨pos 1,e₀⟩
      · exact ⟨pos 3,M.adj_symm e₃⟩
      · exact ⟨pos 4,h⟩
    have mass : 4 ≤ ∑ v ∈ insert (p 0) S, L.defect v := by
      have h₀ := pos 0
      have h₁' := pos 1
      have h₃ := pos 3
      have h₄ := pos 4
      simp [S,labels.inj.eq_iff]
      omega
    obtain ⟨x,hx,y,hy,hne,cx,cy⟩ := critical_star H (pos 0) hs mass
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx hy
    have h₀ : Cr L (p 0) (p 1) := by grind
    have h₃ : Cr L (p 3) (p 0) := cr_symm (by grind)
    exact h₁.elim (fun k => p₁ k h₃) (p₀ h₀)
  · have a := iso _ _ _ _ (pos 0) (pos 1) (pos 2) (pos 4) e₀ e₁
      (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) n₀₂ h n₁ n₂
    have b := iso _ _ _ _ (pos 2) (pos 3) (pos 0) (pos 4) e₂ e₃
      (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
      (fun he => n₀₂ (M.adj_symm he)) n₂ n₃ h
    have c := iso _ _ _ _ (pos 3) (pos 0) (pos 1) (pos 4) e₃ e₀
      (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
      (fun he => n₁₃ (M.adj_symm he)) n₃ h n₁
    tauto

#print axioms square_excluded

end
end ErdosOlerCore.HighDefect
