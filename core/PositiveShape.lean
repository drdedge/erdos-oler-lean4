import PositiveMasks

/-! Decode the adjacency masks into the graphs of Lemma 7.1.
Edges are recorded in both directions by `linked`. The boolean parameter
of `Pattern` is true exactly when vertex zero has defect two. -/

namespace ErdosOlerCore.Delaunay
noncomputable section
namespace Walls
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
variable {n : ℕ} {δ : Bool}

theorem rank_inj {x y : List Bool} (h : x.length = y.length) (e : rank x = rank y) :
    x = y := by
  induction x generalizing y with
  | nil => simpa using h.symm
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have hx := rank_bound x
      have hy := rank_bound y
      rw [h] at hx
      simp only [rank,h] at e
      have hab : a = b := by cases a <;> cases b <;> simp at e ⊢ <;> omega
      subst b
      rw [ih h (Nat.add_left_cancel e)]

#print axioms rank_inj

def linked (C : List (Fin n × Fin n)) (i j : Fin n) : Bool :=
  decide ((i,j) ∈ C ∨ (j,i) ∈ C)

variable [Fintype T] [DecidableEq V]

def Pattern (L : Walls M) (δ : Bool) (C : List (Fin n × Fin n)) : Prop :=
  ∃ g, Labels L n δ g ∧ ∀ i j, M.Adj (g i) (g j) ↔ linked C i j = true

def Reorder (δ : Bool) (E C : List (Fin n × Fin n)) (σ : Fin n → Fin n) (m : ℕ) : Prop :=
  (∀ i j, σ i = σ j → i = j) ∧ (∀ i, ∃ j, σ j = i) ∧
  (∀ i, wt δ i = wt δ (σ i)) ∧ (∀ i, linked C i i = false) ∧
  (∀ i j, i < j → (i,j) ∈ E) ∧
  rank (E.map (fun p => linked C (σ p.1) (σ p.2))) = m

instance (δ : Bool) (E C : List (Fin n × Fin n)) (σ : Fin n → Fin n) (m : ℕ) :
    Decidable (Reorder δ E C σ m) := by unfold Reorder; infer_instance

theorem Labels.reorder {g : Fin n → V} (h : Labels L n δ g)
    {E : List (Fin n × Fin n)} {m : ℕ} (he : rank (word M g E) = m)
    (C : List (Fin n × Fin n)) (σ : Fin n → Fin n) (hc : Reorder δ E C σ m) :
    Pattern L δ C := by
  obtain ⟨hin,hs,hw,hd,hu,hr⟩ := hc
  have hh := rank_inj (by simp [word]) (he.trans hr.symm)
  have hp (i j : Fin n) (hlt : i < j) : M.Adj (g i) (g j) ↔ linked C (σ i) (σ j) = true := by
    have hz : adjBit M g i j = linked C (σ i) (σ j) :=
      List.map_eq_map_iff.mp hh (i,j) (hu i j hlt)
    rw [← hz,adjBit_eq,bit_iff]
  let f := Equiv.ofBijective σ ⟨fun _ _ => hin _ _,hs⟩
  refine ⟨g ∘ f.symm,⟨h.inj.comp f.symm.injective,?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨i,rfl⟩ := h.all v hv
    exact ⟨f i,by simp⟩
  · intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    simp only [Function.comp_apply,Equiv.symm_apply_apply,h.val]
    exact hw j
  intro i j
  obtain ⟨a,rfl⟩ := f.surjective i
  obtain ⟨b,rfl⟩ := f.surjective j
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rcases lt_trichotomy a b with ht|rfl|ht
  · exact hp a b ht
  · simp [hd,M.adj_irrefl]
  · have hsym : linked C (f a) (f b) = linked C (f b) (f a) := by simp [linked,or_comm]
    rw [hsym,← show M.Adj (g b) (g a) ↔ linked C (f b) (f a) = true from hp b a ht]
    exact ⟨M.adj_symm,M.adj_symm⟩

#print axioms Labels.reorder

def c₆ : List (Fin 6 × Fin 6) := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]
def theta₆ := (0,3) :: c₆

variable [Fintype V] [Fintype I] [Fintype W] (H : L.Tight)

include H in
theorem six_shapes (hp : posExcess L.defect = 6) (hb : NoBiclique L) :
    Pattern L false c₆ ∨ Pattern L false theta₆ := by
  have hp' : 4 ≤ posExcess L.defect := by omega
  obtain ⟨n,δ,g,h,_,hm⟩ := labels_exist H hp'
  cases δ
  · have hn : n = 6 := by simp at hm; omega
    subst n
    obtain ⟨f,hf⟩ := h.best edges6
    have e := check60 H hf hp' hb
    simp only [masks60,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e|e
    · exact .inl (hf.1.reorder e c₆ ![0,1,5,2,4,3] (by decide))
    · exact .inr (hf.1.reorder e theta₆ ![0,3,1,5,2,4] (by decide))
  · have hn : n = 5 := by simp at hm; omega
    subst n
    obtain ⟨f,hf⟩ := h.best edges5
    exact (List.not_mem_nil (check51 H hf hp' hb)).elim

#print axioms six_shapes


def p₅ : List (Fin 5 × Fin 5) := [(0,1),(1,2),(2,3),(3,4)]
def c₅ := (4,0) :: p₅
def square₅ : List (Fin 5 × Fin 5) := [(0,1),(1,2),(2,3),(3,0)]
def leaf₅ := (0,4) :: square₅
def c₄ : List (Fin 4 × Fin 4) := [(0,1),(1,2),(2,3),(3,0)]

include H in
theorem five_shapes (hp : posExcess L.defect = 5) (hb : NoBiclique L) :
    Pattern L false p₅ ∨ Pattern L false c₅ ∨ Pattern L false square₅ ∨
    Pattern L false leaf₅ ∨ Pattern L true c₄ := by
  have hp' : 4 ≤ posExcess L.defect := by omega
  obtain ⟨n,δ,g,h,_,hm⟩ := labels_exist H hp'
  cases δ
  · have hn : n = 5 := by simp at hm; omega
    subst n
    obtain ⟨f,hf⟩ := h.best edges5
    have e := check50 H hf hp' hb
    simp only [masks50,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e|e|e|e|e|e
    · exact .inl (hf.1.reorder e p₅ ![1,2,0,3,4] (by decide))
    · exact .inl (hf.1.reorder e p₅ ![2,1,3,0,4] (by decide))
    · exact .inr (.inl (hf.1.reorder e c₅ ![0,1,4,2,3] (by decide)))
    · exact .inr (.inr (.inl (hf.1.reorder e square₅ ![0,1,3,2,4] (by decide))))
    · exact .inr (.inr (.inr (.inl (hf.1.reorder e leaf₅ ![1,0,2,3,4] (by decide)))))
    · exact .inr (.inr (.inr (.inl (hf.1.reorder e leaf₅ ![0,1,3,4,2] (by decide)))))
  · have hn : n = 4 := by simp at hm; omega
    subst n
    obtain ⟨f,hf⟩ := h.best edges4
    have e := check41 H hf hp'
    simp only [masks41,List.mem_singleton] at e
    exact .inr (.inr (.inr (.inr (hf.1.reorder e c₄ ![0,1,3,2] (by decide)))))

#print axioms five_shapes

def matching₄ : List (Fin 4 × Fin 4) := [(0,1),(2,3)]
def shortPath₄ : List (Fin 4 × Fin 4) := [(0,1),(0,2)]
def p₄ : List (Fin 4 × Fin 4) := [(0,1),(1,2),(2,3)]
def star₄ : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3)]
def endDouble : List (Fin 3 × Fin 3) := [(0,1),(1,2)]
def middleDouble : List (Fin 3 × Fin 3) := [(0,1),(0,2)]

include H in
theorem four_shapes (hp : posExcess L.defect = 4) :
    Pattern L false matching₄ ∨ Pattern L false shortPath₄ ∨ Pattern L false p₄ ∨
    Pattern L false c₄ ∨ Pattern L false star₄ ∨
    Pattern L true endDouble ∨ Pattern L true middleDouble := by
  have hp' : 4 ≤ posExcess L.defect := hp.ge
  obtain ⟨n,δ,g,h,_,hm⟩ := labels_exist H hp'
  cases δ
  · have hn : n = 4 := by simp at hm; omega
    subst n
    obtain ⟨f,hf⟩ := h.best edges4
    have e := check40 H hf hp'
    simp only [masks40,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e|e|e|e|e
    · exact .inl (hf.1.reorder e matching₄ id (by decide))
    · exact .inr (.inl (hf.1.reorder e shortPath₄ id (by decide)))
    · exact .inr (.inr (.inl (hf.1.reorder e p₄ ![1,2,0,3] (by decide))))
    · exact .inr (.inr (.inr (.inl (hf.1.reorder e c₄ ![0,1,3,2] (by decide)))))
    · exact .inr (.inr (.inr (.inr (.inl (hf.1.reorder e star₄ id (by decide))))))
  · have hn : n = 3 := by simp at hm; omega
    subst n
    obtain ⟨f,hf⟩ := h.best edges3
    have e := check31 H hf hp'
    simp only [masks31,List.mem_cons,List.not_mem_nil,or_false] at e
    right; right; right; right; right
    rcases e with e|e
    · exact .inl (hf.1.reorder e endDouble id (by decide))
    · exact .inr (hf.1.reorder e middleDouble id (by decide))

#print axioms four_shapes

end Walls
end
end ErdosOlerCore.Delaunay
