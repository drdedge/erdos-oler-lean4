import CellForest

/-!
# Counting obstructed lattice lines using all occupied faces

Encode an edge by its initial vertex and its axis. One slot on each
represented line is always free, at its final vacant lattice point.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

abbrev AxisSlot := (ℕ × ℕ) × Fin 3

def lineIndex (p : AxisSlot) : ℕ :=
  if p.2 = 0 then p.1.1+p.1.2 else if p.2 = 1 then p.1.1 else p.1.2

def originSlot (z : Face × Fin 3) : AxisSlot :=
  let i := z.1.1
  let j := z.1.2.1
  let up := z.1.2.2
  if z.2 = 0 then ((i,j+1),z.2)
  else if z.2 = 1 then ((if up then i else i+1,j),z.2)
  else ((i,if up then j else j+1),z.2)

def faceSlots (A : Finset Face) : Finset (Face × Fin 3) :=
  (A ×ˢ univ) \ (bridges A).image (fun e => (e.1.2,e.2))

lemma origin_inj (A : Finset Face) :
    Set.InjOn originSlot ↑(faceSlots A) := by
  rintro ⟨⟨i,j,u⟩,r⟩ ht ⟨⟨k,l,v⟩,q⟩ hs he
  obtain ⟨ht,nt⟩ := mem_sdiff.mp ht
  obtain ⟨hs,ns⟩ := mem_sdiff.mp hs
  have ht' := (mem_product.mp ht).1
  have hs' := (mem_product.mp hs).1
  have er : r = q := by
    have h := congrArg Prod.snd he
    fin_cases r <;> fin_cases q <;> simp [originSlot] at h ⊢
  subst q
  cases u <;> cases v
  · fin_cases r <;> simp [originSlot] at he ⊢ <;> omega
  · exfalso
    apply nt
    refine mem_image.mpr ⟨(((k,l,true),(i,j,false)),r),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_product.mpr ⟨hs',ht'⟩,mem_univ _⟩,rfl,rfl,?_⟩,rfl⟩
    fin_cases r <;> simp [originSlot] at he ⊢ <;> omega
  · exfalso
    apply ns
    refine mem_image.mpr ⟨(((i,j,true),(k,l,false)),r),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_product.mpr ⟨ht',hs'⟩,mem_univ _⟩,rfl,rfl,?_⟩,rfl⟩
    fin_cases r <;> simp [originSlot] at he ⊢ <;> omega
  · fin_cases r <;> simp [originSlot] at he ⊢ <;> omega
#print axioms origin_inj

lemma origin_advances (t : Face) (r : Fin 3) :
    (originSlot (t,r)).1 ∈ cornersOf t ∧
    ∃ p ∈ cornersOf t, lineIndex (p,r) = lineIndex (originSlot (t,r)) ∧
      2*(originSlot (t,r)).1.1+(originSlot (t,r)).1.2 < 2*p.1+p.2 := by
  obtain ⟨i,j,u⟩ := t
  cases u <;> fin_cases r <;> simp [cornersOf,cell,originSlot,lineIndex] <;> omega
#print axioms origin_advances

theorem axis_budget (A : Finset Face) (V : Finset (ℕ × ℕ))
    (inc : ∀ t ∈ A, cornersOf t ⊆ V) :
    ((V ×ˢ (univ : Finset (Fin 3))).image lineIndex).card + 3*A.card ≤
       3*V.card + (bridges A).card := by
  let U := V ×ˢ (univ : Finset (Fin 3))
  let E := (faceSlots A).image originSlot
  have sub : E ⊆ U := by
    intro p hp
    obtain ⟨⟨t,r⟩,h,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨inc t (mem_product.mp (mem_sdiff.mp h).1).1
      (origin_advances t r).1,mem_univ _⟩
  have free : U.image lineIndex ⊆ (U \ E).image lineIndex := by
    intro n hn
    let T := U.filter fun p => lineIndex p = n
    obtain ⟨p,hp,ep⟩ := mem_image.mp hn
    have ne : T.Nonempty := ⟨p,mem_filter.mpr ⟨hp,ep⟩⟩
    obtain ⟨q,hq,maxq⟩ := T.exists_max_image (fun p => 2*p.1.1+p.1.2) ne
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    refine mem_image.mpr ⟨q,mem_sdiff.mpr ⟨hq,?_⟩,eq⟩
    intro h
    obtain ⟨⟨t,r⟩,ht,rfl⟩ := mem_image.mp h
    obtain ⟨v,hv,e,lt⟩ := (origin_advances t r).2
    exact lt.not_ge (maxq (v,r) (mem_filter.mpr ⟨mem_product.mpr
      ⟨inc t (mem_product.mp (mem_sdiff.mp ht).1).1 hv,mem_univ _⟩,e.trans eq⟩))
  have b := (card_le_card free).trans card_image_le
  have s := card_sdiff_add_card_eq_card sub
  have e : E.card = (faceSlots A).card := card_image_of_injOn (origin_inj A)
  have l : (A ×ˢ (univ : Finset (Fin 3))).card ≤ (faceSlots A).card + (bridges A).card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)
  have u : U.card = V.card*3 := by simp [U]
  rw [card_product,card_univ,Fintype.card_fin] at l
  change (U.image lineIndex).card + _ ≤ _
  omega
#print axioms axis_budget

theorem forest_dirty_cover (D : ℕ) [NeZero D] (A : Finset Face) (V : Finset (ℕ × ℕ))
    (inc : ∀ t ∈ A, cornersOf t ⊆ V) (size : V.card ≤ A.card + 1)
    (forest : (bridges A).card < A.card) :
    ∃ B : Finset (ZMod D), B.card ≤ 2 * (V.card+1) ∧ ∀ t : ZMod D, t ∉ B →
      ∀ i j : ℕ, (i=t.val ∨ j=t.val ∨ i+j=t.val ∨
        i=D-t.val ∨ j=D-t.val ∨ i+j=D-t.val) → (i,j) ∉ V := by
  let L := (V ×ˢ (univ : Finset (Fin 3))).image lineIndex
  have b := axis_budget A V inc
  change L.card + _ ≤ _ at b
  let M := L ∪ L.image (fun i => D-i)
  have c : M.card ≤ 2 * (V.card+1) := by
    have h : M.card ≤ L.card + L.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    omega
  refine ⟨M.image (fun t : ℕ => (t : ZMod D)),card_image_le.trans c,?_⟩
  intro t ht i j e hv
  apply ht
  refine mem_image.mpr ⟨t.val,?_,ZMod.natCast_zmod_val t⟩
  have l (n) (hn : n=i ∨ n=j ∨ n=i+j) : n ∈ L := by
    rcases hn with rfl|rfl|rfl
    · exact mem_image.mpr ⟨((_,_),1),mem_product.mpr ⟨hv,mem_univ _⟩,rfl⟩
    · exact mem_image.mpr ⟨((_,_),2),mem_product.mpr ⟨hv,mem_univ _⟩,rfl⟩
    · exact mem_image.mpr ⟨((_,_),0),mem_product.mpr ⟨hv,mem_univ _⟩,rfl⟩
  apply mem_union.mpr
  by_cases pos : t.val=i ∨ t.val=j ∨ t.val=i+j
  · exact .inl (l _ pos)
  have ht' := t.val_lt
  exact .inr (mem_image.mpr ⟨D-t.val,l _ (by omega),by omega⟩)
#print axioms forest_dirty_cover
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
