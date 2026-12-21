import StaticLimit

/-!
# Internal contacts forced by sparse external constraints

Retain all wall rows, but remove the contacts internal to S before
counting the rows incident with each individual vertex of S.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m : ℕ}

def externalRows (g : Pattern m) (S : Finset (Fin m)) (i : Fin m) : ℕ :=
  rows (g.1,g.2.1,g.2.2.1,g.2.2.2.filter fun e => ¬(e.1 ∈ S ∧ e.2 ∈ S)) {i}

theorem wall_cover (S A : Finset (Fin m)) :
    (S ∩ A).card ≤ ∑ i ∈ S, (({i} : Finset (Fin m)) ∩ A).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := S)
      (t := fun i => ({i} : Finset (Fin m)) ∩ A))
    intro j hj
    obtain ⟨hs,ha⟩ := mem_inter.mp hj
    exact mem_biUnion.mpr ⟨j,hs,mem_inter.mpr ⟨mem_singleton_self _,ha⟩⟩
#print axioms wall_cover

theorem cover_sum_card {α β : Type} [DecidableEq β] (S : Finset α)
    (G : Finset β) (T : α → Finset β) (h : ∀ e ∈ G, ∃ i ∈ S, e ∈ T i) :
    G.card ≤ ∑ i ∈ S, (T i).card :=
  (card_le_card (show G ⊆ S.biUnion T from fun e he =>
    mem_biUnion.mpr (h e he))).trans card_biUnion_le
#print axioms cover_sum_card

theorem edge_cover (S : Finset (Fin m)) (G : Finset (Fin m × Fin m)) :
    (G.filter fun e => e.1 ∈ S ∨ e.2 ∈ S).card ≤
      ∑ i ∈ S, (G.filter fun e => e.1 ∈ ({i} : Finset (Fin m)) ∨
        e.2 ∈ ({i} : Finset (Fin m))).card := by
  refine cover_sum_card _ _ _ ?_
  intro e he
  obtain ⟨hg,hs|hs⟩ := mem_filter.mp he
  · exact ⟨e.1,hs,mem_filter.mpr ⟨hg,.inl (mem_singleton_self _)⟩⟩
  · exact ⟨e.2,hs,mem_filter.mpr ⟨hg,.inr (mem_singleton_self _)⟩⟩
#print axioms edge_cover

theorem singleton_row_cover (g : Pattern m) (S : Finset (Fin m)) :
    rows g S ≤ ∑ i ∈ S, rows g {i} := by
  unfold rows
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (wall_cover S g.1)
    (wall_cover S g.2.1)) (wall_cover S g.2.2.1)) (edge_cover S g.2.2.2)
#print axioms singleton_row_cover

theorem rows_internal_external (g : Pattern m) (S : Finset (Fin m)) :
    rows g S ≤ (g.2.2.2.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card +
      ∑ i ∈ S, externalRows g S i := by
  let E := g.2.2.2.filter fun e => e.1 ∈ S ∨ e.2 ∈ S
  let P := fun e : Fin m × Fin m => e.1 ∈ S ∧ e.2 ∈ S
  let G : Pattern m := (g.1,g.2.1,g.2.2.1,g.2.2.2.filter fun e => ¬P e)
  have h₁ : E.filter P = g.2.2.2.filter P := by
    ext e
    simp only [E,P,mem_filter]
    tauto
  have h₂ : E.filter (fun e => ¬P e) =
      G.2.2.2.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S) := by
    ext e
    simp only [E,G,mem_filter]
    tauto
  have h := card_filter_add_card_filter_not (s := E) P
  rw [h₁,h₂] at h
  refine le_trans ?_ (Nat.add_le_add (le_refl ((g.2.2.2.filter P).card)) (singleton_row_cover G S))
  unfold rows
  change _ + E.card ≤ _
  rw [← h]
  dsimp only [G]
  omega
#print axioms rows_internal_external

theorem internal_count {g : Pattern m} {S : Finset (Fin m)}
    (h : 2*S.card ≤ rows g S) (he : ∀ i ∈ S, externalRows g S i ≤ 1) :
    S.card ≤ (g.2.2.2.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card := by
  have hs : ∑ i ∈ S, externalRows g S i ≤ S.card := by
    simpa using (sum_le_sum he : ∑ i ∈ S, externalRows g S i ≤ ∑ _i ∈ S, 1)
  have hr := rows_internal_external g S
  omega
#print axioms internal_count

theorem external_le_one {g : Pattern m} {S : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ S) (ord : ∀ e ∈ g.2.2.2, e.1 < e.2)
    (bl : i ∈ g.1 → i ∉ g.2.1) (br : i ∈ g.1 → i ∉ g.2.2.1)
    (lr : i ∈ g.2.1 → i ∉ g.2.2.1)
    (wall : ∀ j, j ∉ S → ((i,j) ∈ g.2.2.2 ∨ (j,i) ∈ g.2.2.2) →
      i ∉ g.1 ∧ i ∉ g.2.1 ∧ i ∉ g.2.2.1)
    (unique : ∀ j, j ∉ S → ((i,j) ∈ g.2.2.2 ∨ (j,i) ∈ g.2.2.2) →
      ∀ k, k ∉ S → ((i,k) ∈ g.2.2.2 ∨ (k,i) ∈ g.2.2.2) → j = k) :
    externalRows g S i ≤ 1 := by
  let E := (g.2.2.2.filter fun e => ¬(e.1 ∈ S ∧ e.2 ∈ S)).filter fun e =>
    e.1 ∈ ({i} : Finset (Fin m)) ∨ e.2 ∈ ({i} : Finset (Fin m))
  have out (e) (he : e ∈ E) :
      ∃ j, j ∉ S ∧ ((i,j) ∈ g.2.2.2 ∨ (j,i) ∈ g.2.2.2) ∧
        (e = (i,j) ∧ i < j ∨ e = (j,i) ∧ j < i) := by
    rcases e with ⟨j,k⟩
    simp only [E,mem_filter,mem_singleton] at he
    rcases he with ⟨⟨hg,hn⟩,rfl|rfl⟩
    · exact ⟨k,fun h => hn ⟨hi,h⟩,.inl hg,.inl ⟨rfl,ord _ hg⟩⟩
    · exact ⟨j,fun h => hn ⟨h,hi⟩,.inr hg,.inr ⟨rfl,ord _ hg⟩⟩
  have he : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro e h f h'
    obtain ⟨j,hj,ej,oj⟩ := out e h
    obtain ⟨k,hk,ek,ok⟩ := out f h'
    obtain rfl := unique j hj ej k hk ek
    rcases oj with ⟨rfl,a⟩|⟨rfl,a⟩ <;> rcases ok with ⟨rfl,b⟩|⟨rfl,b⟩
    · rfl
    · exact (lt_asymm a b).elim
    · exact (lt_asymm a b).elim
    · rfl
  change (({i} : Finset (Fin m)) ∩ g.1).card + ({i} ∩ g.2.1).card +
    ({i} ∩ g.2.2.1).card + E.card ≤ 1
  have cnt (A : Finset (Fin m)) : ({i} ∩ A).card = if i ∈ A then 1 else 0 := by
    rw [singleton_inter]; split <;> simp
  rw [cnt,cnt,cnt]
  rcases E.eq_empty_or_nonempty with h|⟨e,h⟩
  · rw [h,card_empty]
    split_ifs <;> norm_num <;> tauto
  · obtain ⟨j,hj,ej,_⟩ := out e h
    obtain ⟨h1,h2,h3⟩ := wall j hj ej
    simpa [h1,h2,h3] using he
#print axioms external_le_one
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
