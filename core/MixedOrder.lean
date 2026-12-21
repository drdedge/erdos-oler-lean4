import MixedCount

/-!
## A simultaneous order certificate

Choose one endpoint per seam. Its face and opposite vertex are both
private among seams at the same or smaller rank. In particular, the
chosen faces and the chosen apices form two simultaneous injections.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset

def conflictAt (e : Seam) (b : Bool) (r : Seam) (c : Bool) : Prop :=
  (slot (e,b)).1 = (slot (r,c)).1 ∨ seamTip e b = seamTip r c

def OrderedEnds (B : Finset Seam) (side : Seam → Bool) (rank : Seam → ℕ) : Prop :=
  ∀ e ∈ B, ∀ r ∈ B, ∀ c, conflictAt e (side e) r c →
    (e,side e) = (r,c) ∨ rank e < rank r

theorem mixed_order {A : Finset Face}
    (x y f g : Face → ℝ)
    (h : ∀ t ∈ A, FacePosition (x t) (y t) t.1 t.2.1 t.2.2 (f t) (g t))
    (sep : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → 1 ≤ (x t-x u)^2+(y t-y u)^2)
    {B : Finset Seam} (sub : B ⊆ bridges A) :
    ∃ (side : Seam → Bool) (rank : Seam → ℕ),
      (∀ e ∈ B, rank e < B.card) ∧ Set.InjOn rank B ∧ OrderedEnds B side rank := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases ne : B.Nonempty
    · obtain ⟨e,he,b,priv⟩ := mixed_leaf x y f g h sep sub ne
      obtain ⟨s,k,lt,inj,ordered⟩ :=
        ih (B.erase e) (erase_ssubset he) ((erase_subset e B).trans sub)
      let S (r : Seam) := if r = e then b else s r
      let K (r : Seam) := if r = e then (B.erase e).card else k r
      have step := card_lt_card (erase_ssubset he)
      have low (r : Seam) (hr : r ∈ B) (nr : r ≠ e) : K r < (B.erase e).card := by
        simpa only [K,ite_eq_right nr] using lt r (mem_erase.mpr ⟨nr,hr⟩)
      have top : K e = (B.erase e).card := ite_eq_left rfl
      refine ⟨S,K,?_,?_,?_⟩
      · intro r hr
        by_cases nr : r = e
        · rw [nr,top]
          exact step
        · exact (low r hr nr).trans step
      · intro r hr t ht eq
        by_cases nr : r = e
        · by_contra diff
          subst r
          exact (low t ht (Ne.symm diff)).ne (eq.symm.trans top)
        by_cases nt : t = e
        · subst t
          exact ((low r hr nr).ne (eq.trans top)).elim
        exact inj (mem_erase.mpr ⟨nr,hr⟩) (mem_erase.mpr ⟨nt,ht⟩)
          (by simpa only [K,ite_eq_right nr,ite_eq_right nt] using eq)
      · intro r hr t ht c conf
        by_cases nr : r = e
        · subst r
          simp only [S,ite_eq_left rfl] at conf ⊢
          exact .inl (priv t ht c conf)
        by_cases nt : t = e
        · subst t
          exact .inr (show K r < K e by rw [top]; exact low r hr nr)
        simp only [S,K,ite_eq_right nr,ite_eq_right nt] at conf ⊢
        exact ordered r (mem_erase.mpr ⟨nr,hr⟩) t (mem_erase.mpr ⟨nt,ht⟩) c conf
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _ => true,fun _ => 0,by simp,by simp,by simp [OrderedEnds]⟩
#print axioms mixed_order

theorem OrderedEnds.unique {B : Finset Seam} {side : Seam → Bool} {rank : Seam → ℕ}
    (ord : OrderedEnds B side rank) {e r : Seam} (he : e ∈ B) (hr : r ∈ B)
    (conf : conflictAt e (side e) r (side r)) : e = r := by
  have sym : conflictAt r (side r) e (side e) := conf.imp Eq.symm Eq.symm
  rcases ord e he r hr _ conf with eq|lt
  · exact congrArg Prod.fst eq
  rcases ord r hr e he _ sym with eq|gt
  · exact congrArg Prod.fst eq.symm
  exact (lt_asymm lt gt).elim
#print axioms OrderedEnds.unique

theorem OrderedEnds.injections {B : Finset Seam} {side : Seam → Bool} {rank : Seam → ℕ}
    (ord : OrderedEnds B side rank) :
    Set.InjOn (fun e => (slot (e,side e)).1) B ∧
    Set.InjOn (fun e => seamTip e (side e)) B :=
  ⟨fun _ he _ hr eq => ord.unique he hr (.inl eq),
   fun _ he _ hr eq => ord.unique he hr (.inr eq)⟩
#print axioms OrderedEnds.injections

/-- The top rank in any nonempty subfamily certifies the mixed peeling rule. -/
theorem OrderedEnds.peel {B : Finset Seam} {side : Seam → Bool} {rank : Seam → ℕ}
    (ord : OrderedEnds B side rank) {C : Finset Seam} (sub : C ⊆ B) (ne : C.Nonempty) :
    ∃ e ∈ C, ∀ r ∈ C, ∀ c, conflictAt e (side e) r c → (e,side e) = (r,c) := by
  obtain ⟨e,he,top⟩ := C.exists_max_image rank ne
  exact ⟨e,he,fun r hr c eq =>
    (ord e (sub he) r (sub hr) c eq).resolve_right (not_lt.mpr (top r hr))⟩
#print axioms OrderedEnds.peel

/-- At the lowest rank the unused end contributes both a new face and a
new apex, even if faces and apices are counted against different seams. -/
theorem OrderedEnds.spare {B : Finset Seam} {side : Seam → Bool} {rank : Seam → ℕ}
    (ord : OrderedEnds B side rank) {C : Finset Seam} (sub : C ⊆ B) (ne : C.Nonempty) :
    ∃ e ∈ C, (slot (e,!(side e))).1 ∉ C.image (fun r => (slot (r,side r)).1) ∧
      seamTip e (!(side e)) ∉ C.image (fun r => seamTip r (side r)) := by
  obtain ⟨e,he,bot⟩ := C.exists_min_image rank ne
  have avoid (r) (hr : r ∈ C) (conf : conflictAt r (side r) e (!(side e))) : False := by
    have eq := (ord r (sub hr) e (sub he) _ conf).resolve_right (not_lt.mpr (bot r hr))
    obtain ⟨rfl,bad⟩ := Prod.mk.inj eq
    cases hs : side r <;> simp [hs] at bad
  refine ⟨e,he,?_,?_⟩
  · intro mem
    obtain ⟨r,hr,eq⟩ := mem_image.mp mem
    exact avoid r hr (.inl eq)
  · intro mem
    obtain ⟨r,hr,eq⟩ := mem_image.mp mem
    exact avoid r hr (.inr eq)
#print axioms OrderedEnds.spare
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
