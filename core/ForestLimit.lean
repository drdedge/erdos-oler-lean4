import OccupiedForest
import VacancyReductionFinal

/-!
# Canonical cell assignments for limiting packings

Assign every off-lattice site to one elementary cell before pruning.
Points on common sides belong to the up cell. The surviving faces inherit
the same distinct owners, so the strict shared-edge budget applies to every
nonempty subfamily, including those selected after pruning.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
open Finset
variable {m n : ℕ} {X Y : Fin m → ℝ} {g : Pattern m}

theorem LimitTest.position_family (Z : LimitTest n X Y g)
    (hn : (islands X Y).Nonempty) :
    ∃ (A : Finset Face) (owner : Face → Fin m) (f b : Face → ℝ),
      A.card = (islands X Y).card ∧
      (∀ t ∈ A, cornersOf t ⊆ vacancies n X Y) ∧
      (∀ u ∈ islands X Y, ∃ t ∈ A, InFace (X u) (Y u) t.1 t.2.1 t.2.2) ∧
      Set.InjOn owner A ∧
      (∀ t ∈ A, owner t ∈ islands X Y ∧
        FacePosition (X (owner t)) (Y (owner t)) t.1 t.2.1 t.2.2 (f t) (b t)) := by
  classical
  have ex (u) (hu : u ∈ islands X Y) : ∃ (t : Face) (a b : ℝ),
      cornersOf t ⊆ vacancies n X Y ∧
      FacePosition (X u) (Y u) t.1 t.2.1 t.2.2 a b := by
    obtain ⟨i,j,o,hb,a,b,h⟩ := grid_position (Z.inside u) ((mem_islands u).mp hu)
    exact ⟨(i,j,o),a,b,Z.face_empty hu hb h.face,h⟩
  choose! T d e hs hp using ex
  have inj : Set.InjOn T (islands X Y) := by
    intro i hi j hj eq
    by_contra ne
    have h := (hp i hi).face
    rw [eq] at h
    exact (not_lt_of_ge (Z.sep i j ne)) (h.close (hp j hj).face ((mem_islands i).mp hi))
  let A := (islands X Y).image T
  have inv (t) (ht : t ∈ A) : ∃ u ∈ islands X Y, T u = t := mem_image.mp ht
  let : Nonempty (Fin m) := ⟨hn.choose⟩
  choose! owner mem right using inv
  refine ⟨A,owner,d ∘ owner,e ∘ owner,card_image_of_injOn inj,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact hs u hu
  · exact fun u hu => ⟨T u,mem_image_of_mem T hu,(hp u hu).face⟩
  · intro t ht s hs' eq
    exact (right t ht).symm.trans ((congrArg T eq).trans (right s hs'))
  · intro t ht
    have h := hp (owner t) (mem t ht)
    rw [right t ht] at h
    exact ⟨mem t ht,h⟩
#print axioms LimitTest.position_family

def ForestCore (n : ℕ) (X Y : Fin m → ℝ) : Prop :=
  ∃ W ⊆ vacancies n X Y, ∃ B : Finset Face,
    8 ≤ W.card ∧ W.card ≤ B.card + 1 ∧ B.card ≤ (islands X Y).card ∧
    (∀ t ∈ B, cornersOf t ⊆ W) ∧
    (∀ p ∈ W, 2 ≤ (B.filter fun t => p ∈ cornersOf t).card ∧
      (B.filter fun t => p ∈ cornersOf t).card ≤ 5) ∧
    (∃ (owner : Face → Fin m) (f b : Face → ℝ), Set.InjOn owner B ∧
      ∀ t ∈ B, owner t ∈ islands X Y ∧
        FacePosition (X (owner t)) (Y (owner t)) t.1 t.2.1 t.2.2 (f t) (b t)) ∧
    (∀ C ⊆ B, C.Nonempty → (bridges C).card < C.card)

theorem LimitTest.forest_core (Z : LimitTest n X Y g)
    (hm : m+1 = (n+1)*(n+2)/2) (hn : (islands X Y).Nonempty) :
    ForestCore n X Y := by
  classical
  obtain ⟨A,owner,f,b,hA,ha,hf,inj,pos⟩ := Z.position_family hn
  have hV := Z.vacancy_bound hm
  have ne : A.Nonempty := card_pos.mp (by rw [hA]; exact card_pos.mpr hn)
  obtain ⟨W,hw,B,hb,bne,bsize,inc,lo⟩ :=
    prune_faces (vacancies n X Y) A ha ne (by omega)
  have cap (p) : (B.filter fun t => p ∈ cornersOf t).card ≤ 5 :=
    (card_le_card (filter_subset_filter _ hb)).trans (Z.face_capacity hA hf p)
  have large : 8 ≤ W.card := by
    by_contra! h
    have six : 6 ≤ B.card := by
      by_contra! hs
      have := small_cells (V := W) (by omega) inc bne
      omega
    obtain ⟨p,allp⟩ := seven_cells (V := W) (by omega) inc six
    have he : (B.filter fun t => p ∈ cornersOf t) = B := filter_eq_self.mpr allp
    have := cap p
    rw [he] at this
    omega

  refine ⟨W,hw,B,large,bsize,(card_le_card hb).trans hA.le,inc,
    fun p hp => ⟨lo p hp,cap p⟩,⟨owner,f,b,?_,fun t ht => pos t (hb ht)⟩,?_⟩
  · exact fun _ ht _ hu => inj (hb ht) (hb hu)
  · intro C hC ne
    apply occupied_forest ne (X ∘ owner) (Y ∘ owner) f b
    · exact fun t ht => (pos t (hb (hC ht))).2
    · intro t ht u hu hne
      exact Z.sep _ _ (fun eq => hne (inj (hb (hC ht)) (hb (hC hu)) eq))
#print axioms LimitTest.forest_core

def ForestTest (k m : ℕ) : Prop :=
  6 ≤ k ∧ m = k*(k+1)/2-1 ∧
  ∃ (X Y : Fin m → ℝ) (g : Pattern m) (p q r : Fin m),
    7 ≤ (islands X Y).card ∧ ForestCore (k-1) X Y ∧
    Thin k g ∧ MarkedRadial ((k:ℝ)-1) X Y g ∧ DenseDefect X Y g ∧
    Nonempty (LimitTest ((k:ℝ)-1) X Y g) ∧
    (∀ e ∈ g.2.2.2, e.1 < e.2) ∧
    p ∈ g.1 ∧ p ∈ g.2.1 ∧ q ∈ g.1 ∧ q ∈ g.2.2.1 ∧
    r ∈ g.2.1 ∧ r ∈ g.2.2.1 ∧
    ∀ S : Finset (Fin m), (∀ i, i = p ∨ i = q ∨ i = r → i ∉ S) →
      2*S.card ≤ rows g S

theorem forest_of_failure (h : ¬ OMA.R_wp_erdos_oler_conjecture_R1.H3) :
    ∃ k m : ℕ, ForestTest k m := by
  obtain ⟨k,m,hk,hm,X,Y,g,p,q,r,thin,rad,dense,⟨Z⟩,rest⟩ := defect_of_failure h
  have hZ : LimitTest (↑(k-1 : ℕ)) X Y g := by
    rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
    exact Z
  have size : m+1 = (k-1+1)*(k-1+2)/2 := by
    rw [show k-1+1 = k by omega,show k-1+2 = k+1 by omega]
    have hmul : 2 ≤ k*(k+1) := by nlinarith
    omega
  have ne : (islands X Y).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) dense.1)
  exact ⟨k,m,hk,hm,X,Y,g,p,q,r,hZ.seven_sites size ne,hZ.forest_core size ne,
    thin,rad,dense,⟨Z⟩,rest⟩
#print axioms forest_of_failure

theorem reduce_to_forest (h : ∀ k m, ¬ ForestTest k m) :
    OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  by_contra bad
  obtain ⟨k,m,test⟩ := forest_of_failure bad
  exact h k m test
#print axioms reduce_to_forest
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal
