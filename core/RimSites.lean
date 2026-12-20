import QuadCenters
import CycleExterior

namespace ErdosOlerCore.Delaunay
noncomputable section
open Mesh
open scoped Classical
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
variable {k : ℕ} [NeZero k]

namespace Belt
namespace Filling
variable {B : Belt M k} (F : Filling B)
variable [Fintype T] [DecidableEq V]

def corners (v : V) :=
  Finset.univ.filter (fun c : T × Fin 3 => M.p c = v ∧ F.u c.1 ≠ 0)

def q (v : V) := (F.corners v).card

theorem mem_corners (v : V) (c : T × Fin 3) :
    c ∈ F.corners v ↔ M.p c = v ∧ F.u c.1 ≠ 0 := by simp [corners]

#print axioms mem_corners

variable [Fintype V]

theorem corners_count : ∑ v, F.q v = 3 * F.triangles.card := by
  have he (v) : F.q v = ∑ c : T × Fin 3, if F.u c.1 ≠ 0 then
      (if M.p c = v then 1 else 0 : ℕ) else 0 := by
    have eq := Finset.sum_boole (R := ℕ) (fun c : T × Fin 3 => M.p c = v ∧ F.u c.1 ≠ 0) Finset.univ
    rw [Nat.cast_id] at eq
    rw [q,corners,← eq]
    refine Finset.sum_congr rfl ?_
    intro c _
    split_ifs <;> grind
  simp only [he]
  rw [Finset.sum_comm]
  have hh (c : T × Fin 3) :
      (∑ v : V, if F.u c.1 ≠ 0 then (if M.p c = v then 1 else 0 : ℕ) else 0) =
      (if F.u c.1 ≠ 0 then 1 else 0) := by
    by_cases h : F.u c.1 = 0 <;> simp [h]
  simp_rw [hh]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three,Finset.sum_add_distrib]
  simp only [triangles,Finset.sum_boole,Nat.cast_id]
  omega

#print axioms corners_count


theorem split_count :
    (∑ i, F.q (B.p i)) + (∑ v ∈ F.inner, F.q v) = 3*F.triangles.card := by
  have hd : Disjoint B.rim F.inner :=
    Finset.disjoint_left.mpr fun v hv hi => ((F.inner_iff _).mp hi).1 hv
  have he : (∑ i, F.q (B.p i)) = ∑ v ∈ B.rim, F.q v := by
    refine Finset.sum_bij (fun i _ => B.p i) ?_ ?_ ?_ ?_
    · exact fun i _ => (B.mem_rim _).mpr ⟨i,rfl⟩
    · exact fun _ _ _ _ e => B.inj e
    · intro v hv
      obtain ⟨i,rfl⟩ := (B.mem_rim _).mp hv
      exact ⟨i,Finset.mem_univ _,rfl⟩
    · exact fun _ _ => rfl
  rw [← F.corners_count,he]
  rw [← Finset.sum_union hd]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro v _ hv
  change (F.corners v).card = 0
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro c hc
  have hh := (F.mem_corners _ _).mp hc
  exact hv (Finset.mem_union_right _
    ((F.inner_iff _).mpr ⟨fun e => hv (Finset.mem_union_left _ e),c,hh⟩))

#print axioms split_count

variable [Fintype I] [Fintype W] (H : L.Tight)

include H in
theorem inner_corners {v : V} (h : v ∈ F.inner) : (F.q v : ℤ) = L.defect v + 6 := by
  have hq : F.corners v = Finset.univ.filter (fun c => M.p c = v) := by
    ext c
    simp only [mem_corners,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨And.left,fun e => ⟨e,F.inner_live H (e.symm ▸ h)⟩⟩
  rw [q,hq,Walls.defect,L.inner _ (F.full_star H h).1]
  norm_num

#print axioms inner_corners

include H in
theorem rim_total (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j) :
    (∑ i, F.q (B.p i)) ≤ 3*k-3 := by
  have hx : ((∑ v ∈ F.inner, F.q v : ℕ) : ℤ) =
      (∑ v ∈ F.inner, L.defect v) + F.inner.card * 6 := by
    rw [Nat.cast_sum]
    calc
      _ = ∑ v ∈ F.inner, (L.defect v + 6) :=
        Finset.sum_congr rfl fun v hv => F.inner_corners H hv
      _ = _ := by simp [Finset.sum_add_distrib]
  have he := F.euler_upper H cycle
  have hd := F.interior_weight H
  have hs := F.split_count
  omega

#print axioms rim_total
end Filling

end Belt
end
end ErdosOlerCore.Delaunay

namespace ErdosOlerCore.Delaunay
noncomputable section
open Mesh
open scoped Classical
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
variable {k : ℕ} [NeZero k]

namespace Belt

variable (B : Belt M k)

include B in
theorem advance_ne (i : Fin k) : i+1+1 ≠ i ∧ i+1+1+1 ≠ i := by
  have hw := B.wide
  have h (j : Fin k) : (j+1 : Fin k).val = if j.val + 1 < k then j.val+1 else 0 := by
    rw [Fin.val_add]
    change (j.val + 1%k)%k = _
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show j.val + 1 = k by omega,Nat.mod_self]
  simp only [Ne,Fin.ext_iff,h]
  split_ifs <;> omega

#print axioms advance_ne

theorem tip_not_rim (i : Fin k) {x : V} (h1 : M.Adj (B.p i) x)
    (h2 : M.Adj (B.p (i+1)) x) : x ∉ B.rim := by
  rintro hr
  obtain ⟨j,rfl⟩ := (B.mem_rim _).mp hr
  rcases (B.adj i j).mp h1 with hj|hj
  · rw [hj] at h2
    exact M.adj_irrefl _ h2
  rcases (B.adj (i+1) j).mp h2 with ht|ht
  · exact (B.advance_ne i).2 (by rw [ht,hj])
  · have hi := add_right_cancel ht
    subst j
    exact M.adj_irrefl _ h1

#print axioms tip_not_rim

namespace Filling
variable {B : Belt M k} (F : Filling B)

theorem side_face (i : Fin k) : ∃ c, F.u c.1 ≠ 0 ∧ Connects M c (B.p i) (B.p (i+1)) := by
  have h := (F.supported (B.e i)).mpr ((B.mem_edges _).mpr ⟨i,rfl⟩)
  have h1 (c : T × Fin 3) (he : M.edge c = B.e i) : Connects M c (B.p i) (B.p (i+1)) :=
    (Connects.refl _ c).same (B.sides i) he
  cases he : B.e i with
  | inl j =>
    rw [he,faceChain] at h
    by_cases h2 : F.u (M.left j).1 = 0
    · exact ⟨M.right j,fun e => h (by rw [h2,e,zero_add]),
        h1 _ (by simp [he,edge,right])⟩
    · exact ⟨M.left j,h2,h1 _ (by simp [he,edge,left])⟩
  | inr j =>
    rw [he,faceChain] at h
    exact ⟨M.link j,h,h1 _ (by simp [he,edge,link])⟩

#print axioms side_face

variable [Fintype T] [DecidableEq V]
def Fan (a v b : V) := ∃ c ∈ F.corners v, Connects M c a b

theorem fan_of_side {c : T × Fin 3} {a b : V} (hu : F.u c.1 ≠ 0) (h : Connects M c a b) :
    F.Fan a b (M.p c) ∧ F.Fan (M.p c) a b := by
  have h1 := M.rotate_one c
  have h2 := M.rotate_two c
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨_,(F.mem_corners _ _).mpr ⟨h2.1,hu⟩,.inr h2.2⟩,
      ⟨_,(F.mem_corners _ _).mpr ⟨h1.1,hu⟩,.inr h1.2⟩⟩
  · exact ⟨⟨_,(F.mem_corners _ _).mpr ⟨h1.1,hu⟩,.inl h1.2⟩,
      ⟨_,(F.mem_corners _ _).mpr ⟨h2.1,hu⟩,.inl h2.2⟩⟩

#print axioms fan_of_side

theorem tips : ∃ x : Fin k → V, ∀ i,
    M.Adj (B.p i) (x i) ∧ M.Adj (B.p (i+1)) (x i) ∧ x i ∉ B.rim ∧
    F.Fan (B.p i) (B.p (i+1)) (x i) ∧ F.Fan (x i) (B.p i) (B.p (i+1)) := by
  choose c hc hu using F.side_face
  refine ⟨fun i => M.p (c i),?_⟩
  intro i
  have h : M.Adj (B.p i) (M.p (c i)) ∧ M.Adj (B.p (i+1)) (M.p (c i)) := by
    have hs := M.adj_symm (M.adj_src (c i))
    have hd := M.adj_symm (M.adj_dst (c i))
    rcases hu i with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [← ha,← hb] <;> exact ⟨by assumption,by assumption⟩
  exact ⟨h.1,h.2,B.tip_not_rim i h.1 h.2,F.fan_of_side (hc i) (hu i)⟩

#print axioms tips

theorem Fan.flip {F : Filling B} {a b v : V} (h : F.Fan a v b) : F.Fan b v a := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,Or.symm h⟩

#print axioms Fan.flip

theorem Fan.neighbor {F : Filling B} {a b v : V} (h : F.Fan a v b) : M.Adj a b := by
  obtain ⟨c,_,hc⟩ := h
  exact ⟨c,hc⟩

#print axioms Fan.neighbor

theorem continue_fan {a v x : V} (h : F.Fan a v x) (hx : x ∉ B.rim) :
    ∃ y, y ≠ a ∧ F.Fan x v y := by
  have he {c : T × Fin 3} (hc : F.u c.1 ≠ 0) (hr : M.p c = a)
      (hd : Connects M c x v) : ∃ y, y ≠ a ∧ F.Fan x v y := by
    have hn : M.edge c ∉ B.edges := by
      intro hs
      have hh := B.edge_rim hs
      rcases hd with ⟨rfl,_⟩|⟨_,rfl⟩
      · exact hx hh.1
      · exact hx hh.2
    obtain ⟨d,hu,hs,ht,hn⟩ := F.paired c hc hn
    have hk : Connects M d x v := by
      unfold Connects at hd ⊢
      grind
    exact ⟨M.p d,hn.trans_eq hr,(F.fan_of_side hu hk).1⟩
  obtain ⟨c,hc,hd⟩ := h
  obtain ⟨hp,hu⟩ := (F.mem_corners _ _).mp hc
  rcases hd with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact he (c := (c.1,c.2+1)) hu ((M.rotate_one c).1.trans h1)
      (.inl ⟨(M.rotate_one c).2.1.trans h2,(M.rotate_one c).2.2.trans hp⟩)
  · exact he (c := (c.1,c.2+2)) hu ((M.rotate_two c).1.trans h2)
      (.inr ⟨(M.rotate_two c).2.1.trans hp,(M.rotate_two c).2.2.trans h1⟩)

#print axioms continue_fan

theorem fan_count {a b v x y : V} (ha : a ∈ B.rim) (hb : b ∈ B.rim)
    (hab : a ≠ b) (hx : x ∉ B.rim) (hy : y ∉ B.rim)
    (ha' : F.Fan a v x) (hb' : F.Fan y v b) :
    2 ≤ F.q v ∧ (x ≠ y → 3 ≤ F.q v) ∧
    (x ≠ y → F.q v ≤ 3 → M.Adj x y) := by
  obtain ⟨r,hr,hr'⟩ := F.continue_fan ha' hx
  obtain ⟨s,hs,hs'⟩ := F.continue_fan hb'.flip hy
  obtain ⟨c,hc,hc'⟩ := ha'
  obtain ⟨d,hd,hd'⟩ := hb'
  obtain ⟨e,he,he'⟩ := hr'
  obtain ⟨f,hf,hf'⟩ := hs'
  have hcd : c ≠ d := by
    intro h
    have := hc'.same hd' (congrArg M.edge h)
    grind
  have h2 : 2 ≤ F.q v := by
    have h : ({c,d} : Finset _ ) ⊆ F.corners v := by
      intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    have ht := Finset.card_le_card h
    simpa [q,hcd] using ht
  have h34 (hn : x ≠ y) : 3 ≤ F.q v ∧ (F.q v ≤ 3 → M.Adj x y) := by
    have hce : c ≠ e := by
      intro h
      have := hc'.same he' (congrArg M.edge h)
      grind
    have hde : d ≠ e := by
      intro h
      have := hd'.same he' (congrArg M.edge h)
      grind
    constructor
    · have h : ({c,d,e} : Finset _) ⊆ F.corners v := by
        intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl <;> assumption
      simpa [q,hcd,hce,hde] using Finset.card_le_card h
    intro hq
    by_contra hne
    have hrne : y ≠ r := fun h => hne ⟨e,h.symm ▸ he'⟩
    have hcf : c ≠ f := by
      intro h
      have := hc'.same hf' (congrArg M.edge h)
      grind
    have hdf : d ≠ f := by
      intro h
      have := hd'.same hf' (congrArg M.edge h)
      grind
    have hef : e ≠ f := by
      intro h
      have := he'.same hf' (congrArg M.edge h)
      grind
    have h : ({c,d,e,f} : Finset _) ⊆ F.corners v := by
      intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> assumption
    have h4 : 4 ≤ F.q v := by
      simpa [q,hcd,hce,hde,hcf,hdf,hef] using Finset.card_le_card h
    omega
  exact ⟨h2,fun hn => (h34 hn).1,fun hn => (h34 hn).2⟩

#print axioms fan_count

end Filling

end Belt
end
end ErdosOlerCore.Delaunay

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section
variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} (H : L.Tight)

include H in
theorem rim_sites (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    {k : ℕ} [NeZero k] (hk : 4 ≤ k) (p : Fin k → V) (hin : Function.Injective p)
    (hadj : ∀ i j, M.Adj (p i) (p j) ↔ i+1 = j ∨ j+1 = i) :
    ∃ x : Fin k → V, ∃ q : Fin k → ℕ, (∑ i, q i) ≤ 3*k-3 ∧
      (∀ i, M.Adj (p i) (x i) ∧ M.Adj (p (i+1)) (x i) ∧ ∀ j, x i ≠ p j) ∧
      (∀ i, 2 ≤ q i) ∧ (∀ i, x i ≠ x (i+1) → 3 ≤ q (i+1)) ∧
      (∀ i, x i ≠ x (i+1) → q (i+1) ≤ 3 → M.Adj (x i) (x (i+1))) := by
  have he (i : Fin k) : M.Adj (p i) (p (i+1)) := (hadj _ _).mpr (.inl rfl)
  choose c hc using he
  let B : Belt M k := ⟨p,hk,hin,hadj,c,hc⟩
  obtain ⟨F⟩ := B.fill H cycle
  obtain ⟨x,hx⟩ := F.tips
  have hr (i : Fin k) : B.p i ∈ B.rim := (B.mem_rim _).mpr ⟨i,rfl⟩
  have hq (i : Fin k) := F.fan_count (hr i) (hr (i+1+1))
    (B.inj.ne (B.advance_ne i).1.symm)
    (hx i).2.2.1 (hx (i+1)).2.2.1 (hx i).2.2.2.1 (hx (i+1)).2.2.2.2
  refine ⟨x,fun i => F.q (p i),F.rim_total H cycle,?_,?_,
    fun i => (hq i).2.1,fun i => (hq i).2.2⟩
  · intro i
    refine ⟨(hx i).1,(hx i).2.1,fun j e => (hx i).2.2.1 ?_⟩
    rw [e]
    exact hr j
  · intro i
    have h := (hq (i-1)).1
    rw [sub_add_cancel] at h
    exact h

#print axioms rim_sites

end
end ErdosOlerCore.HighDefect


namespace ErdosOlerCore.HighDefect
open Delaunay Delaunay.Walls
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M} (H : L.Tight)

/- Lemma 4.4 for an induced quadrilateral. No sign assumption is
needed on its four corners. -/
include H in
theorem quadrilateral_center (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    {a b c d : V} (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (da : M.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) (hac : ¬M.Adj a c) (hbd : ¬M.Adj b d) :
    ∃ v, M.Adj v a ∧ M.Adj v b ∧ M.Adj v c ∧ M.Adj v d := by
  let p : Fin 4 → V := ![a,b,c,d]
  have hn {x y : V} (e : M.Adj x y) : x ≠ y := by
    rintro rfl
    exact M.adj_irrefl _ e
  have inj : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [p,hn ab,hn bc,hn cd,hn da,ac,bd,(hn ab).symm,(hn bc).symm,
        (hn cd).symm,(hn da).symm,ac.symm,bd.symm]
  have adj : ∀ i j, M.Adj (p i) (p j) ↔ i+1=j ∨ j+1=i := by
    have hc : ¬M.Adj c a := mt M.adj_symm hac
    have hd : ¬M.Adj d b := mt M.adj_symm hbd
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [p,M.adj_irrefl,ab,bc,cd,da,M.adj_symm ab,M.adj_symm bc,M.adj_symm cd,M.adj_symm da,
        hac,hbd,hc,hd]
  obtain ⟨x,q,hq,hx,h₂,h₃,_⟩ := rim_sites H cycle (by decide) p inj adj
  rw [Fin.sum_univ_four] at hq
  have h0 : x 0 ≠ x 1 → 3 ≤ q 1 := h₃ 0
  have h1 : x 1 ≠ x 2 → 3 ≤ q 2 := h₃ 1
  have h2 : x 2 ≠ x 3 → 3 ≤ q 3 := h₃ 2
  have h3 : x 3 ≠ x 0 → 3 ≤ q 0 := h₃ 3
  have low := h₂ 0
  have low1 := h₂ 1
  have low2 := h₂ 2
  have low3 := h₂ 3
  have he : x 0 = x 2 := by
    by_contra e
    have h01 : x 0 ≠ x 1 ∨ x 1 ≠ x 2 := by grind
    have h23 : x 2 ≠ x 3 ∨ x 3 ≠ x 0 := by grind
    have := h01.imp h0 h1
    have := h23.imp h2 h3
    omega
  have h := hx 2
  rw [← he] at h
  exact ⟨x 0,M.adj_symm (hx 0).1,M.adj_symm (hx 0).2.1,M.adj_symm h.1,M.adj_symm h.2.1⟩

#print axioms quadrilateral_center

include H in
theorem quad_centers (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j) :
    QuadCenters L := by
  intro a b c d _ _ _ _ ab bc cd da ac bd hac hbd
  exact quadrilateral_center H cycle ab bc cd da ac bd hac hbd

#print axioms quad_centers

end
end ErdosOlerCore.HighDefect
