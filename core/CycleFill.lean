import MeshConnected

/-! An induced cycle with distinct vertices gives an edge cycle modulo
two and hence a collection of selected triangles. The selected links
are edges of these triangles, including the boundary. Counting sides
gives twice the number of selected links as three times the number of
selected triangles plus the length of the cycle. -/

namespace ErdosOlerCore.Delaunay
noncomputable section
open Mesh
open scoped Classical
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
variable {k : ℕ} [NeZero k]

def Connects (M : Mesh V T I W) (c : T × Fin 3) (x y : V) :=
  (M.src c = x ∧ M.dst c = y) ∨ (M.src c = y ∧ M.dst c = x)

theorem Connects.refl (M : Mesh V T I W) (c : T × Fin 3) : Connects M c (M.src c) (M.dst c) :=
  .inl ⟨rfl,rfl⟩

#print axioms Connects.refl

theorem Connects.ends {c : T × Fin 3} {a b : V} (h : Connects M c a b) :
    ((M.ends (M.edge c)).1 = a ∧ (M.ends (M.edge c)).2 = b) ∨
    ((M.ends (M.edge c)).1 = b ∧ (M.ends (M.edge c)).2 = a) := by
  obtain ⟨⟨i,u⟩|i,rfl⟩ := M.e.symm.surjective c
  · cases u
    · simp only [edge,Equiv.apply_symm_apply,Sum.map_inl,Mesh.ends]
      change Connects M (M.right i) a b at h
      rw [Connects,M.src_right,M.dst_right] at h
      grind
    · simp only [edge,Equiv.apply_symm_apply,Sum.map_inl,Mesh.ends]
      exact h
  · simp only [edge,Equiv.apply_symm_apply,Sum.map_inr,Mesh.ends]
    exact h

#print axioms Connects.ends

theorem Connects.same {c d : T × Fin 3} {a b x y : V} (hc : Connects M c a b)
    (hd : Connects M d x y) (he : M.edge c = M.edge d) :
    (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  have h := hc.ends
  rw [he] at h
  have := hd.ends
  grind

#print axioms Connects.same

structure Belt (M : Mesh V T I W) (k : ℕ) [NeZero k] where
  p : Fin k → V
  wide : 4 ≤ k
  inj : Function.Injective p
  adj : ∀ i j, M.Adj (p i) (p j) ↔ i+1=j ∨ j+1=i
  c : Fin k → T × Fin 3
  sides : ∀ i, Connects M (c i) (p i) (p (i+1))

namespace Belt
variable (B : Belt M k)

def e (i : Fin k) := M.edge (B.c i)

theorem e_inj : Function.Injective B.e := by
  intro i j h
  rcases (B.sides i).same (B.sides j) h with ht|ht
  · exact B.inj ht.1
  · have h1 := B.inj ht.1
    have h2 := B.inj ht.2
    have hw := B.wide
    have he : i + (2:Fin k) = i + 0 := by rw [show (2 : Fin k) = 1+1 by rw [Fin.ext_iff]; change 2 % k = (1%k+1%k)%k; rw [Nat.mod_eq_of_lt (by omega : 1 < k)], ← add_assoc,h2,← h1,add_zero]
    have hz := congrArg Fin.val (add_left_cancel he)
    have hval : ((2:Fin k) : ℕ) = 2 := by change 2 % k = 2; exact Nat.mod_eq_of_lt (by omega)
    rw [hval,Fin.val_zero] at hz
    omega

#print axioms e_inj

def rim : Finset V := Finset.univ.image B.p
def edges : Finset (Edge I W) := Finset.univ.image B.e

theorem mem_rim (v : V) : v ∈ B.rim ↔ ∃ i, B.p i = v := by simp [rim]

#print axioms mem_rim

theorem mem_edges (e : Edge I W) : e ∈ B.edges ↔ ∃ i, B.e i = e := by simp [edges]

#print axioms mem_edges

theorem rim_card : B.rim.card = k := by
  rw [rim,Finset.card_image_of_injective _ B.inj,Finset.card_univ,Fintype.card_fin]

#print axioms rim_card

theorem edges_card : B.edges.card = k := by
  rw [edges,Finset.card_image_of_injective _ B.e_inj,Finset.card_univ,Fintype.card_fin]

#print axioms edges_card

theorem edge_rim {c : T × Fin 3} (hc : M.edge c ∈ B.edges) :
    M.src c ∈ B.rim ∧ M.dst c ∈ B.rim := by
  obtain ⟨i,hi⟩ := (B.mem_edges _).mp hc
  rcases (B.sides i).same (Connects.refl _ _) hi with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨(B.mem_rim _).mpr ⟨_,h1⟩,(B.mem_rim _).mpr ⟨_,h2⟩⟩
  · exact ⟨(B.mem_rim _).mpr ⟨_,h2⟩,(B.mem_rim _).mpr ⟨_,h1⟩⟩

#print axioms edge_rim

structure Filling (B : Belt M k) where
  u : T → F₂
  supported : ∀ e, M.faceChain u e ≠ 0 ↔ e ∈ B.edges

section
variable [Fintype V] [Fintype T] [Fintype I] [Fintype W] [DecidableEq V]
variable (H : L.Tight)

include H in
theorem fill (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j) : Nonempty B.Filling := by
  let z := ∑ i, atom (B.e i)
  have hz : M.boundaryMap z = 0 := by
    have hs (i : Fin k) : M.boundaryMap (atom (B.e i)) =
        atom (B.p i) + atom (B.p (i+1)) := by
      rw [e,M.edge_boundary]
      rcases B.sides i with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h1,h2]
      · rw [h1,h2,add_comm]
    unfold z
    rw [map_sum]
    simp only [hs,Finset.sum_add_distrib]
    have he := Equiv.sum_comp (Equiv.addRight (1 : Fin k)) (fun i => atom (B.p i))
    simp only [Equiv.coe_addRight] at he
    rw [he]
    exact funext fun _ => self_cancel _
  obtain ⟨u,hu⟩ := M.fill_cycle H (M.connected cycle) (B.p 0) z hz
  refine ⟨⟨u,?_⟩⟩
  intro a
  rw [hu]
  rw [show z = ∑ e ∈ B.edges, atom e from (Finset.sum_image B.e_inj.injOn).symm]
  simp [Finset.sum_apply,atom,Pi.single_apply]

#print axioms fill
end




section
namespace Filling
variable {B : Belt M k} (F : Filling B)

def live : Edge I W → Prop
  | .inl i => F.u (M.left i).1 ≠ 0 ∨ F.u (M.right i).1 ≠ 0
  | .inr i => F.u (M.link i).1 ≠ 0

variable [Fintype T] [Fintype I] [Fintype W]

def triangles := Finset.univ.filter (fun t => F.u t ≠ 0)
def links := Finset.univ.filter F.live

omit [Fintype T] in
theorem links_iff (e : Edge I W) : e ∈ F.links ↔ F.live e := by simp [links]

#print axioms links_iff

omit [Fintype T] in
theorem incident (c : T × Fin 3) (h : F.u c.1 ≠ 0) : M.edge c ∈ F.links := by
  rw [links_iff]
  obtain ⟨⟨i,b⟩|i,rfl⟩ := M.e.symm.surjective c
  · cases b
    · simp only [edge,Equiv.apply_symm_apply,Sum.map_inl,live]
      exact .inr h
    · simp only [edge,Equiv.apply_symm_apply,Sum.map_inl,live]
      exact .inl h
  · simp only [edge,Equiv.apply_symm_apply,Sum.map_inr,live]
    exact h

#print axioms incident

omit [Fintype T] in
theorem rim_live : B.edges ⊆ F.links := by
  intro e he
  have hn := (F.supported e).mpr he
  rw [links_iff]
  cases e with
  | inl i =>
    simp only [faceChain,live] at hn ⊢
    by_contra! h
    exact hn (by rw [h.1,h.2,zero_add])
  | inr i => exact hn

#print axioms rim_live

theorem fits : M.Fits F.triangles F.links := by
  intro f e he
  have hf (t) (h : F.u t = 0) : f.val t = 0 :=
    f.property _ (by simp [triangles,h])
  rw [links_iff] at he
  cases e with
  | inl i =>
    simp only [live,not_or,not_not] at he
    exact (show f.val (M.left i).1 + f.val (M.right i).1 = 0 by rw [hf _ he.1,hf _ he.2,zero_add])
  | inr i =>
    simp only [live,not_not] at he
    exact hf _ he

#print axioms fits

theorem count : 2*F.links.card = 3*F.triangles.card + k := by
  let a (c : T × Fin 3) : ℕ := if F.u c.1 ≠ 0 then 1 else 0
  let r (e : Edge I W) : ℕ := if e ∈ B.edges then 1 else 0
  let l (e : Edge I W) : ℕ := if F.live e then 1 else 0
  have t (x y : F₂) :
      2*(if x ≠ 0 ∨ y ≠ 0 then 1 else 0 : ℕ) =
        (if x ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) +
        (if x+y ≠ 0 then 1 else 0) := by revert x y; decide
  have ht (i : I) : 2*l (.inl i) = a (M.left i)+a (M.right i)+r (.inl i) := by
    by_cases h : F.live (.inl i)
    · have h1 : F.u (M.left i).1 ≠ 0 ∨ F.u (M.right i).1 ≠ 0 := h
      simpa only [l,h,ite_true,a,r,← F.supported,faceChain,h1] using
        t (F.u (M.left i).1) (F.u (M.right i).1)
    · have h1 : ¬(F.u (M.left i).1 ≠ 0 ∨ F.u (M.right i).1 ≠ 0) := h
      simpa only [l,h,ite_false,a,r,← F.supported,faceChain,h1] using
        t (F.u (M.left i).1) (F.u (M.right i).1)
  have hw (i : W) : 2*l (.inr i) = a (M.link i)+r (.inr i) := by
    by_cases h : F.u (M.link i).1 = 0 <;> simp [l,a,r,live,← F.supported,faceChain,h]
  have h1 : ∑ e, l e = F.links.card := by simp [l,links,Finset.sum_boole]
  have h2 : ∑ e, r e = k := by simp [r,B.edges_card]
  have h3 := Equiv.sum_comp M.e.symm a
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at h3
  simp only [Fintype.sum_bool] at h3
  have h4 : (∑ i, ∑ j, a (i,j)) = 3*F.triangles.card := by
    simp only [a,Fin.sum_univ_three,Finset.sum_add_distrib]
    simp only [triangles,Finset.sum_boole,Nat.cast_id]
    omega
  rw [h4] at h3
  change (∑ i, (a (M.left i)+a (M.right i))) + (∑ i, a (M.link i)) = _ at h3
  rw [Fintype.sum_sum_type] at h2
  rw [← h1,Fintype.sum_sum_type,mul_add,Finset.mul_sum,Finset.mul_sum]
  simp only [ht,hw,Finset.sum_add_distrib] at *
  omega

#print axioms count

end Filling
end

end Belt
end
end ErdosOlerCore.Delaunay
