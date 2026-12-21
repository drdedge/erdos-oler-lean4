import FiveCases
import QuadCenters

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

def same {V : Type*} (a b x y : V) := (a = x ∧ b = y) ∨ (a = y ∧ b = x)

theorem forced_pair (H : L.Tight) {X : Finset V} {a b c d : V}
    (hm : 4 ≤ ∑ v ∈ X, L.defect v)
    (h : ∀ u v, Failed L X u v → same u v a b ∨ same u v c d) :
    Failed L X a b ∧ Failed L X c d := by
  obtain ⟨u,v,w,z,h₁,h₂,hn⟩ := two_failed H hm
  have h₃ := h u v h₁
  have h₄ := h w z h₂
  have h₅ := h₁.symm
  have h₆ := h₂.symm
  unfold same at h₃ h₄
  grind

#print axioms forced_pair

set_option maxHeartbeats 900000 in
theorem isolated_rule (H : L.Tight) (centers : QuadCenters L) : IsolatedPath L := by
  intro a b c d ha hb hc hd ab bc ac ad bd cd nac nad nbd ncd
  have ba := M.adj_symm ab
  have cb := M.adj_symm bc
  have nca : ¬M.Adj c a := fun h => nac (M.adj_symm h)
  have nda : ¬M.Adj d a := fun h => nad (M.adj_symm h)
  have ndb : ¬M.Adj d b := fun h => nbd (M.adj_symm h)
  have ndc : ¬M.Adj d c := fun h => ncd (M.adj_symm h)
  let P : Finset V := {a,b,c,d}
  have mass {X : Finset V} (h : P ⊆ X) (hx : ∀ v ∈ X, 0 ≤ L.defect v) :
      4 ≤ ∑ v ∈ X, L.defect v :=
    four_mass (h (by simp [P])) (h (by simp [P])) (h (by simp [P])) (h (by simp [P]))
      (ne_adj ab) ac ad (ne_adj bc) bd cd hx ha hb hc hd
  have pm : 4 ≤ ∑ v ∈ P, L.defect v := by
    apply mass (Finset.Subset.refl _)
    intro v hv
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hv
    grind
  obtain ⟨f,g⟩ := forced_pair H (a:=a) (b:=b) (c:=b) (d:=c) pm (by
    intro u v h
    have hu := h.left
    have hv := h.right
    have he := h.edge
    have ne := ne_adj he
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hu hv
    unfold same
    grind)
  by_contra! bad
  obtain ⟨x,hx,xa,xb⟩ := f.regular bad.1
  obtain ⟨y,hy,yb,yc⟩ := g.regular bad.2
  let X := insert x (insert y P)
  have mx : 4 ≤ ∑ v ∈ X, L.defect v := by
    apply mass (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    intro v hv
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hv
    grind
  let S : Finset V := {a,c,x,y}
  have sx : S ⊆ X := by
    intro v hv
    simp only [X,P,S,Finset.mem_insert,Finset.mem_singleton] at hv ⊢
    tauto
  have fan (v : V) (hv : v ∈ S) : M.Adj b v ∧ ∃ w ∈ S, M.Adj w v := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact ⟨ba,x,by simp [S],xa⟩
    · exact ⟨bc,y,by simp [S],yc⟩
    · exact ⟨M.adj_symm xb,a,by simp [S],M.adj_symm xa⟩
    · exact ⟨M.adj_symm yb,c,by simp [S],M.adj_symm yc⟩
  have at_d {u v : V} (h : Failed L X u v) (hu : u ≠ d) (hv : v ≠ d) : False := by
    have mem (w : V) (hw : w ∈ X) (hn : w ≠ d) : w = b ∨ w ∈ S := by
      simp only [S,X,P,Finset.mem_insert,Finset.mem_singleton] at hw ⊢
      tauto
    rcases mem _ h.left hu with rfl|k
    · obtain ⟨w,hw,hw'⟩ := (fan v ((mem _ h.right hv).resolve_left (ne_adj h.edge).symm)).2
      exact h.no w (sx hw) (M.adj_symm (fan w hw).1) hw'
    rcases mem _ h.right hv with rfl|j
    · obtain ⟨w,hw,hw'⟩ := (fan u k).2
      exact h.no w (sx hw) hw' (M.adj_symm (fan w hw).1)
    exact h.no b (by simp [X,P]) (fan u k).1 (fan v j).1
  have only {v : V} (h : Failed L X d v) : v = x ∨ v = y := by
    have hv := h.right
    have he := h.edge
    have hne := ne_adj he
    simp only [X,P,Finset.mem_insert,Finset.mem_singleton] at hv
    grind
  have needed (u v : V) (h : Failed L X u v) : same u v d x ∨ same u v d y := by
    unfold same
    by_cases hu : u = d
    · subst u
      have := only h
      tauto
    have hv : v = d := by by_contra hv; exact at_d h hu hv
    subst v
    have := only h.symm
    tauto
  obtain ⟨fx,fy⟩ := forced_pair H mx needed
  have hxy : x ≠ y := by
    intro he
    obtain ⟨u,v,w,z,fu,fw,hn⟩ := two_failed H mx
    have hu := needed _ _ fu
    have hw := needed _ _ fw
    unfold same at hu hw
    grind
  have nxy : ¬M.Adj x y := fun he =>
    fy.no x (by simp [X]) (M.adj_symm fx.edge) he
  apply quad_outside H centers hb.le hx hd.le hy (M.adj_symm xb)
    (M.adj_symm fx.edge) fy.edge yb bd hxy nbd nxy ha hc ac nac
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    have := ne_adj xa
    have := ne_adj ab
    have := fy.edge
    grind
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    have := ne_adj yc
    have := ne_adj bc
    have := fx.edge
    grind

#print axioms isolated_rule

omit [Fintype V] [Fintype I] [Fintype W] in
theorem failed_triangle {X : Finset V} {a b x u v : V} (h : Failed L X u v)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X)
    (ab : M.Adj a b) (xa : M.Adj x a) (xb : M.Adj x b)
    (hu : u = a ∨ u = b ∨ u = x) (hv : v = a ∨ v = b ∨ v = x) : False := by
  have ne := ne_adj h.edge
  have h₁ := h.no a ha
  have h₂ := h.no b hb
  have h₃ := h.no x hx
  have := M.adj_symm xa
  have := M.adj_symm xb
  have := M.adj_symm ab
  grind

#print axioms failed_triangle

set_option maxHeartbeats 1300000 in
theorem separated_rule (H : L.Tight) (centers : QuadCenters L) : SeparatedPairs L := by
  intro a b c d ha hb hc hd ab cd ac ad bc bd nac nad nbc nbd
  have nca : ¬M.Adj c a := fun h => nac (M.adj_symm h)
  have nda : ¬M.Adj d a := fun h => nad (M.adj_symm h)
  have ncb : ¬M.Adj c b := fun h => nbc (M.adj_symm h)
  have ndb : ¬M.Adj d b := fun h => nbd (M.adj_symm h)
  let P : Finset V := {a,b,c,d}
  have mass {X : Finset V} (h : P ⊆ X) (hx : ∀ v ∈ X, 0 ≤ L.defect v) :
      4 ≤ ∑ v ∈ X, L.defect v :=
    four_mass (h (by simp [P])) (h (by simp [P])) (h (by simp [P])) (h (by simp [P]))
      (ne_adj ab) ac ad bc bd (ne_adj cd) hx ha hb hc hd
  have pm : 4 ≤ ∑ v ∈ P, L.defect v := by
    apply mass (Finset.Subset.refl _)
    intro v hv
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hv
    grind
  obtain ⟨f,g⟩ := forced_pair H (a:=a) (b:=b) (c:=c) (d:=d) pm (by
    intro u v h
    have hu := h.left
    have hv := h.right
    have he := h.edge
    have ne := ne_adj he
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hu hv
    unfold same
    grind)
  by_contra! bad
  obtain ⟨x,hx,xa,xb⟩ := f.regular bad.1
  obtain ⟨y,hy,yc,yd⟩ := g.regular bad.2
  let X := insert x (insert y P)
  have mx : 4 ≤ ∑ v ∈ X, L.defect v := by
    apply mass (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    intro v hv
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hv
    grind
  have xm : x ∈ X := by simp [X]
  have ym : y ∈ X := by simp [X]
  have am : a ∈ X := by simp [X,P]
  have bm : b ∈ X := by simp [X,P]
  have cm : c ∈ X := by simp [X,P]
  have dm : d ∈ X := by simp [X,P]
  have options {u v : V} (h : Failed L X u v) :
      same u v x y ∨ (same u v x c ∨ same u v x d) ∨ (same u v y a ∨ same u v y b) := by
    have hu := h.left
    have hv := h.right
    have he := h.edge
    have tl := failed_triangle h am bm xm ab xa xb
    have tr := failed_triangle h cm dm ym cd yc yd
    simp only [X,P,Finset.mem_insert,Finset.mem_singleton] at hu hv
    unfold same
    grind
  have no_pair {u v p q : V} (h : Failed L X u v) (hs : same u v p q)
      {z : V} (hz : z ∈ X) (hzp : M.Adj z p) (hzq : M.Adj z q) : False := by
    unfold same at hs
    exact h.no z hz (by grind) (by grind)
  have hcase {u v : V} (h : Failed L X u v) :
      same u v x y ∨ ¬M.Adj x y := by
    by_cases he : M.Adj x y
    · left
      rcases options h with k|(k|k)|(k|k)
      · exact k
      · exact (no_pair h k ym (M.adj_symm he) yc).elim
      · exact (no_pair h k ym (M.adj_symm he) yd).elim
      · exact (no_pair h k xm he xa).elim
      · exact (no_pair h k xm he xb).elim
    · exact .inr he
  obtain ⟨u,v,w,z,hu,hw,hn⟩ := two_failed H mx
  have nxy : ¬M.Adj x y := by
    have h₁ := hcase hu
    have h₂ := hcase hw
    unfold same at h₁ h₂
    grind
  have orient {u v p q : V} (h : Failed L X u v) (hs : same u v p q) : Failed L X p q := by
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.symm
  have side {u v : V} (h : Failed L X u v) :
      ((same u v x c ∧ Failed L X x c) ∨ (same u v x d ∧ Failed L X x d)) ∨
      ((same u v y a ∧ Failed L X y a) ∨ (same u v y b ∧ Failed L X y b)) := by
    rcases options h with k|(k|k)|(k|k)
    · exact (nxy (orient h k).edge).elim
    · exact .inl (.inl ⟨k,orient h k⟩)
    · exact .inl (.inr ⟨k,orient h k⟩)
    · exact .inr (.inl ⟨k,orient h k⟩)
    · exact .inr (.inr ⟨k,orient h k⟩)
  have exc (h : Failed L X x c) (k : Failed L X x d) : False :=
    k.no c cm (M.adj_symm h.edge) cd
  have exc' (h : Failed L X y a) (k : Failed L X y b) : False :=
    k.no a am (M.adj_symm h.edge) ab
  have both : (Failed L X x c ∨ Failed L X x d) ∧ (Failed L X y a ∨ Failed L X y b) := by
    have h₁ := side hu
    have h₂ := side hw
    unfold same at h₁ h₂
    grind
  obtain ⟨i,j,hi,hj,hij,xi,xj,yi⟩ : ∃ i j, (i = a ∧ j = b ∨ i = b ∧ j = a) ∧
      0 < L.defect j ∧ i ≠ j ∧ M.Adj x i ∧ M.Adj x j ∧ M.Adj y i := by
    rcases both.2 with h|h
    · exact ⟨a,b,.inl ⟨rfl,rfl⟩,hb,ne_adj ab,xa,xb,h.edge⟩
    · exact ⟨b,a,.inr ⟨rfl,rfl⟩,ha,(ne_adj ab).symm,xb,xa,h.edge⟩
  obtain ⟨k,l,hk,hl,hkl,yk,yl,xk⟩ : ∃ k l, (k = c ∧ l = d ∨ k = d ∧ l = c) ∧
      0 < L.defect l ∧ k ≠ l ∧ M.Adj y k ∧ M.Adj y l ∧ M.Adj x k := by
    rcases both.1 with h|h
    · exact ⟨c,d,.inl ⟨rfl,rfl⟩,hd,ne_adj cd,yc,yd,h.edge⟩
    · exact ⟨d,c,.inr ⟨rfl,rfl⟩,hc,(ne_adj cd).symm,yd,yc,h.edge⟩
  have hxy : x ≠ y := by
    intro he
    rcases both.1 with h|h
    · exact h.no d dm (M.adj_symm (he.symm ▸ yd)) (M.adj_symm cd)
    · exact h.no c cm (M.adj_symm (he.symm ▸ yc)) cd
  have nn := ne_adj xj
  have nm := ne_adj yl
  apply quad_outside H centers hx (by grind : 0 ≤ L.defect i) hy
    (by grind : 0 ≤ L.defect k) xi (M.adj_symm yi) yk (M.adj_symm xk) hxy
    (by grind) nxy (by grind) hj hl (by grind) (by grind)
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    grind
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    grind

#print axioms separated_rule

end
end ErdosOlerCore.HighDefect
