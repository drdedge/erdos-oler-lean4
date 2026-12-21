import FlipTilt
import ChainLift
import MeshPath

/-!
# Lower bound after a simultaneous change of diagonals

When the positive mass is less than two, all defects vanish or there
is a unique pair of opposite units. In the latter case use a chain
joining the pair. The former uses an empty chain. In both cases the
long-diagonal chart gives the original triangle count as its exterior
area, contradicting the two missing elementary triangles.
-/

namespace ErdosOlerCore.HighDefect.FlipDeficit
open Delaunay Delaunay.Mesh Delaunay.Mesh.Seam
noncomputable section

variable {V T I W : Type} [Fintype V] [DecidableEq V] {M : Mesh V T I W} [Fintype T]
  [Fintype I] [Fintype W] {L : Walls M} {u : W → Eis} {k : ℕ}

omit [Fintype V] in
theorem small_route (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (z : V) {f : V → ℤ} (h : Small f) :
    ∃ n : ℕ, ∃ C : Cut M, ∃ S : Chain C (Fin n),
      ∀ v, M.divMap S.jump v = -(f v : Sixth) := by
  obtain ⟨x,y,hxy⟩ : ∃ x y, ∀ v, f v =
      (if v = y then 1 else 0) - (if v = x then 1 else 0) := by
    rcases h with e|⟨a,b,_,e⟩
    · exact ⟨z,z,by simp [e]⟩
    · exact ⟨b,a,e⟩
  obtain ⟨p⟩ := M.simple_path cycle x y
  let side := fun i => (p.e i,p.flip i)
  obtain ⟨C,S,e⟩ := path_chain (M := M) p.p side p.inj p.unique
    (fun i => (p.entry i).symm) (fun i => (p.exit i).symm)
  rw [p.start,p.finish] at e
  refine ⟨p.n,C,S,fun v => ?_⟩
  rw [e,hxy]
  simp only [flow,Pi.sub_apply,Pi.single_apply,Int.cast_sub]
  split_ifs <;> simp

#print axioms small_route

theorem tilted_lower (H : L.Tight) (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (walk : VacancyWalk L u) (F : Fin k → Move L) (hd : Distinct F) :
    2 ≤ posExcess (batch F) := by
  by_contra! hl
  have hn : 0 < Fintype.card V := by have := (L.counts H.turns H.surplus).1; omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn
  obtain ⟨n,C,S,hs⟩ := small_route cycle v (small_of_lt _ (batch_balanced H F) hl)
  refine Seam.impossible S H cycle walk (shape_matched F hd) ?_
  intro a
  rw [map_add,Pi.add_apply,hs,tilt_div F hd]
  abel

#print axioms tilted_lower

theorem original_lower (H : L.Tight) (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (walk : VacancyWalk L u) : 2 ≤ posExcess L.defect := by
  let F : Fin 0 → Move L := Fin.elim0
  have hd : Distinct F := fun i => Fin.elim0 i
  have e : batch F = L.defect := by funext v; simp [batch]
  rw [← e]
  exact tilted_lower H cycle walk F hd

#print axioms original_lower

theorem tilted_pair (H : L.Tight) (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (walk : VacancyWalk L u) : PairLower L := by
  intro a b c d j k l m h pa pb pc pd e f nj nk nl nm
  let A : Move L := ⟨a,b,j,k,e,pa,pb,nj,nk⟩
  let B : Move L := ⟨c,d,l,m,f,pc,pd,nl,nm⟩
  let F : Fin 2 → Move L := ![A,B]
  have hd : Distinct F := by
    intro i s hn
    fin_cases i <;> fin_cases s
    · exact (hn rfl).elim
    · exact h
    · change ¬ same c d a b
      unfold same at h ⊢
      grind
    · exact (hn rfl).elim
  have hl := tilted_lower H cycle walk F hd
  have he : batch F = fun v => L.defect v - hit a b v - hit c d v +
      hit j k v + hit l m v := by
    funext v
    rw [batch,Fin.sum_univ_two,Fin.sum_univ_two]
    change L.defect v - (hit a b v + hit c d v) + (hit j k v + hit l m v) = _
    ring
  rwa [he] at hl

#print axioms tilted_pair

theorem tilted_triple (H : L.Tight) (cycle : ∀ i j, ∃ n : ℕ, (M.s^[n]) i = j)
    (walk : VacancyWalk L u) : TripleLower L := by
  intro hp a b t e u n c
  let F : Fin 3 → Move L := fun i => ⟨a i,b i,(t i).1,(t i).2,e i,
    by rw [(u i).1]; decide,by rw [(u i).2]; decide,(n i).1,(n i).2⟩
  have hm := matching F hp u c
  have h := tilted_lower H cycle walk F (disjoint F u hm)
  have hb : batch F = fun v => min (L.defect v) 0 + uses t v := by
    funext v
    rw [batch,hm]
    change L.defect v - max (L.defect v) 0 + uses t v = _
    omega
  rwa [hb] at h

#print axioms tilted_triple
end
end ErdosOlerCore.HighDefect.FlipDeficit
