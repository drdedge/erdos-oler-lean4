import StripRigidity
import MassShortfall
namespace ErdosOlerCore.Delaunay
noncomputable section
open HighDefect HighDefect.FlipDeficit

variable {V T I W : Type} [Fintype V] [Fintype T] [Fintype I] [Fintype W]
  {z : V → Point} {K U : Set Point} {listed : Face → Prop} {A B : ℝ}

theorem Circuit.indexed_total [Nonempty V] {L : ℝ} {k n : ℕ} [NeZero k] [NeZero n]
    (C : Circuit z L k n)
    (links : ∀ f, listed f → C.hasLink f)
    (ht : (∑ i, (3-(C.F.N i : ℝ))) ≤ 6)
    (ha : 4*(∑ i, L*wedge (C.F.P i) (C.F.D i))/Real.sqrt 3=A)
    (hb : k*L=B) (hs : A+B+2-2*Fintype.card V<2)
    (hz : Function.Injective z) (ho : IsOpen U) (hi : U ⊆ convexHull ℝ (Set.range z))
    (hv : Set.range z ⊆ closure U) (hL : Triangulation.OnLinks (Set.range z) U listed)
    {F : Finset Face} (P : Triangulation.Patch K (Set.range z) U listed F) :
    ∃ (T I : Type) (_ : Fintype T) (_ : Fintype I)
      (M : Mesh V T I (Fin k × Fin n)) (H : Walls M), Realized z K listed A B M H ∧
      (∑ i, C.u i) = ∑ i, H.u i ∧
      M.s = panelSucc k n ∧ ∀ i, H.t (M.w i) = if i.2 = 0 then C.F.N i.1 else 3 := by
  let d := C.data links ht ha hb hs
  obtain ⟨T,I,hT,hI,M,hz',hw,hp,hK,hS,hF,he⟩ :=
    P.index_geometry hz d.w d.s d.hw d.cycle d.O d.pos d.links
  change M.w = C.w at hw
  change M.s = panelSucc k n at hp
  have h1 := (congrArg (fun a => 4*a/Real.sqrt 3) (C.area M hz' hw hp)).trans ha
  have h2 := (C.perimeter M hz' hw hp).trans hb
  have tight : (C.walls M hz' hw hp).Tight := by
    constructor
    · rw [C.turns]; exact ht
    · unfold Walls.surplus containerSurplus
      rw [h1,h2]
      exact hs
  refine ⟨T,I,hT,hI,M,C.walls M hz' hw hp,⟨tight,h1,h2,hz',hz,hK,hS,he,?_,?_,
    U,ho,hi,hv,hL,?_⟩,rfl,hp,?_⟩
  · rw [hp]
    exact panelSucc_cycle
  · rw [hw,hp]
    exact d.links
  · rw [hF]
    exact P
  · change ∀ i, C.t (M.w i) = _
    rw [hw]
    exact C.t_w

#print axioms Circuit.indexed_total

end
end ErdosOlerCore.Delaunay

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

open ErdosOlerCore ErdosOlerCore.Delaunay
variable {m k : ℕ} {L : ℝ} (P : Normalized m L)


open OMA.S_wp_erdos_oler_conjecture
theorem Wall.row_total {Q : Normalized m L} {n : ℕ} (W : Q.Wall n) :
    (∑ i : Fin n, Q.y (W.site i.castSucc)) = ∑ i, Q.y (W.site i) := by
  rw [Fin.sum_univ_castSucc (fun i => Q.y (W.site i)),W.last_site.2,add_zero]
#print axioms Wall.row_total

theorem Wall.reverse_total {Q : Normalized m L} {n : ℕ} (W : Q.Wall n) :
    (∑ i : Fin n, Q.y (W.site i.castSucc.rev)) = ∑ i, Q.y (W.site i) := by
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n+1))) (fun i => Q.y (W.site i))]
  change _ = ∑ i : Fin (n+1), Q.y (W.site i.rev)
  rw [Fin.sum_univ_castSucc (fun i => Q.y (W.site i.rev)),Fin.rev_last,W.first_site.2,add_zero]
#print axioms Wall.reverse_total

theorem deep_triangle_mass (hk : 4 ≤ k) (hm : m = k*(k+1)/2-1)
    (small : ∀ a : ℝ, 0 ≤ a → Packs ((k-1)*((k-1)+1)/2-1) a →
      2*(((k-1:ℕ):ℝ)-1)+2*Real.sqrt 3 ≤ a)
    (hL : L < (k:ℝ)-1) (hf : P.Full k) :
    ∃ (T I : Type) (_ : Fintype T) (_ : Fintype I)
      (M : Mesh (Fin m) T I (Fin 3 × Fin (k-1))) (H : Walls M),
      Developed P.coord (region L) P.Listed (L^2) (3*L) M H ∧
      (let δ := (k:ℝ)-1-L
       let e := δ + (Real.sqrt (1+6*δ-3*δ^2)-1)
       3 * Real.sqrt (e-e^2/4) ≤ ∑ i, H.u i) := by
  obtain ⟨i,_⟩ := P.left
  have : Nonempty (Fin m) := ⟨i⟩
  let : NeZero (k-1) := ⟨by omega⟩
  have h := P.long_side hk hm hL
  obtain ⟨U⟩ := wall_count P hf.1
  obtain ⟨V⟩ := wall_count P.tilt hf.2.1
  obtain ⟨W⟩ := wall_count P.reverse.tilt hf.2.2
  obtain ⟨R,ho,hi,hv,hlink⟩ := P.triangle_region hk hm hL hf
  obtain ⟨_,hP⟩ := P.triangle_patch ho hi hv hlink
  have ht : (∑ _ : Fin 3, (3-(↑(1 : ℕ) : ℝ))) ≤ 6 := by norm_num
  obtain ⟨T,I,hT,hI,M,H,hr,hY,hs,ht'⟩ :=
    (triangleCircuit h U V W).indexed_total (ErdosOlerCore.Delaunay.triangle_links h U V W) ht tri_area
      (by norm_num : (↑(3 : ℕ) : ℝ)*L = 3*L) (triangle_strict hk hm hL h)
      P.coord_injective ho hi hv hlink hP
  refine ⟨T,I,hT,hI,M,H,hr.developed (Mesh.triangle_walk hr.tight hk (by simpa using hm) hs ht'),?_⟩
  rw [← hY,Fintype.sum_prod_type]
  intro δ e
  suffices hrow : ∀ i : Fin 3, Real.sqrt (e-e^2/4) ≤
      ∑ j, (triangleCircuit h U V W).u (i,j) by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  intro i
  fin_cases i
  · exact (U.deep_mass hk hm hL (by omega) small).trans_eq U.row_total.symm
  · exact (W.deep_mass hk hm hL (by omega) small).trans_eq W.row_total.symm
  · exact (V.deep_mass hk hm hL (by omega) small).trans_eq V.reverse_total.symm


#print axioms deep_triangle_mass

theorem deep_reflected_mass (hk : 4 ≤ k) (hm : m = k*(k+1)/2-1)
    (small : ∀ a : ℝ, 0 ≤ a → Packs ((k-1)*((k-1)+1)/2-1) a →
      2*(((k-1:ℕ):ℝ)-1)+2*Real.sqrt 3 ≤ a)
    (hL : L < (k:ℝ)-1) (hc : P.strip.card+1=k) (hc' : Fintype.card P.Copies + 1 = k^2) :
    ∃ (T I : Type) (_ : Fintype T) (_ : Fintype I)
      (M : Mesh P.Copies T I (Fin 4 × Fin (k-1))) (H : Walls M),
      Developed P.copyCoord (rhombusRegion L) P.RhombusListed (2*L^2) (4*L) M H ∧
      (let δ := (k:ℝ)-1-L
       let e := δ + (Real.sqrt (1+6*δ-3*δ^2)-1)
       4 * Real.sqrt (e-e^2/4) ≤ ∑ i, H.u i) := by
  obtain ⟨i,_⟩ := P.left
  have : Nonempty P.Copies := ⟨Sum.inl i⟩
  let : NeZero (k-1) := ⟨by omega⟩
  have h := P.long_side hk hm hL
  obtain ⟨U⟩ := wall_count _ (P.outside_count hk hm hL hc false)
  obtain ⟨V⟩ := wall_count _ (P.outside_count hk hm hL hc true)
  obtain ⟨R,ho,hi,hv,hlink⟩ := P.reflected_region hk hm hL hc
  obtain ⟨_,hP⟩ := P.reflected_patch hk hm hL hc ho hi hv hlink
  have ht : (∑ i, (3-(rhoN i : ℝ))) ≤ 6 := by norm_num [rhoN,Fin.sum_univ_succ]
  obtain ⟨T,I,hT,hI,M,H,hr,hY,hs,ht'⟩ :=
    (rhombusCircuit (P:=P) h U V).indexed_total (ErdosOlerCore.Delaunay.rhombus_links (P:=P) h U V) ht rho_area
      (by norm_num : (↑(4 : ℕ) : ℝ)*L = 4*L) (rhombus_strict P hk hm hL hc)
      P.copyCoord_injective ho hi hv hlink hP
  refine ⟨T,I,hT,hI,M,H,hr.developed (Mesh.rhombus_walk hr.tight hk hc' hs ht'),?_⟩
  rw [← hY,Fintype.sum_prod_type]
  intro δ e
  suffices hrow : ∀ i : Fin 4, Real.sqrt (e-e^2/4) ≤
      ∑ j, (rhombusCircuit (P:=P) h U V).u (i,j) by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  intro i
  fin_cases i
  · exact (U.deep_mass hk hm hL (by omega) small).trans_eq U.row_total.symm
  · exact (V.deep_mass hk hm hL (by omega) small).trans_eq V.reverse_total.symm
  · exact (V.deep_mass hk hm hL (by omega) small).trans_eq V.row_total.symm
  · exact (U.deep_mass hk hm hL (by omega) small).trans_eq U.reverse_total.symm


#print axioms deep_reflected_mass
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
open ErdosOlerCore ErdosOlerCore.Delaunay
variable {m k : ℕ} {L : ℝ}

open OMA.S_wp_erdos_oler_conjecture
theorem deep_simultaneous_deficit (P : Normalized m L) (hk : 4 ≤ k)
    (hm : m = k*(k+1)/2-1) (small : ∀ a : ℝ, 0 ≤ a → Packs ((k-1)*((k-1)+1)/2-1) a →
      2*(((k-1:ℕ):ℝ)-1)+2*Real.sqrt 3 ≤ a)
    (hL : L < (k:ℝ)-1) :
    let δ := (k:ℝ)-1-L
    let e := δ + (Real.sqrt (1+6*δ-3*δ^2)-1)
    let z := Real.sqrt (e-e^2/4)
    (P.Full k ∧ 6*z + δ*(2*k-2-δ) ≤ 2 ∧
      max (0.9+(2*Real.sqrt 3-3.2)*(3*z)) (0.6+(2*Real.sqrt 3-2.6)*(3*z))
        + δ*(2*k+1-δ) ≤ 2) ∨
    (¬P.Full k ∧ 8*z + 2*δ*(2*k-2-δ) ≤ 2 ∧
      max (0.9+(2*Real.sqrt 3-3.2)*(4*z)) (0.6+(2*Real.sqrt 3-2.6)*(4*z))
        + 2*δ*(2*k-δ) ≤ 2) := by
  intro δ e z
  have he : 2*(m:ℝ)+2 = (k:ℝ)^2+k := by exact_mod_cast Rhombus.two_count hk hm
  have hn : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  by_cases hf : P.Full k
  · obtain ⟨T,I,hT,hI,M,H,D,hY⟩ := P.deep_triangle_mass hk hm small hL hf
    have a := D.height_cap hY
    have b := D.reserve_cap hY
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_ofNat,hn] at a
    rw [Fintype.card_fin] at b
    refine .inl ⟨hf,?_,?_⟩
    · unfold z e δ
      linarith only [a,he]
    · unfold z e δ
      linarith only [b,he]
  · obtain hf'|⟨Q,_,hc,hc',_⟩ := P.select_container hk hm hL
    · exact (hf hf').elim
    obtain ⟨T,I,hT,hI,M,H,D,hY⟩ := Q.deep_reflected_mass hk hm small hL hc hc'
    have hcard : (Fintype.card Q.Copies:ℝ)+1 = (k:ℝ)^2 := by exact_mod_cast hc'
    have a := D.height_cap hY
    have b := D.reserve_cap hY
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,hn] at a
    refine .inr ⟨hf,?_,?_⟩
    · unfold z e δ
      linarith only [a,hcard]
    · unfold z e δ
      linarith only [b,hcard]
#print axioms deep_simultaneous_deficit
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Normalized
