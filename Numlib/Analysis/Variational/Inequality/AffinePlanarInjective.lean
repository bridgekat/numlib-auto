/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.Powerset
import Numlib.Analysis.Convex.Cone.Planar
import Numlib.Analysis.Variational.Inequality.AffineUniqueSolvability
import Numlib.Topology.LocalHomeomorphism.PuncturedAffine

/-!
# Planar conic normal maps

A spanning salient planar cone has four projection branches, one for each
support in its basis of generating rays. For a suitable antipodal pair the
zero-support branch cannot contribute, and none of the other branches
can contribute twice. Constancy of the number of points in a covering
fiber forces injectivity.
-/

open Set Function ConvexAnalysis

namespace AffineVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def supportConeProjection (b : Module.Basis (Fin 2) ℝ E)
    (J : Finset (Fin 2)) : E →L[ℝ] E :=
  (Submodule.span ℝ (b '' (J : Set (Fin 2)))).starProjection

private theorem bestApprox_eq_supportConeProjection {C : PointedCone ℝ E}
    (hC : IsClosed (C : Set E)) (b : Module.Basis (Fin 2) ℝ E)
    (hCb : C = PointedCone.hull ℝ (range b)) (z : E) :
    let p := bestApprox (C : Set E) z
    let J := Finset.univ.filter fun i => 0 < b.repr p i
    p = supportConeProjection b J z := by
  classical
  dsimp only
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let p := bestApprox (C : Set E) z
  let J := Finset.univ.filter fun i => 0 < b.repr p i
  let S := Submodule.span ℝ (b '' (J : Set (Fin 2)))
  have hp : p ∈ C := bestApprox_mem ⟨0, C.zero_mem⟩ hC C.convex z
  obtain ⟨c, hc, hcp⟩ := mem_pointedCone_hull_range_iff.mp (hCb ▸ hp)
  have hcoeff (i : Fin 2) : c i = b.repr p i := by
    have hp' : b.equivFun.symm c = p := by simpa only [b.equivFun_symm_apply] using hcp
    have hh : c = b.equivFun p := by rw [← hp', b.equivFun.apply_symm_apply]
    simpa only [Module.Basis.equivFun_apply] using congrFun hh i
  have hmem : p ∈ S := by
    rw [← hcp]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : 0 < c i
    · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoeff i ▸ hi⟩
      exact S.smul_mem _ (Submodule.subset_span ⟨i, hiJ, rfl⟩)
    · have hzero : c i = 0 := le_antisymm (le_of_not_gt hi) (hc i)
      rw [hzero, zero_smul]
      exact S.zero_mem
  have hbi (i : Fin 2) : b i ∈ C := hCb.symm ▸ PointedCone.subset_hull (mem_range_self i)
  have hle := inner_sub_bestApprox_le_zero ⟨0, C.zero_mem⟩ hC C.convex z
  have hres : inner ℝ (z - p) p = 0 := by
    have h₀ := hle 0 C.zero_mem
    have h₂ := hle (p + p) (C.add_mem hp hp)
    change inner ℝ (z - p) (0 - p) ≤ 0 at h₀
    change inner ℝ (z - p) (p + p - p) ≤ 0 at h₂
    rw [zero_sub, inner_neg_right, neg_nonpos] at h₀
    rw [add_sub_cancel_right] at h₂
    exact le_antisymm h₂ h₀
  have hstep (i : Fin 2) : inner ℝ (z - p) (b i) ≤ 0 := by
    simpa [p] using hle (p + b i) (C.add_mem hp (hbi i))
  have hdot : ∑ i, c i * inner ℝ (z - p) (b i) = 0 := by
    simpa only [← inner_sum, ← real_inner_smul_right, hcp] using hres
  have hterm (i : Fin 2) : c i * inner ℝ (z - p) (b i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos
      (hc i) (hstep i))).mp hdot i (Finset.mem_univ i)
  have hort : z - p ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    let L := innerₗ E (z - p)
    have hker : S ≤ L.ker := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      change inner ℝ (z - p) (b i) = 0
      have hi' : c i ≠ 0 := ne_of_gt ((hcoeff i).symm ▸ (Finset.mem_filter.mp hi).2)
      exact (mul_eq_zero.mp (hterm i)).resolve_left hi'
    exact hker hy
  exact (Submodule.eq_starProjection_of_mem_orthogonal hmem hort).symm

private theorem exists_target_away_from_singular_ranges
    {ι : Type*} [Finite ι] (L : ι → E →ₗ[ℝ] E) {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ i, y ∈ (L i).range → Function.Injective (L i) := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let J := {i : ι // ¬ Function.Injective (L i)}
  let V (i : J) := ((L i.1).range : Set E)ᶜ
  have ho (i : J) : IsOpen (V i) := (L i.1).range.isClosed_of_finiteDimensional.isOpen_compl
  have hd (i : J) : Dense (V i) := by
    rw [← interior_eq_empty_iff_dense_compl, ← not_nonempty_iff_eq_empty]
    exact fun hi => i.2 (LinearMap.injective_iff_surjective.mpr
      (LinearMap.range_eq_top.mp ((L i.1).range.eq_top_of_nonempty_interior' hi)))
  obtain ⟨y, hyU, hyV⟩ := (dense_iInter_of_isOpen ho hd).inter_open_nonempty U hU hne
  exact ⟨y, hyU, fun i hy => by
    by_contra hn
    exact (mem_iInter.mp hyV ⟨i, hn⟩) hy⟩

private theorem nonempty_fiber_equiv_of_covering {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {U : Set Y} (hf : IsCoveringMapOn f U)
    (hU : IsPathConnected U) {a b : Y} (ha : a ∈ U) (hb : b ∈ U) :
    Nonempty (↥(f ⁻¹' {a}) ≃ ↥(f ⁻¹' {b})) := by
  classical
  let p := U.restrictPreimage f
  have hp : IsCoveringMap p := hf.isCoveringMap_restrictPreimage
  let A : U := ⟨a, ha⟩
  let B : U := ⟨b, hb⟩
  let γ : Path A B := (hU.joinedIn a ha b hb).joined_subtype.somePath
  let e (y : U) : ↥(f ⁻¹' {y.1}) ≃ ↥(p ⁻¹' {y}) :=
    { toFun := fun x => ⟨⟨x.1, by change f x.1 ∈ U; rw [mem_singleton_iff.mp x.2]; exact y.2⟩,
        Subtype.ext (mem_singleton_iff.mp x.2)⟩
      invFun := fun x => ⟨x.1.1, congrArg Subtype.val (mem_singleton_iff.mp x.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let m := Path.Homotopic.Quotient.mk γ
  exact ⟨(e A).trans ((Equiv.ofBijective (hp.monodromy m) (hp.monodromy_bijective m)).trans
    (e B).symm)⟩

/-- A planar normal map on a spanning salient cone is injective if its
restriction over the nonzero target values is a covering and its only
zero is the origin. -/
theorem injective_normalMap_planar_of_isCoveringMapOn
    (C : PointedCone ℝ E) (hC : IsClosed (C : Set E)) (hsal : C.lineal = ⊥)
    (hspan : Submodule.span ℝ (C : Set E) = ⊤) (hdim : Module.finrank ℝ E = 2)
    (A : E →ₗ[ℝ] E)
    (hcov : IsCoveringMapOn (variationalInequalityNormalMap (C : Set E) A) ({0} : Set E)ᶜ)
    (hzero : ∀ x, variationalInequalityNormalMap (C : Set E) A x = 0 ↔ x = 0) :
    Function.Injective (variationalInequalityNormalMap (C : Set E) A) := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨b, hb⟩ := C.exists_basis_finTwo_of_finrank_eq_two hC hsal hspan hdim
  let F := variationalInequalityNormalMap (C : Set E) A
  let P := bestApprox (C : Set E)
  let J (x : E) := Finset.univ.filter fun i => 0 < b.repr (P x) i
  let Q := supportConeProjection b
  let L (s : Finset (Fin 2)) := A ∘ₗ (Q s).toLinearMap + LinearMap.id - (Q s).toLinearMap
  have hP (x : E) : P x = Q (J x) x := bestApprox_eq_supportConeProjection hC b hb x
  have hF (x : E) : F x = L (J x) x := by
    change A (P x) + x - P x = _
    rw [hP x]
    rfl
  let U := {y : E | 0 < inner ℝ y (b 0) ∧ inner ℝ y (b 1) < 0}
  have hl (i : Fin 2) : Continuous fun y : E => inner ℝ y (b i) :=
    continuous_id.inner continuous_const
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_and]
    exact (isOpen_lt continuous_const (hl 0)).inter (isOpen_lt (hl 1) continuous_const)
  have hUne : U.Nonempty := by
    let T := b.constr ℝ ![(1 : ℝ), -1]
    let y := (InnerProductSpace.toDual ℝ E).symm T.toContinuousLinearMap
    have hy (i : Fin 2) : inner ℝ y (b i) = ![(1 : ℝ), -1] i := by
      rw [InnerProductSpace.toDual_symm_apply]
      exact b.constr_basis ℝ _ i
    exact ⟨y, by change 0 < inner ℝ y (b 0) ∧ inner ℝ y (b 1) < 0; rw [hy, hy]; norm_num⟩
  obtain ⟨y, hyU, hyreg⟩ := exists_target_away_from_singular_ranges L hU hUne
  have hy₀ : y ≠ 0 := by
    intro h
    have hy := hyU.1
    rw [h, inner_zero_left] at hy
    exact lt_irrefl _ hy
  have hJ (x : E) (hx : F x ∈ ({y, -y} : Set E)) : J x ≠ ∅ := by
    intro he
    have hp₀ : P x = 0 := by simpa [Q, supportConeProjection, he] using hP x
    have hxF : F x = x := by
      change A (P x) + x - P x = x
      rw [hp₀, map_zero, zero_add, sub_zero]
    have hle := inner_sub_bestApprox_le_zero ⟨0, C.zero_mem⟩ hC C.convex x
    change ∀ z ∈ C, inner ℝ (x - P x) (z - P x) ≤ 0 at hle
    rw [hp₀] at hle
    have hbC (i : Fin 2) : b i ∈ C := hb.symm ▸ PointedCone.subset_hull (mem_range_self i)
    rcases (show F x = y ∨ F x = -y by simpa using hx) with h | h
    · have ha := hle (b 0) (hbC 0)
      rw [sub_zero, sub_zero, hxF.symm.trans h] at ha
      exact hyU.1.not_ge ha
    · have ha := hle (b 1) (hbC 1)
      rw [sub_zero, sub_zero, hxF.symm.trans h, inner_neg_left, neg_nonpos] at ha
      exact hyU.2.not_ge ha
  let Z := {x : E | F x ∈ ({y, -y} : Set E)}
  let k : Z → {s : Finset (Fin 2) // s ≠ ∅} := fun x => ⟨J x, hJ x x.2⟩
  have hk : Function.Injective k := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    have hJuv : J u = J v := congrArg Subtype.val h
    apply Subtype.ext
    have hinj : Function.Injective (L (J u)) := by
      apply hyreg
      rcases (show F u = y ∨ F u = -y by simpa [Z] using hu) with he | he
      · exact ⟨u, (hF u).symm.trans he⟩
      · exact ⟨-u, by rw [map_neg, ← hF u, he, neg_neg]⟩
    have hFv : F v = L (J u) v := hJuv.symm ▸ hF v
    by_cases he : F u = F v
    · exact hinj ((hF u).symm.trans (he.trans hFv))
    have hneg : F u = -F v := by
      rcases (show F u = y ∨ F u = -y by simpa [Z] using hu) with hu' | hu' <;>
        rcases (show F v = y ∨ F v = -y by simpa [Z] using hv) with hv' | hv'
      · exact (he (hu'.trans hv'.symm)).elim
      · rw [hu', hv', neg_neg]
      · rw [hu', hv']
      · exact (he (hu'.trans hv'.symm)).elim
    have huv : u = -v := hinj (by rw [← hF u, map_neg, ← hFv, hneg])
    have hpneg : P u = -P v := by
      rw [hP u, hP v, ← hJuv, huv, map_neg]
    have hpMem (x : E) : P x ∈ C := bestApprox_mem ⟨0, C.zero_mem⟩ hC C.convex x
    have hpL : P u ∈ C.lineal := by
      rw [PointedCone.mem_lineal]
      exact ⟨hpMem u, by rw [hpneg, neg_neg]; exact hpMem v⟩
    have hp0 : P u = 0 := by simpa [hsal] using hpL
    exact (hJ u hu (by simp [J, hp0])).elim
  intro a c h
  by_contra hne
  have ha₀ : F a ≠ 0 := by
    intro hz
    exact hne (((hzero _).mp hz).trans ((hzero _).mp (h.symm.trans hz)).symm)
  let S : Set E := ({0} : Set E)ᶜ
  have hS : IsPathConnected S := isPathConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by rw [hdim]; decide)) 0
  let T := ↥(F ⁻¹' {F a})
  obtain ⟨ep⟩ := nonempty_fiber_equiv_of_covering hcov hS ha₀ hy₀
  obtain ⟨en⟩ := nonempty_fiber_equiv_of_covering hcov hS ha₀ (neg_ne_zero.mpr hy₀)
  let inj : T ⊕ T → Z := Sum.elim
    (fun x => ⟨(ep x).1, Or.inl (mem_singleton_iff.mp (ep x).2)⟩)
    (fun x => ⟨(en x).1, Or.inr (mem_singleton_iff.mp (en x).2)⟩)
  have hyneg : y ≠ -y := by
    intro he
    have hs : (2 : ℝ) • y = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact he
    exact hy₀ ((smul_eq_zero.mp hs).resolve_left (by norm_num))
  have hi : Function.Injective inj := by
    intro x z he
    cases x with
    | inl x =>
      cases z with
      | inl z =>
        exact congrArg Sum.inl (ep.injective (Subtype.ext (congrArg (Subtype.val : Z → E) he)))
      | inr z =>
        have hx := congrArg (F ∘ Subtype.val) he
        exact (hyneg ((mem_singleton_iff.mp (ep x).2).symm.trans
          (hx.trans (mem_singleton_iff.mp (en z).2)))).elim
    | inr x =>
      cases z with
      | inl z =>
        have hx := congrArg (F ∘ Subtype.val) he
        exact (hyneg ((mem_singleton_iff.mp (ep z).2).symm.trans
          (hx.symm.trans (mem_singleton_iff.mp (en x).2)))).elim
      | inr z =>
        exact congrArg Sum.inr (en.injective (Subtype.ext (congrArg (Subtype.val : Z → E) he)))
  let : Finite T := Finite.of_injective (fun t => k (inj (Sum.inl t)))
    (hk.comp (hi.comp Sum.inl_injective))
  let : Fintype T := Fintype.ofFinite T
  have hc : 1 < Fintype.card T :=
    Fintype.one_lt_card_iff.mpr ⟨⟨a, rfl⟩, ⟨c, h.symm⟩, fun he => hne (congrArg Subtype.val he)⟩
  have hbnd := Fintype.card_le_of_injective (k ∘ inj) (hk.comp hi)
  rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_finset, Fintype.card_fin] at hbnd
  omega

end AffineVI
