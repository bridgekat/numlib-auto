/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Numlib.Analysis.Analytic.RestrictedDerivativeRanks

/-!
# Finite families of coordinates for regular projection pieces
-/

open Module Set

namespace RealAnalyticGeometry

/-- The continuous linear map given by selected coordinates of a fixed basis. -/
noncomputable def coordinateSelection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (i : Fin n → Fin (finrank ℝ E)) :
    E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun j => (Module.finBasis ℝ E).dualBasis (i j))).toContinuousLinearMap

/-- Evaluating a selected coordinate recovers the corresponding basis coordinate. -/
@[simp]
theorem coordinateSelection_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (i : Fin n → Fin (finrank ℝ E)) (x : E) (j : Fin n) :
    coordinateSelection E i x j = (Module.finBasis ℝ E).dualBasis (i j) x := rfl

/-- Any subspace of dimension `n` admits an injective projection onto `n`
coordinates from the fixed ambient basis. -/
theorem exists_injOn_coordinateSelection {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) {n : ℕ} (hV : finrank ℝ V = n) :
    ∃ i : Fin n ↪ Fin (finrank ℝ E), InjOn (coordinateSelection E i) V := by
  classical
  let b := (Module.finBasis ℝ E).dualBasis
  let φ : Fin (finrank ℝ E) → Module.Dual ℝ V := V.subtype.dualMap ∘ b
  have hφ : Submodule.span ℝ (range φ) = ⊤ := by
    rw [show range φ = V.subtype.dualMap '' range b from range_comp _ _,
      ← Submodule.map_span, b.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr (LinearMap.dualMap_surjective_of_injective V.injective_subtype)]
  obtain ⟨p, hp, hspan, hind⟩ : ∃ p : Fin n → Module.Dual ℝ V,
      (∀ j, p j ∈ range φ) ∧ Submodule.span ℝ (range p) = ⊤ ∧
        LinearIndependent ℝ p := by
    have hd : finrank ℝ (Submodule.span ℝ (range φ)) = n := by
      rw [hφ, finrank_top, Subspace.dual_finrank_eq, hV]
    rw [← hd]
    obtain ⟨p, hp, hspan, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range φ)
    exact ⟨p, hp, hspan.trans hφ, hi⟩
  choose i hi using hp
  have hii : Function.Injective i := fun _ _ he =>
    hind.injective ((hi _).symm.trans ((congrArg φ he).trans (hi _)))
  let j : Fin n ↪ Fin (finrank ℝ E) := ⟨i, hii⟩
  refine ⟨j, ?_⟩
  intro x hx y hy hxy
  let T : Module.Dual ℝ V →ₗ[ℝ] ℝ :=
    Module.Dual.eval ℝ V ⟨x, hx⟩ - Module.Dual.eval ℝ V ⟨y, hy⟩
  have hT : Submodule.span ℝ (range p) ≤ T.ker := Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    rw [← hi k]
    change b (i k) x - b (i k) y = 0
    exact sub_eq_zero.mpr (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z k) hxy))
  apply (Module.finBasis ℝ E).repr.injective
  ext k
  have hk : φ k ∈ T.ker := hT (hspan ▸ Submodule.mem_top)
  change b k x - b k y = 0 at hk
  simpa only [b, Basis.dualBasis_apply] using sub_eq_zero.mp hk

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Coordinate projections from fixed finite families complement a regular
equation and a projection of prescribed rank on its tangent kernel. -/
theorem exists_coordinateSelections_bijective_stack
    (A : E →L[ℝ] F) (L : E →L[ℝ] H) (hA : Function.Surjective A) {r : ℕ}
    (hr : finrank ℝ (L.toLinearMap.domRestrict A.ker).range = r) :
    ∃ (p : Fin r ↪ Fin (finrank ℝ H))
      (q : Fin (finrank ℝ E - finrank ℝ F - r) ↪ Fin (finrank ℝ E)),
      InjOn (coordinateSelection H p) (L.toLinearMap.domRestrict A.ker).range ∧
      Function.Bijective ((A.prod ((coordinateSelection H p).comp L)).prod
        (coordinateSelection E q)) := by
  let R := L.toLinearMap.domRestrict A.ker
  obtain ⟨p, hp⟩ := exists_injOn_coordinateSelection R.range hr
  let P := coordinateSelection H p
  let B := A.prod (P.comp L)
  have hP : Function.Injective (P.toLinearMap.domRestrict R.range) := by
    intro x y hxy
    exact Subtype.ext (hp x.property y.property hxy)
  have hPR : finrank ℝ ((P.comp L).toLinearMap.domRestrict A.ker).range = r := by
    change finrank ℝ (P.toLinearMap.comp R).range = r
    rw [LinearMap.range_comp, ← LinearMap.range_domRestrict,
      LinearMap.finrank_range_of_inj hP, hr]
  have hRank : finrank ℝ B.range = finrank ℝ F + r := by
    change finrank ℝ (A.toLinearMap.prod (P.comp L).toLinearMap).range = _
    rw [LinearMap.finrank_range_prod_eq_add_finrank_range_domRestrict_ker,
      (LinearMap.range_eq_top.mpr hA : A.range = ⊤), finrank_top, hPR]
  have hNull : finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ E :=
    B.toLinearMap.finrank_range_add_finrank_ker
  have hKer : finrank ℝ B.ker = finrank ℝ E - finrank ℝ F - r := by omega
  obtain ⟨q, hq⟩ := exists_injOn_coordinateSelection B.ker hKer
  let Q := coordinateSelection E q
  let T := B.prod Q
  have hTi : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun x hx => by
    have hBx : x ∈ B.ker := congrArg Prod.fst hx
    have hQx : Q x = Q 0 := (congrArg Prod.snd hx).trans Q.map_zero.symm
    exact hq hBx (Submodule.zero_mem _) hQx
  have hTdim : finrank ℝ E =
      finrank ℝ ((F × EuclideanSpace ℝ (Fin r)) ×
        EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ F - r))) := by
    simp only [finrank_prod, finrank_euclideanSpace_fin]
    omega
  let e := LinearEquiv.ofInjectiveOfFinrankEq T.toLinearMap hTi hTdim
  exact ⟨p, q, hp, e.bijective⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
/-- If the lower-rank coordinates make the equation stack surjective,
they are injective on the restricted image of matching dimension. -/
theorem injOn_restricted_range_of_surjective_stack
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (A : E →L[ℝ] F) (L : E →L[ℝ] H) (P : H →L[ℝ] U)
    (hsurj : Function.Surjective (A.prod (P.comp L)))
    (hr : finrank ℝ (L.toLinearMap.domRestrict A.ker).range = finrank ℝ U) :
    InjOn P (L.toLinearMap.domRestrict A.ker).range := by
  let R := L.toLinearMap.domRestrict A.ker
  let Q := P.toLinearMap.domRestrict R.range
  have hQ : Function.Surjective Q := by
    intro u
    obtain ⟨x, hx⟩ := hsurj (0, u)
    have hxA : x ∈ A.ker := congrArg Prod.fst hx
    exact ⟨⟨L x, ⟨⟨x, hxA⟩, rfl⟩⟩, congrArg Prod.snd hx⟩
  have hQi : Function.Injective Q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mpr hQ
  intro x hx y hy hxy
  exact congrArg Subtype.val (hQi (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)

end RealAnalyticGeometry
