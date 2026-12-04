/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineCriticalOrientation
import Numlib.Optimization.Constrained.ProjectionChartOrientation
import NumlibSurface.FacchineiPang.Chapter05.Section03.CRCQStrongStability

/-!
# Realized gradient bases of the critical cone

The bordered determinant test uses a basis of the active gradients on
each realized critical face. Inactive inequalities are strict at its
relative interior witness.
-/

open AffineVI Constrained ConvexAnalysis Set
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => EuclideanSpace ℝ (Fin m)
local notation "JMat" => Matrix (Fin n) (Fin n) ℝ

private def criticalTight (g : Fin m → E → ℝ) (x p : E) : Set (Fin m) :=
  {i ∈ activeSet g x | ⟪p, gradient (g i) x⟫ = 0}

/-- The gradient rows indexed by a basis of the active rows at a
realizable direction on the critical cone in **Theorem 5.3.24(i)** of
[facchinei2003finite]. The tight rows consist of the positive multiplier
rows and the biactive rows tight at the direction. -/
def IsCriticalConeGradientBasis (g : Fin m → E → ℝ) (x : E) (C : Set E)
    (J : Finset (Fin m)) : Prop :=
  ∃ p ∈ C, (J : Set (Fin m)) ⊆ criticalTight g x p ∧
    LinearIndependent ℝ (fun i : J => gradient (g i) x) ∧
    Submodule.span ℝ ((fun i => gradient (g i) x) '' (J : Set (Fin m))) =
      Submodule.span ℝ ((fun i => gradient (g i) x) '' criticalTight g x p)

private theorem exists_gradientBasis (g : Fin m → E → ℝ) (x p : E) :
    ∃ J : Finset (Fin m), (J : Set (Fin m)) ⊆ criticalTight g x p ∧
      LinearIndependent ℝ (fun i : J => gradient (g i) x) ∧
      Submodule.span ℝ ((fun i => gradient (g i) x) '' (J : Set (Fin m))) =
        Submodule.span ℝ ((fun i => gradient (g i) x) '' criticalTight g x p) := by
  classical
  let a (i : Fin m) := gradient (g i) x
  let I := criticalTight g x p
  have he : LinearIndepOn ℝ a ∅ := linearIndepOn_empty ℝ a
  let S := he.extend (empty_subset I)
  let J := (Set.toFinite S).toFinset
  have hJ : (J : Set (Fin m)) = S := Set.Finite.coe_toFinset _
  refine ⟨J, ?_, ?_, ?_⟩
  · rw [hJ]
    exact he.extend_subset (empty_subset I)
  · change LinearIndepOn ℝ a (J : Set (Fin m))
    rw [hJ]
    exact he.linearIndepOn_extend (empty_subset I)
  · change Submodule.span ℝ (a '' (J : Set (Fin m))) = Submodule.span ℝ (a '' I)
    rw [hJ]
    exact le_antisymm (Submodule.span_mono (image_mono (he.extend_subset (empty_subset I))))
      (Submodule.span_le.mpr (he.image_subset_span_image_extend (empty_subset I)))

private theorem signedKKT_det_sign_iff (g : Fin m → E → ℝ) (x : E) (L : JMat)
    {J : Finset (Fin m)} (hJ : LinearIndependent ℝ (fun i : J => gradient (g i) x))
    (σ : ℝ) :
    let R := (Submodule.span ℝ ((fun i => gradient (g i) x) '' (J : Set (Fin m))))ᗮ
    let P := R.starProjection.toLinearMap
    0 < σ * (signedKKTMatrix (J := J) L (fun i => gradient (g i) x)).det ↔
      0 < σ * (L.toEuclideanLin.comp P + 1 - P).det := by
  dsimp only
  let T := (supportedGradientMap g J x).toLinearMap
  let R := (Submodule.span ℝ ((fun i => gradient (g i) x) '' (J : Set (Fin m))))ᗮ
  have hRange : T.range = Submodule.span ℝ
      ((fun i => gradient (g i) x) '' (J : Set (Fin m))) := by
    change (supportedGradientMap g J x).toLinearMap.range = _
    rw [range_supportedGradientMap]
    congr 1
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hR : R = T.adjoint.ker := by
    rw [← LinearMap.orthogonal_range, hRange]
  have hT := (supportedGradientMap_injective_iff g J x).mpr hJ
  have hOne : (1 : E →ₗ[ℝ] E).IsCoercive := by
    refine ⟨1, one_pos, ?_⟩
    intro v
    simp
  let Q := schurProjectionOperator (1 : E →ₗ[ℝ] E) hOne T hT
  have heQ : Q = R.starProjection := by
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨l, hl, hw⟩ := schurProjectionOperator_exists_multiplier
      (1 : E →ₗ[ℝ] E) hOne T hT z
    change Q z + T l = z at hl
    have hmem : Q z ∈ R := by rw [hR]; exact LinearMap.mem_ker.mpr hw
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem
    intro v hv
    have hres : z - Q z = T l := by
      calc
        z - Q z = (Q z + T l) - Q z := congrArg (fun t => t - Q z) hl.symm
        _ = _ := add_sub_cancel_left _ _
    rw [hres, ← T.adjoint_inner_right, LinearMap.mem_ker.mp (hR ▸ hv), inner_zero_right]
  have hOneSymm : (1 : E →ₗ[ℝ] E).IsSymmetric := LinearMap.IsSymmetric.id
  obtain ⟨hpos, hdet⟩ := projectionNormalChart_det_mul_projectionSaddleOperator_det
    L.toEuclideanLin 1 hOne hOneSymm T hT
  change (1 + (L.toEuclideanLin - 1) ∘ₗ Q.toLinearMap).det *
      (projectionSaddleOperator 1 T).toLinearMap.det =
      (projectionSaddleOperator (L.toEuclideanLin + 1 - 1) T).toLinearMap.det at hdet
  rw [add_sub_cancel_right, projectionSaddleOperator_det_eq_signedKKTMatrix g x L, heQ] at hdet
  have hMap : 1 + (L.toEuclideanLin - 1) ∘ₗ R.starProjection.toLinearMap =
      L.toEuclideanLin.comp R.starProjection.toLinearMap + 1 - R.starProjection.toLinearMap := by
    rw [LinearMap.sub_comp]
    change 1 + (L.toEuclideanLin.comp R.starProjection.toLinearMap -
      LinearMap.id.comp R.starProjection.toLinearMap) = _
    rw [LinearMap.id_comp]
    abel
  rw [hMap] at hdet
  rw [← hdet, ← mul_assoc]
  exact ⟨fun h => pos_of_mul_pos_left h hpos.le, fun h => mul_pos h hpos⟩

private theorem criticalCone_eq_signed_halfspaces {F : E → E} {g : Fin m → E → ℝ}
    {x : E} {ell : M}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hell : ell ∈ inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x)) :
    let α := {i : Fin m // i ∈ activeSet g x ∧ 0 < ell i}
    let a : activeSet g x ⊕ α → E :=
      Sum.elim (fun i => gradient (g i) x) (fun i => -gradient (g i) x)
    criticalConeAt (inequalityFeasible g) x (-F x) = {p | ∀ i, ⟪p, a i⟫ ≤ 0} := by
  dsimp only
  let h : Fin 0 → E → ℝ := fun _ _ => 0
  have hk : feasible h g = inequalityFeasible g := by
    ext p
    simp [mem_feasible, inequalityFeasible, h]
  have hKKT : IsVIKKTPoint F h g x 0 (fun i => ell i) := by
    rw [isVIKKTPoint_iff, hk]
    refine ⟨hx.1, ?_, hell.1, fun i => ?_⟩
    · simpa [vectorLagrangian] using hell.2.2
    · by_cases hi : i ∈ activeSet g x
      · rw [mem_activeSet.mp hi, mul_zero]
      · rw [hell.2.1 i hi, zero_mul]
  have he := criticalConeAt_eq_criticalCone_of_isVIKKTPoint
    (hM.isAbadiePoint (fun i => i.elim0) hg) hKKT
  rw [hk] at he
  rw [he]
  ext p
  simp only [Constrained.mem_criticalCone, mem_ofPred_eq, IsEmpty.forall_iff, true_and,
    Sum.forall, Sum.elim_inl, Sum.elim_inr, inner_neg_right, neg_nonpos,
    ← inner_gradient_left]
  constructor
  · rintro ⟨hp, hz⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rcases (hell.1 i).lt_or_eq' with hi | hi
      · rw [real_inner_comm, hp i i.2 hi]
      · rw [real_inner_comm]
        exact hz i i.2 hi
    · rw [real_inner_comm, hp i i.2.1 i.2.2]
  · rintro ⟨hle, hge⟩
    refine ⟨fun i hi hp => ?_, fun i hi _ => ?_⟩
    · rw [real_inner_comm]
      exact le_antisymm (hle ⟨i, hi⟩) (hge ⟨i, hi, hp⟩)
    · rw [real_inner_comm]
      exact hle ⟨i, hi⟩

/-- For each original multiplier, coherent orientation of its critical
normal map is equivalent to the common nonzero signs of the bordered
matrices in **Theorem 5.3.24(i)** of [facchinei2003finite]. -/
theorem theorem_5_3_24_i_iff_coherentlyOriented
    {F : E → E} {g : Fin m → E → ℝ} {x : E} {ell : M}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hell : ell ∈ inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x)) :
    let C := criticalConeAt (inequalityFeasible g) x (-F x)
    let L := fixedInequalityLagrangianJacobian F g x ell
    IsCoherentlyOriented (variationalInequalityNormalMap C L.toEuclideanLin) ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ J, IsCriticalConeGradientBasis g x C J →
        0 < σ * (signedKKTMatrix (J := J) L (fun i => gradient (g i) x)).det := by
  classical
  dsimp only
  let C := criticalConeAt (inequalityFeasible g) x (-F x)
  let L := fixedInequalityLagrangianJacobian F g x ell
  let a (i : Fin m) := gradient (g i) x
  let α := {i : Fin m // i ∈ activeSet g x ∧ 0 < ell i}
  let r : activeSet g x ⊕ α → E := Sum.elim (fun i => a i) (fun i => -a i)
  have hC : C = {p | ∀ i, ⟪p, r i⟫ ≤ 0} := criticalCone_eq_signed_halfspaces hg hx hM hell
  let S (p : E) := Submodule.span ℝ (a '' criticalTight g x p)
  have hspan (p : E) :
      Submodule.span ℝ (r '' {i | ⟪p, r i⟫ = 0}) = S p := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨(i | i), hi, rfl⟩
      · exact Submodule.subset_span ⟨i, ⟨i.2, hi⟩, rfl⟩
      · apply Submodule.neg_mem
        refine Submodule.subset_span ⟨i, ⟨i.2.1, ?_⟩, rfl⟩
        change ⟪p, -a i⟫ = 0 at hi
        rwa [inner_neg_right, neg_eq_zero] at hi
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl ⟨i, hi.1⟩, hi.2, rfl⟩
  have hOrient := isCoherentlyOriented_normalMap_homogeneousHalfspaces_iff r L.toEuclideanLin
  dsimp only at hOrient
  rw [← hC] at hOrient
  simp only [hspan] at hOrient
  rw [hOrient]
  constructor
  · rintro ⟨σ, hσ, hs⟩
    refine ⟨σ, hσ, fun J ⟨p, hp, _, hind, hS⟩ => ?_⟩
    apply (signedKKT_det_sign_iff g x L hind σ).mpr
    change Submodule.span ℝ (a '' (J : Set (Fin m))) = S p at hS
    have hproj := congrArg (fun T : Submodule ℝ E => Tᗮ.starProjection) hS
    change 0 < σ * (L.toEuclideanLin.comp
      (Submodule.span ℝ (a '' (J : Set (Fin m))))ᗮ.starProjection.toLinearMap + 1 -
      (Submodule.span ℝ (a '' (J : Set (Fin m))))ᗮ.starProjection.toLinearMap).det
    rw [hproj]
    exact hs p hp
  · rintro ⟨σ, hσ, hs⟩
    refine ⟨σ, hσ, fun p hp => ?_⟩
    obtain ⟨J, hsub, hind, hS⟩ := exists_gradientBasis g x p
    have hsign := (signedKKT_det_sign_iff g x L hind σ).mp (hs J ⟨p, hp, hsub, hind, hS⟩)
    change Submodule.span ℝ (a '' (J : Set (Fin m))) = S p at hS
    have hproj := congrArg (fun T : Submodule ℝ E => Tᗮ.starProjection) hS
    change 0 < σ * (L.toEuclideanLin.comp
      (Submodule.span ℝ (a '' (J : Set (Fin m))))ᗮ.starProjection.toLinearMap + 1 -
      (Submodule.span ℝ (a '' (J : Set (Fin m))))ᗮ.starProjection.toLinearMap).det at hsign
    rwa [hproj] at hsign

/-- The actual directional normal map is injective exactly when the
printed gradient-basis test in **Theorem 5.3.24(i)** of
[facchinei2003finite] holds for some multiplier. -/
theorem theorem_5_3_24_i_iff_injective_directional_model
    (d : BrouwerDegree E) {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ i, Continuous (g i)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x) :
    let K := inequalityFeasible g
    let C := criticalConeAt K x (-F x)
    let Λ := inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x)
    let N := variationalInequalityNormalMap K F
    Function.Injective (bouligandDerivative N (x - F x)) ↔
      ∃ ell ∈ Λ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ J, IsCriticalConeGradientBasis g x C J →
        0 < σ * (signedKKTMatrix (J := J) (fixedInequalityLagrangianJacobian F g x ell)
          (fun i => gradient (g i) x)).det := by
  dsimp only
  obtain ⟨_, hΛ, _, _, hD, hFamily⟩ :=
    theorem_5_3_24_critical_models_of_mfcq_crcq d hF hgc hg hcv hx hM hCRC
  have hgd (i : Fin m) := (hg i).differentiableAt (by decide)
  have he (ell : M) (hell : ell ∈ inequalityMultiplierSet
      (activeSet g x) (fun i => gradient (g i) x) (F x)) := by
    obtain ⟨_, _, _, _, _, _, hEll, _⟩ := hFamily ell hell
    have hi := theorem_5_3_24_i_iff_coherentlyOriented hgd hx hM hell
    dsimp only at hi
    exact hD.trans (hEll.trans hi)
  constructor
  · intro h
    obtain ⟨ell, hell⟩ := hΛ
    exact ⟨ell, hell, (he ell hell).mp h⟩
  · rintro ⟨ell, hell, h⟩
    exact (he ell hell).mpr h


/-- The strong stability and bordered-matrix clauses of **Theorem
5.3.24** of [facchinei2003finite] under MFCQ and feasible-relative CRCQ.
The complete test combines the realized critical gradient determinants
with the common nonzero sign of the actual limiting Jacobians. -/
theorem theorem_5_3_24_a_iff_i_and_actual_sign_of_mfcq_crcq
    (d : BrouwerDegree E) {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hFc : ContinuousOn F (inequalityFeasible g)) (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ i, Continuous (g i)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x) :
    let K := inequalityFeasible g
    let C := criticalConeAt K x (-F x)
    let Λ := inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x)
    let N := variationalInequalityNormalMap K F
    let matrixTest := ∃ ell ∈ Λ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ J, IsCriticalConeGradientBasis g x C J →
        0 < σ * (signedKKTMatrix (J := J) (fixedInequalityLagrangianJacobian F g x ell)
          (fun i => gradient (g i) x)).det
    let actualSign := ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ A ∈ limitingJacobianWithin N univ (x - F x), 0 < (σ : ℝ) * A.toLinearMap.det
    IsVIStronglyStableSolution K F x ↔ matrixTest ∧ actualSign := by
  obtain ⟨hab, hbc, hcd⟩ := theorem_5_3_24_of_mfcq_crcq d hFc hF hgc hg hcv hx hM hCRC
  have hdi := theorem_5_3_24_i_iff_injective_directional_model d hF hgc hg hcv hx hM hCRC
  exact hab.trans (hbc.trans (hcd.trans (and_congr hdi Iff.rfl)))

end FacchineiPang.Chapter05
