/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.FullActiveBlocks
import Numlib.Analysis.Variational.Inequality.AffineCriticalOrientation
import Numlib.Optimization.Constrained.ProjectionChartOrientation
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.CRCQStrongStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCSmoothStability

/-!
# Realized gradient bases of the critical cone

The bordered determinant test uses a basis of the active gradients on
each realized critical face. Inactive inequalities are strict at its
relative interior witness.
-/

open AffineVI Constrained ConvexAnalysis Filter Optimization Set Topology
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

private theorem continuous_fixedInequalityLagrangianJacobian
    {F : E → E} {g : Fin m → E → ℝ} {x : E} (hF : DifferentiableAt ℝ F x)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) x) :
    Continuous (fixedInequalityLagrangianJacobian F g x) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let L (ell : M) := fderiv ℝ F x + ∑ j, ell j • Optimization.hessianOperator (g j) x
  have hL (ell : M) :
      fderiv ℝ (fun y => F y + ∑ j, ell j • gradient (g j) y) x = L ell := by
    have hd (j : Fin m) : HasFDerivAt (fun y => ell j • gradient (g j) y)
        (ell j • Optimization.hessianOperator (g j) x) x :=
      (hasFDerivAt_gradient_hessianOperator (hg j)).const_smul (ell j)
    apply HasFDerivAt.fderiv
    convert hF.hasFDerivAt.add (HasFDerivAt.sum (u := Finset.univ) fun j _ => hd j) using 1
    funext y
    simp only [Pi.add_apply, Finset.sum_apply]
  have hLc : Continuous L :=
    continuous_const.add (continuous_finsetSum _ fun j _ =>
      (PiLp.continuous_apply 2 (β := fun _ : Fin m => ℝ) j).smul continuous_const)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hEq (ell : M) :
      fixedInequalityLagrangianJacobian F g x ell i j = b.coord i (L ell (b j)) := by
    rw [fixedInequalityLagrangianJacobian, hL, LinearMap.toMatrix_apply]
    rfl
  simp only [hEq]
  exact (((b.coord i).continuous_of_finiteDimensional).comp (hLc.clm_apply continuous_const))

private theorem convex_fixed_multiplierSet (g : Fin m → E → ℝ) (x f : E) :
    Convex ℝ (inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) f) := by
  intro ell hell ell' hell' a b ha hb hab
  refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
  · change 0 ≤ a * ell i + b * ell' i
    exact add_nonneg (mul_nonneg ha (hell.1 i)) (mul_nonneg hb (hell'.1 i))
  · change a * ell i + b * ell' i = 0
    rw [hell.2.1 i hi, hell'.2.1 i hi]
    simp
  · change f + ∑ i, (a * ell i + b * ell' i) • gradient (g i) x = 0
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [eq_neg_of_add_eq_zero_right hell.2.2, eq_neg_of_add_eq_zero_right hell'.2.2,
      ← add_smul, hab, one_smul, add_neg_cancel]

/-- If the directional normal map is injective, the bordered matrices from
every critical gradient basis have a single nonzero sign across the whole
base multiplier set. The multiplier set is convex and the determinant of
one fixed reference basis cannot change sign along it. -/
theorem exists_uniform_criticalBasis_sign_of_injective
    (d : BrouwerDegree E) {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 1 F x) (hgc : ∀ j, Continuous (g j))
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) x) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x)
    (hi : Function.Injective (bouligandDerivative (variationalInequalityNormalMap
      (inequalityFeasible g) F) (x - F x))) :
    let C := criticalConeAt (inequalityFeasible g) x (-F x)
    let Λ := inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x)
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ell ∈ Λ, ∀ J, IsCriticalConeGradientBasis g x C J →
      0 < σ * (signedKKTMatrix (J := J) (fixedInequalityLagrangianJacobian F g x ell)
        (fun i => gradient (g i) x)).det := by
  classical
  dsimp only
  let C := criticalConeAt (inequalityFeasible g) x (-F x)
  let Λ := inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x)
  let detAt (J : Finset (Fin m)) (ell : M) :=
    (signedKKTMatrix (J := J) (fixedInequalityLagrangianJacobian F g x ell)
      (fun i => gradient (g i) x)).det
  obtain ⟨_, hΛ, _, _, hDcoh, hModel⟩ :=
    theorem_5_3_24_critical_models_of_mfcq_crcq d hF hgc hg hcv hx hM hCRC
  obtain ⟨ell₀, hell₀⟩ : Λ.Nonempty := hΛ
  have hgc' (i : Fin m) := (hg i).differentiableAt (by decide)
  have hSigns (ell : M) (hell : ell ∈ Λ) :
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ J, IsCriticalConeGradientBasis g x C J →
        0 < σ * detAt J ell := by
    obtain ⟨_, _, _, _, _, _, hcoh, _⟩ := hModel ell hell
    exact (theorem_5_3_24_i_iff_coherentlyOriented hgc' hx hM hell).mp (hcoh.mp (hDcoh.mp hi))
  have h0 : (0 : E) ∈ C := by
    change (0 : E) ∈ criticalConeAt (inequalityFeasible g) x (-F x)
    rw [criticalCone_eq_signed_halfspaces hgc' hx hM hell₀]
    simp
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀, IsCriticalConeGradientBasis g x C J₀ := by
    obtain ⟨J, hA, hB, hS⟩ := exists_gradientBasis g x 0
    exact ⟨J, 0, h0, hA, hB, hS⟩
  obtain ⟨σ, hσ, hSign₀⟩ := hSigns ell₀ hell₀
  have hdet : Continuous (fun ell : M => σ * detAt J₀ ell) := by
    apply continuous_const.mul
    exact ((continuous_fixedInequalityLagrangianJacobian
      (hF.differentiableAt one_ne_zero) hg).matrix_fromBlocks continuous_const continuous_const
      continuous_const).matrix_det
  let T := (fun ell : M => σ * detAt J₀ ell) '' Λ
  have hT : IsPreconnected T :=
    (convex_fixed_multiplierSet g x (F x)).isPreconnected.image _ hdet.continuousOn
  have hT0 : 0 ∉ T := by
    rintro ⟨ell, hell, hzero⟩
    obtain ⟨τ, _, hτ⟩ := hSigns ell hell
    exact (mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num)
      (right_ne_zero_of_mul (hτ J₀ hJ₀).ne')) hzero
  refine ⟨σ, hσ, fun ell hell J hJ => ?_⟩
  have hpos : 0 < σ * detAt J₀ ell := by
    by_contra! hn
    have himage₀ : σ * detAt J₀ ell₀ ∈ T := mem_image_of_mem _ hell₀
    have himage : σ * detAt J₀ ell ∈ T := mem_image_of_mem _ hell
    exact hT0 (hT.Icc_subset himage himage₀ ⟨hn, (hSign₀ J₀ hJ₀).le⟩)
  obtain ⟨τ, hτ, hSign⟩ := hSigns ell hell
  have he : τ = σ := by
    rcases hτ with rfl | rfl <;> rcases hσ with rfl | rfl <;> try rfl
    all_goals
      have ht := hSign J₀ hJ₀
      simp only [one_mul, neg_one_mul] at hpos ht
      linarith
  simpa only [he] using hSign J hJ

private theorem isCriticalConeGradientBasis_of_exact_active_direction
    {F : E → E} {g : Fin m → E → ℝ} {x p : E} {T : Set (Fin m)}
    {J : Finset (Fin m)} {ell : M}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hblock : isSCOCBlock (activeSet g x) (fun i => gradient (g i) x) (F x) J ell)
    (hT : T ⊆ activeSet g x) (hJ : (J : Set (Fin m)) ⊆ T)
    (hspan : Submodule.span ℝ ((fun i => gradient (g i) x) '' (J : Set (Fin m))) =
      Submodule.span ℝ ((fun i => gradient (g i) x) '' T))
    (hzero : ∀ i ∈ T, fderiv ℝ (g i) x p = 0)
    (hstrict : ∀ i ∈ activeSet g x, i ∉ T → fderiv ℝ (g i) x p < 0) :
    IsCriticalConeGradientBasis g x (criticalConeAt (inequalityFeasible g) x (-F x)) J := by
  have hp : p ∈ criticalConeAt (inequalityFeasible g) x (-F x) := by
    rw [criticalCone_eq_signed_halfspaces hg hx hM hblock.2.2.1]
    intro i
    rcases i with i | i
    · change ⟪p, gradient (g i) x⟫ ≤ 0
      rw [real_inner_comm, inner_gradient_left]
      by_cases hi : (i : Fin m) ∈ T
      · rw [hzero i hi]
      · exact (hstrict i i.2 hi).le
    · change ⟪p, -gradient (g i) x⟫ ≤ 0
      have hi : (i : Fin m) ∈ J := by
        by_contra hn
        exact i.2.2.ne' (hblock.2.2.2 i hn)
      rw [inner_neg_right, real_inner_comm, inner_gradient_left, hzero i (hJ hi), neg_zero]
  have hEq : criticalTight g x p = T := by
    ext i
    constructor
    · rintro ⟨hi, he⟩
      by_contra hn
      rw [real_inner_comm, inner_gradient_left] at he
      exact (hstrict i hi hn).ne he
    · intro hi
      refine ⟨hT hi, ?_⟩
      rw [real_inner_comm, inner_gradient_left, hzero i hi]
  exact ⟨p, hp, hEq.symm ▸ hJ, hblock.2.1, hEq.symm ▸ hspan⟩

/-- The exact active-set incidence property at the base point turns the
directional criterion of **Theorem 5.3.24(d)** into strong stability.
Each nearby projection selects a chart whose supported block spans its
entire active set. Incidence realizes that span on a critical face at the
base, so its determinant is covered by the common critical sign. -/
theorem theorem_5_3_24_a_iff_d_of_active_incidence
    (d : BrouwerDegree E) {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hFc : ContinuousOn F (inequalityFeasible g)) (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ i, Continuous (g i)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x)
    (hinc : ∀ᶠ y in 𝓝[inequalityFeasible g] x, activeSet g y ⊆ activeSet g x ∧
      ∃ p : E, (∀ i ∈ activeSet g y, fderiv ℝ (g i) x p = 0) ∧
        (∀ i ∈ activeSet g x, i ∉ activeSet g y → fderiv ℝ (g i) x p < 0)) :
    IsVIStronglyStableSolution (inequalityFeasible g) F x ↔ Function.Injective
      (bouligandDerivative (variationalInequalityNormalMap (inequalityFeasible g) F)
        (x - F x)) := by
  classical
  let K := inequalityFeasible g
  let z := x - F x
  let P := bestApprox K
  let N := variationalInequalityNormalMap K F
  let A := fderiv ℝ F x
  obtain ⟨hab, hbc, hcd⟩ := theorem_5_3_24_of_mfcq_crcq d hFc hF hgc hg hcv hx hM hCRC
  refine ⟨fun h => (hcd.mp (hbc.mp (hab.mp h))).1, fun hi => ?_⟩
  have hK : K = ⋂ i, {q | g i q ≤ 0} := by ext q; simp [K, inequalityFeasible]
  have hcl : IsClosed K := hK ▸ isClosed_iInter fun i => isClosed_le (hgc i) continuous_const
  have hc : Convex ℝ K := hK ▸ convex_iInter fun i => by simpa using (hcv i).convex_le 0
  have hne : K.Nonempty := ⟨x, hx.1⟩
  have hp : P z = x := (sub_eq_zero.mp ((isVariationalInequalitySolution_iff_naturalMap_eq_zero
    hne hcl hc).mp hx)).symm
  have hpC : Continuous P := (lipschitzWith_bestApprox hne hcl hc).continuous
  have hpK (y : E) : P y ∈ K := bestApprox_mem hne hcl hc y
  have hPt : Tendsto P (𝓝 z) (𝓝[K] x) := tendsto_nhdsWithin_iff.mpr
    ⟨hp ▸ hpC.continuousAt, Eventually.of_forall hpK⟩
  have hNc : Continuous N :=
    ((continuousOn_univ.mp (hFc.comp hpC.continuousOn (fun y _ => hpK y))).add
      continuous_id).sub hpC
  have hCRC' : IsInequalityCRCQPoint g (P z) := hp.symm ▸ hCRC
  have hg' (i : Fin m) : ContDiffAt ℝ 2 (g i) (P z) := hp.symm ▸ hg i
  have hM' : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g (P z) := by
    rw [hp, show (fun (i : Fin 0) (_ : E) => i.elim0 : Fin 0 → E → ℝ) = fun _ _ => 0
      from funext fun i => i.elim0]
    exact hM
  obtain ⟨l, q, ⟨hl, hq⟩, hsel⟩ :=
    exists_supportedProjectionSelection_with_derivative_of_local_c2_for_blocks
      hgc hcv hg' hM' hCRC'
  let I := supportedProjectionBlocks g z
  let Good : Set I := {j | ∃ T : Set (Fin m), T ⊆ activeSet g x ∧
    (j.1 : Set (Fin m)) ⊆ T ∧
    Submodule.span ℝ ((fun i => gradient (g i) x) '' (j.1 : Set (Fin m))) =
      Submodule.span ℝ ((fun i => gradient (g i) x) '' T) ∧
    ∃ p : E, (∀ i ∈ T, fderiv ℝ (g i) x p = 0) ∧
      (∀ i ∈ activeSet g x, i ∉ T → fderiv ℝ (g i) x p < 0)}
  have hselect : ∀ᶠ y in 𝓝 z, ∃ j : Good, P y = q j.1 y := by
    filter_upwards [hsel, hPt.eventually (hCRC.eventually_active_basis
      (fun i => (hgc i).continuousAt)), hPt.eventually hinc]
      with y ⟨⟨j, hj, _⟩, hcharts⟩ hrank ⟨ha, p, hzero, hstrict⟩
    obtain ⟨B, _, hB, hspan⟩ := exists_supportedProjectionBlock_spanning_active hj
    have hBA : (B : Set (Fin m)) ⊆ activeSet g (P y) := (Classical.choose_spec hB.2).1
    obtain ⟨_, hInd, hSpan⟩ := hrank B hBA hB.1 hspan
    have hInd' : LinearIndependent ℝ (fun i : B => gradient (g i) (P z)) := by
      rw [hp]
      exact hInd
    obtain ⟨k, hk, hky⟩ := hcharts B hB hInd'
    have hG : k ∈ Good := by
      change ∃ T : Set (Fin m), _
      exact ⟨activeSet g (P y), ha, hk.symm ▸ hBA, hk.symm ▸ hSpan, p, hzero, hstrict⟩
    exact ⟨⟨k, hG⟩, hky⟩
  let r (j : Good) (y : E) := F (q j.1 y) + y - q j.1 y
  have hrBase (j : Good) : r j z = N z := by
    change F (q j.1 z) + z - q j.1 z = N z
    rw [(hq j.1).2.1]
    rfl
  have hrSmooth (j : Good) : ContDiffAt ℝ 1 (r j) z := by
    have hb : q j.1 z = x := (hq j.1).2.1.trans hp
    have hFF : ContDiffAt ℝ 1 F (q j.1 z) := hb.symm ▸ hF
    exact ((hFF.comp z (hq j.1).1).add contDiffAt_id).sub (hq j.1).1
  obtain ⟨σ, hσ, hsign⟩ :=
    exists_uniform_criticalBasis_sign_of_injective d hF hgc hg hcv hx hM hCRC hi
  obtain ⟨τ, hτ, hτσ⟩ : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ (τ : ℝ) = σ := by
    rcases hσ with rfl | rfl
    · exact ⟨1, Or.inl rfl, by norm_num⟩
    · exact ⟨-1, Or.inr rfl, by norm_num⟩
  have hrSign (j : Good) : 0 < (τ : ℝ) * (fderiv ℝ (r j) z).toLinearMap.det := by
    rw [hτσ]
    let B := j.1.1
    have hl' := hl j.1
    change (B : Set (Fin m)) ⊆ activeSet g (P z) ∧
      (∀ i, 0 ≤ l j.1 i) ∧ supportedGradientMap g B (P z) (l j.1) = z - P z at hl'
    rw [hp, show z - x = -F x by dsimp [z]; abel] at hl'
    have hind : LinearIndependent ℝ (fun i : B => gradient (g i) x) := by
      have h := j.1.2.1
      change LinearIndependent ℝ (fun i : B => gradient (g i) (P z)) at h
      rwa [hp] at h
    obtain ⟨hB, hlpos, he⟩ := hl'
    let G := projectionNewtonMetric g B x (l j.1)
    let T := (supportedGradientMap g B x).toLinearMap
    let R := schurProjectionOperator G
      ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt hcv B x hg (l j.1) hlpos⟩
      T ((supportedGradientMap_injective_iff g B x).mpr hind)
    have hRq : HasFDerivAt (q j.1) R z := by
      let R' := schurProjectionOperator (projectionNewtonMetric g B (P z) (l j.1))
        ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt hcv B (P z)
          hg' (l j.1) (hl j.1).2.1⟩ (supportedGradientMap g B (P z)).toLinearMap
        ((supportedGradientMap_injective_iff g B (P z)).mpr j.1.2.1)
      have hh : HasFDerivAt (q j.1) R' z := (hq j.1).2.2
      have hCongr {G₁ G₂ : E →ₗ[ℝ] E} (hG₁ : G₁.IsCoercive) (hG₂ : G₂.IsCoercive)
          {T₁ T₂ : EuclideanSpace ℝ B →ₗ[ℝ] E}
          (hT₁ : Function.Injective T₁) (hT₂ : Function.Injective T₂)
          (hG₀ : G₁ = G₂) (hT₀ : T₁ = T₂) :
          schurProjectionOperator G₁ hG₁ T₁ hT₁ = schurProjectionOperator G₂ hG₂ T₂ hT₂ := by
        subst G₂
        subst T₂
        rfl
      have hEq : R' = R := hCongr _ _ _ _ (by rw [hp]) (by rw [hp])
      exact hEq ▸ hh
    have hFF : HasFDerivAt F A (q j.1 z) :=
      ((hq j.1).2.1.trans hp).symm ▸ (hF.differentiableAt one_ne_zero).hasFDerivAt
    have hChart : HasFDerivAt (r j) (A.comp R + ContinuousLinearMap.id ℝ E - R) z :=
      (((hFF.comp z hRq).add (hasFDerivAt_id z)).sub hRq)
    rw [hChart.fderiv]
    have hEq : (A.comp R + ContinuousLinearMap.id ℝ E - R).toLinearMap =
        1 + (A.toLinearMap - 1) ∘ₗ R.toLinearMap := by
      apply LinearMap.ext
      intro v
      change A (R v) + v - R v = v + (A (R v) - R v)
      abel
    rw [hEq]
    apply det_sign_of_projection_normal_chart_of_block (hF.differentiableAt one_ne_zero)
      hg hcv hlpos hind hB he
    intro ell hell
    obtain ⟨U, hU, hBU, hspan, p, hzero, hstrict⟩ := j.2
    exact hsign ell hell.2.2.1 B (isCriticalConeGradientBasis_of_exact_active_direction
      (fun i => (hg i).differentiableAt (by decide)) hx hM hell hU hBU hspan hzero hstrict)
  have hnear : ∀ᶠ y in 𝓝 z, ∀ j : Good, ContDiffAt ℝ 1 (r j) y :=
    eventually_all.mpr fun j => (hrSmooth j).eventually (by decide)
  obtain ⟨δ, hδ, hNear⟩ := Metric.mem_nhds_iff.mp (hnear.and hselect)
  let e := Fintype.equivFin Good
  have hpc : IsPiecewiseC1WithOn N (fun j => r (e.symm j)) (Metric.ball z δ) := by
    refine ⟨⟨hNc.continuousOn, fun y hy => ?_⟩,
      fun j y hy => ((hNear hy).1 _).contDiffWithinAt⟩
    obtain ⟨j, hj⟩ := (hNear hy).2
    refine ⟨e j, ?_⟩
    change N y = r (e.symm (e j)) y
    rw [e.symm_apply_apply]
    exact congrArg (fun p => F p + y - p) hj
  obtain ⟨_, _, hbij, _, _, _⟩ :=
    theorem_5_3_24_critical_models_of_mfcq_crcq d hF hgc hg hcv hx hM hCRC
  have hBall : z ∈ Metric.ball z δ := Metric.mem_ball_self hδ
  have hL := Chapter04.theorem_4_6_5_local_inverse_of_coherent_charts d hpc
    Metric.isOpen_ball hBall (fun j => hrBase (e.symm j)) hτ (fun j => hrSign (e.symm j))
    (hbij.mp hi)
  exact hab.mpr (hbc.mpr ((isLocallyLipschitzHomeomorphAtOn_iff isOpen_univ (mem_univ z)).mpr
    ((isLocallyLipschitzHomeomorphAtOn_iff Metric.isOpen_ball hBall).mp hL)))

end FacchineiPang.Chapter05
