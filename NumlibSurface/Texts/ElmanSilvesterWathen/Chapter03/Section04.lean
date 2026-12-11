/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section03
import Numlib.LinearAlgebra.Matrix.Assembly
import Numlib.Geometry.Euclidean.Triangulation
import Numlib.Approximation.Quadrature.Triangle
import Numlib.Analysis.HarmonicPolynomial
import Numlib.Analysis.Sobolev.Inequality.DenyLions
import Numlib.Galerkin.Basic

/-!
# Elman, Silvester and Wathen, Section 3.4: Theory of errors

The component blocks in (3.41)–(3.42) and the pressure Gram matrix in (3.155) are assembled from the
integrals on each cell. Pressure shapes are in $L^2$ and may be discontinuous across interfaces.
Polynomial representatives give exact local quadrature rules through an affine change of variables.

The mixed form in (3.106) is a continuous bilinear map. Discrete velocity coercivity and pressure
inf–sup give B-stability, finite-dimensional solvability and the best-approximation bound (3.105),
with conforming tests and a lift carrying the essential trace. The estimate uses the full velocity
Sobolev norm and the pressure norm on the chosen pressure space. This section follows
the mixed error analysis in [elman2014finite].

## Not formalized

* **Lemma 3.7 and Equations (3.119)–(3.129), general fitted macroelements.** Extending the
  rectangular local tests to general fitted bilinear meshes requires uniform pressure tests and
  conservative transfers between patches.
* **Remark 3.10, the step singularity.** The claimed rate needs a corner expansion for the
  prescribed Stokes solution and a nonzero leading singular coefficient.
* **Lemma 3.15, general mixed outlets.** The corresponding full-pressure estimate requires a uniform
  discrete flux lifting on the natural boundary.
* **Theorem 3.18, Equation (3.147) with general natural traction.** Midpoint testing can miss
  an odd affine traction component, so the estimate requires an oscillation term or a
  restriction on the traction.
* **Remark 3.20, an equilibrated upper bound.** A guaranteed bound needs compatible stresses and
  traction equilibrations on the mesh.
-/

namespace ElmanSilvesterWathen.Chapter03

open Function Matrix MeasureTheory TopologicalSpace
open scoped InnerProductSpace

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
variable {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E I J : Type*}

/-- Open cells of a finite element mesh. Interfaces can be omitted since the cells cover
the domain up to a Lebesgue null set. -/
structure StokesElementPartition (Ω : Opens (EuclideanSpace ℝ (Fin n))) (E : Type*) where
  cell : E → Opens V
  cell_le : ∀ e, cell e ≤ Ω
  cover : (⋃ e, (cell e : Set V)) =ᵐ[volume] (Ω : Set V)
  disjoint : Pairwise (AEDisjoint volume on fun e => (cell e : Set V))

namespace StokesElementPartition

/-- A triangulation supplies the open cells, covering the domain up to their interfaces. -/
def ofTriangulation {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (T : Triangulation Ω) :
    StokesElementPartition Ω T.elems where
  cell := T.Kopens
  cell_le := T.K_subset
  cover := T.ae_eq_iUnion_K
  disjoint := fun _ _ h => (T.pairwise_disjoint_K h).aedisjoint

local notation "μΩ" => volume.restrict (Ω : Set V)
local notation "H" => SobolevEuclidean n 1 2 Ω
local notation "D" => fun (u : H) (a : Fin n) =>
  SobolevMultiIndex.weakDeriv u (MultiIndexLE.single a)

/-- The integral of a product of two $L^2$ functions is the sum of the cell integrals. -/
theorem integral_mul_eq_sum [Fintype E] (M : StokesElementPartition Ω E)
    (p q : StokesPressure Ω) :
    (∫ x in (Ω : Set V), p x * q x) =
      ∑ e, ∫ x in (M.cell e : Set V), p x * q x := by
  have hg : Integrable (fun x => p x * q x) μΩ := by
    simpa [RCLike.inner_apply] using L2.integrable_inner (𝕜 := ℝ) q p
  have hμ := (Measure.restrict_congr_set M.cover).symm.trans
    (Measure.restrict_iUnion_ae M.disjoint fun e =>
      (M.cell e).isOpen.measurableSet.nullMeasurableSet)
  rw [Measure.sum_fintype] at hμ
  refine (congrArg (fun μ => ∫ x, p x * q x ∂μ) hμ).trans ?_
  exact integral_finsetSum_measure fun e _ =>
    hg.mono_measure (Measure.restrict_mono (M.cell_le e) le_rfl)

/-- A smooth representative on one cell computes the global weak derivative there. -/
theorem weakDeriv_eq_fderiv (M : StokesElementPartition Ω E) (e : E) (u : H)
    {g : V → ℝ} (hg : ContDiffOn ℝ 1 g (M.cell e))
    (hu : SobolevMultiIndex.fn u =ᵐ[volume.restrict (M.cell e : Set V)] g) (a : Fin n) :
    (D u a : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)]
      fun x => fderiv ℝ g x (EuclideanSpace.single a 1) := by
  exact (SobolevMultiIndex.weakDeriv_restrictL (M.cell_le e) u (MultiIndexLE.single a)).symm.trans
    (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn (M.cell e) hg
      ((SobolevMultiIndex.fn_restrictL (M.cell_le e) u).trans hu) a)

/-- If a conforming Sobolev shape vanishes on a cell, its weak partial derivatives vanish
there as well. -/
theorem weakDeriv_eq_zero (M : StokesElementPartition Ω E) (e : E) (u : H)
    (hu : SobolevMultiIndex.fn u =ᵐ[volume.restrict (M.cell e : Set V)] 0) (a : Fin n) :
    (D u a : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] 0 := by
  change (D u a : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] (fun _ => 0)
  simpa using M.weakDeriv_eq_fderiv e u contDiffOn_const hu a

end StokesElementPartition

local notation "H" => SobolevEuclidean n 1 2 Ω
local notation "D" => fun (u : H) (a : Fin n) =>
  SobolevMultiIndex.weakDeriv u (MultiIndexLE.single a)

/-- **Equation (3.155)** of [elman2014finite]. The pressure mass matrix of the indexed pressure
shapes is their $L^2$ Gram matrix. -/
noncomputable def stokesPressureMass (ψ : I → StokesPressure Ω) : Matrix I I ℝ :=
  Matrix.of fun i j => ⟪ψ i, ψ j⟫_ℝ

/-- The global pressure mass entries are volume product integrals. -/
theorem stokesPressureMass_apply (ψ : I → StokesPressure Ω) (i j : I) :
    stokesPressureMass ψ i j = ∫ x in (Ω : Set V), ψ i x * ψ j x := by
  simp [stokesPressureMass, L2.inner_def, RCLike.inner_apply, mul_comm]

/-- **Equations (3.41)–(3.42)** of [elman2014finite]. The divergence block for velocity
component $a$, with pressure rows and scalar velocity columns. -/
noncomputable def stokesComponentDivergence (a : Fin n) (ψ : I → StokesPressure Ω)
    (φ : J → H) : Matrix I J ℝ :=
  Matrix.of fun i j => -stokesPressureForm Ω (ψ i) (PiLp.single 2 a (φ j))

/-- The component divergence entries are the negative pressure–partial derivative integrals. -/
theorem stokesComponentDivergence_apply (a : Fin n) (ψ : I → StokesPressure Ω)
    (φ : J → H) (i : I) (j : J) :
    stokesComponentDivergence a ψ φ i j = -(∫ x in (Ω : Set V), ψ i x * D (φ j) a x) := by
  change -⟪ψ i, stokesDivergence Ω (PiLp.single 2 a (φ j))⟫_ℝ = _
  rw [stokesDivergence_single]
  simp [L2.inner_def, RCLike.inner_apply, mul_comm]

/-- The component blocks give the actual Galerkin divergence when the velocity basis consists
of copies of a scalar family in each coordinate direction. -/
theorem mixedStokesDivergence_apply_of_component {ι κ : Type*}
    {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
    (φV : Module.Basis (Fin n × ι) ℝ X) (ψ : Module.Basis κ ℝ Q) (φ : ι → H)
    (hφ : ∀ a j, (φV (a, j) : StokesVelocity Ω) = PiLp.single 2 a (φ j))
    (a : Fin n) (i : κ) (j : ι) :
    mixedStokesDivergence Ω φV ψ i (a, j) =
      stokesComponentDivergence a (fun k => (ψ k : StokesPressure Ω)) φ i j := by
  change -stokesPressureForm Ω (ψ i) (φV (a, j)) = _
  rw [hφ]
  rfl

section MixedForms

variable (Ω)
local notation "W" => StokesVelocity Ω × StokesPressure Ω

/-- **Equations (3.101) and (3.106)** of [elman2014finite]. The mixed form is the
viscous pairing and the two negative velocity–pressure divergence pairings. -/
noncomputable def stokesMixedForms : W →L[ℝ] W →L[ℝ] ℝ :=
  let v := ContinuousLinearMap.fst ℝ (StokesVelocity Ω) (StokesPressure Ω)
  let p := ContinuousLinearMap.snd ℝ (StokesVelocity Ω) (StokesPressure Ω)
  (stokesVelocityForm Ω).bilinearComp v v - (stokesPressureForm Ω).flip.bilinearComp v p -
    (stokesPressureForm Ω).bilinearComp p v

/-- Evaluating the mixed form gives the three signed terms in (3.106). -/
theorem stokesMixedForms_apply (w z : W) :
    stokesMixedForms Ω w z =
      stokesVelocityForm Ω w.1 z.1 - stokesPressureForm Ω z.2 w.1 -
        stokesPressureForm Ω w.2 z.1 := by
  simp [stokesMixedForms]

/-- **Equation (3.102)** of [elman2014finite], extended to mixed test pairs by
applying the velocity load to the first component. -/
noncomputable def stokesMixedLoad (ℓ : StokesVelocity Ω →L[ℝ] ℝ) : W →L[ℝ] ℝ :=
  ℓ.comp (ContinuousLinearMap.fst ℝ _ _)

/-- The mixed Stokes load applied to a pair is the velocity load applied to its velocity component.
-/
@[simp]
theorem stokesMixedLoad_apply (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (z : W) :
    stokesMixedLoad Ω ℓ z = ℓ z.1 := rfl

private theorem stokesMixedEquations_iff
    (X : Submodule ℝ (StokesVelocity Ω)) (Q : Submodule ℝ (StokesPressure Ω))
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (u : StokesVelocity Ω) (p : Q) :
    (∀ (v : X) (q : Q), stokesMixedForms Ω (u, p) (v, q) = stokesMixedLoad Ω ℓ (v, q)) ↔
      (∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v) ∧
      ∀ q : Q, stokesPressureForm Ω q u = 0 := by
  simp only [stokesMixedForms_apply, stokesMixedLoad_apply]
  constructor
  · intro h
    refine ⟨fun v => ?_, fun q => ?_⟩
    · simpa using h v 0
    · simpa using h 0 q
  · rintro ⟨hu, hp⟩ v q
    rw [hp, sub_zero, hu]

/-- **Equation (3.107)** of [elman2014finite]. On the essential trace class, the mixed
equation is equivalent to the weak Stokes equations with the chosen pressure space. -/
theorem isWeakStokesSolution_iff_mixed {σD σN : Measure V}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    (traceN : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σN)
    (w : StokesBoundaryValues σD) (s : StokesBoundaryValues σN)
    (Q : Submodule ℝ (StokesPressure Ω)) (u : StokesVelocity Ω) (p : Q) :
    isWeakStokesSolution Ω traceD traceN w s Q u p ↔
      u ∈ (stokesWeakSpaces Ω traceD w).1 ∧
      ∀ (v : traceD.ker) (q : Q),
        stokesMixedForms Ω (u, p) (v, q) =
          stokesMixedLoad Ω (stokesWeakLoad Ω traceN s) (v, q) :=
  and_congr_right fun _ =>
    (stokesMixedEquations_iff Ω traceD.ker Q (stokesWeakLoad Ω traceN s) u p).symm

/-- **Equation (3.108)** of [elman2014finite]. With an essential lift included in the
physical velocity, the discrete mixed equation is equivalent to the Galerkin equations. -/
theorem mixedStokesGalerkin_iff_mixed
    {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω) (u : X) (p : Q) :
    mixedStokesGalerkin Ω ℓ lift u p ↔
      ∀ (v : X) (q : Q),
        stokesMixedForms Ω (lift + u, p) (v, q) = stokesMixedLoad Ω ℓ (v, q) :=
  (stokesMixedEquations_iff Ω X Q ℓ (lift + u) p).symm

end MixedForms

section MixedStability

-- The Sobolev subtype and sum norm make the mixed pair coercions expensive to elaborate.
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable (Ω)
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "W" => U × P

/-- The homogeneous discrete velocity–pressure space, with the sum norm of (3.109). -/
abbrev StokesDiscretePair (X : Submodule ℝ U) (Q : Submodule ℝ P) := WithLp 1 (X × Q)

private noncomputable def stokesPairInclusion (X : Submodule ℝ U) (Q : Submodule ℝ P) :
    StokesDiscretePair Ω X Q →L[ℝ] W :=
  (X.subtypeL.prodMap Q.subtypeL).comp
    (WithLp.prodContinuousLinearEquiv 1 ℝ X Q).toContinuousLinearMap

/-- The mixed form on homogeneous discrete pairs with the sum norm. -/
noncomputable def stokesDiscreteMixedForm (X : Submodule ℝ U) (Q : Submodule ℝ P) :
    StokesDiscretePair Ω X Q →L[ℝ] StokesDiscretePair Ω X Q →L[ℝ] ℝ :=
  (stokesMixedForms Ω).bilinearComp (stokesPairInclusion Ω X Q) (stokesPairInclusion Ω X Q)

/-- Restricting the mixed form leaves its values on discrete pairs unchanged. -/
@[simp] theorem stokesDiscreteMixedForm_apply (X : Submodule ℝ U) (Q : Submodule ℝ P)
    (w z : StokesDiscretePair Ω X Q) :
    stokesDiscreteMixedForm Ω X Q w z =
      stokesMixedForms Ω (w.fst, w.snd) (z.fst, z.snd) := rfl

/-- B-stability in (3.109), expressed using the dual norm on test functionals.
For a real linear functional the absolute and signed suprema agree by testing
both signs of each vector. -/
def stokesBStability (X : Submodule ℝ U) (Q : Submodule ℝ P) (γ : ℝ) : Prop :=
  ∀ w : StokesDiscretePair Ω X Q, γ * ‖w‖ ≤ ‖stokesDiscreteMixedForm Ω X Q w‖

set_option maxHeartbeats 400000 in
-- The dual norm of the mixed form needs the normed structure of the discrete pair space.
/-- The dual-norm formulation of B-stability gives the normalized test supremum. -/
theorem stokesBStability_iff_iSup (X : Submodule ℝ U) (Q : Submodule ℝ P) (γ : ℝ) :
    stokesBStability Ω X Q γ ↔ ∀ w : StokesDiscretePair Ω X Q,
      γ * ‖w‖ ≤ ⨆ z : {z : StokesDiscretePair Ω X Q // z ≠ 0},
        stokesDiscreteMixedForm Ω X Q w z / ‖(z : StokesDiscretePair Ω X Q)‖ := by
  unfold stokesBStability
  apply forall_congr'
  intro w
  have hh := ContinuousLinearMap.iSup_apply_div_eq_opNorm (stokesDiscreteMixedForm Ω X Q w)
  rw [hh]

/-- A B-stability constant in terms of the velocity coercivity and continuity
constants and the discrete pressure inf–sup constant. -/
noncomputable def stokesBStabilityConstant (α β M : ℝ) : ℝ :=
  min (β / 2) (α / (4 * (1 + M / β) ^ 2))

/-- The displayed B-stability constant is positive. -/
theorem stokesBStabilityConstant_pos {α β M : ℝ} (hα : 0 < α) (hβ : 0 < β) (hM : 0 ≤ M) :
    0 < stokesBStabilityConstant α β M := by
  unfold stokesBStabilityConstant
  positivity

set_option maxHeartbeats 500000 in
-- The two rows are tested by embedding each Sobolev subspace into the discrete pair space.
/-- **Lemma 3.2** of [elman2014finite]. Velocity coercivity and discrete pressure
inf–sup imply B-stability. The bound depends only on these constants and the
velocity-form continuity constant. -/
theorem lemma_3_2 (X : Submodule ℝ U) (Q : Submodule ℝ P) {α β M : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hM₀ : 0 ≤ M)
    (hM : ∀ u v : U, ‖stokesVelocityForm Ω u v‖ ≤ M * ‖u‖ * ‖v‖)
    (ha : ∀ v : X, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hb : ∀ p : Q, β * ‖p‖ ≤ ‖(stokesPressureForm Ω p).comp X.subtypeL‖) :
    stokesBStability Ω X Q (stokesBStabilityConstant α β M) := by
  intro y
  let u := y.fst
  let p := y.snd
  let R := ‖stokesDiscreteMixedForm Ω X Q y‖
  have hR : 0 ≤ R := norm_nonneg (stokesDiscreteMixedForm Ω X Q y)
  have hy : ‖y‖ = ‖u‖ + ‖p‖ := WithLp.prod_norm_eq_of_L1 y
  have hvel (v : X) :
      ‖stokesVelocityForm Ω u v - stokesPressureForm Ω p v‖ ≤ R * ‖v‖ := by
    have h := (stokesDiscreteMixedForm Ω X Q y).le_opNorm (WithLp.toLp 1 (v, (0 : Q)))
    simpa [stokesMixedForms_apply, WithLp.prod_norm_eq_of_L1, R, u, p] using h
  have hpres :
      ‖stokesPressureForm Ω p u‖ ≤ R * ‖p‖ := by
    have h := (stokesDiscreteMixedForm Ω X Q y).le_opNorm (WithLp.toLp 1 ((0 : X), p))
    simpa [stokesMixedForms_apply, WithLp.prod_norm_eq_of_L1, R, u, p] using h
  have henergy : α * ‖u‖ ^ 2 ≤ R * ‖y‖ := by
    have h₁ := (le_abs_self _).trans (hvel u)
    have h₂ := (le_abs_self _).trans hpres
    rw [hy]
    nlinarith only [ha u, h₁, h₂]
  have hp : β * ‖p‖ ≤ R + M * ‖u‖ := by
    refine (hb p).trans (ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg hR (mul_nonneg hM₀ (norm_nonneg _))) fun v => ?_)
    change ‖stokesPressureForm Ω p v‖ ≤ (R + M * ‖u‖) * ‖v‖
    calc
      _ = ‖stokesVelocityForm Ω u v -
          (stokesVelocityForm Ω u v - stokesPressureForm Ω p v)‖ := by
        rw [sub_sub_cancel]
      _ ≤ ‖stokesVelocityForm Ω u v‖ +
          ‖stokesVelocityForm Ω u v - stokesPressureForm Ω p v‖ := norm_sub_le _ _
      _ ≤ (R + M * ‖u‖) * ‖v‖ := by
        rw [add_comm R, add_mul]
        exact add_le_add (hM u v) (hvel v)
  let factor := 1 + M / β
  have hD : 0 < factor := by dsimp [factor]; positivity
  have hsum : ‖y‖ ≤ factor * ‖u‖ + R / β := by
    have hp' : ‖p‖ ≤ (R + M * ‖u‖) / β := (le_div_iff₀' hβ).2 hp
    rw [hy]
    calc ‖u‖ + ‖p‖ ≤ ‖u‖ + (R + M * ‖u‖) / β := add_le_add_right hp' _
      _ = _ := by dsimp [factor]; ring
  change min (β / 2) (α / (4 * factor ^ 2)) * ‖y‖ ≤ R
  by_cases hsmall : ‖y‖ ≤ 2 * (R / β)
  · calc
      _ ≤ (β / 2) * ‖y‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      _ ≤ (β / 2) * (2 * (R / β)) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = R := by field_simp
  · have hy₀ : 0 < ‖y‖ := (by positivity : 0 ≤ 2 * (R / β)).trans_lt (lt_of_not_ge hsmall)
    have hlarge : ‖y‖ ≤ (2 * factor) * ‖u‖ := by nlinarith only [hsum, lt_of_not_ge hsmall]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlarge 2
    have hc : α / (4 * factor ^ 2) * ‖y‖ ^ 2 ≤ R * ‖y‖ := by
      calc
        _ ≤ α / (4 * factor ^ 2) * ((2 * factor) * ‖u‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = α * ‖u‖ ^ 2 := by field_simp; ring
        _ ≤ _ := henergy
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans ?_
    apply le_of_mul_le_mul_right _ hy₀
    simpa only [pow_two, ← mul_assoc] using hc

private theorem stokesPairInclusion_norm_le (X : Submodule ℝ U) (Q : Submodule ℝ P)
    (z : StokesDiscretePair Ω X Q) : ‖stokesPairInclusion Ω X Q z‖ ≤ ‖z‖ := by
  rw [WithLp.prod_norm_eq_of_L1 (x := z)]
  change max ‖z.fst‖ ‖z.snd‖ ≤ ‖z.fst‖ + ‖z.snd‖
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

set_option maxHeartbeats 1500000 in
-- Galerkin orthogonality identifies discrete pairs with elements of the ambient product space.
/-- The pointwise quasi-optimal error bound in the proof of Lemma 3.3. Both trial
velocities use the same discrete lift when comparing the Galerkin solution to an
arbitrary discrete approximant. Conforming tests give mixed Galerkin orthogonality. -/
theorem lemma_3_3_le_approximation {σD σN : Measure V}
    {traceD : U →L[ℝ] StokesBoundaryValues σD} {traceN : U →L[ℝ] StokesBoundaryValues σN}
    {w : StokesBoundaryValues σD} {s : StokesBoundaryValues σN}
    {X : Submodule ℝ U} {Q Q₀ : Submodule ℝ P}
    (hX : X ≤ traceD.ker) (hQ : Q ≤ Q₀)
    {u lift : U} {p : Q₀} {uh : X} {ph : Q}
    (hExact : isWeakStokesSolution Ω traceD traceN w s Q₀ u p)
    (hDiscrete : mixedStokesGalerkin Ω (stokesWeakLoad Ω traceN s) lift uh ph)
    {γ M : ℝ} (hγ : 0 < γ) (hB : stokesBStability Ω X Q γ) (hM₀ : 0 ≤ M)
    (hM : ∀ e z : W, ‖stokesMixedForms Ω e z‖ ≤ M * ‖e‖ * ‖z‖)
    (v : X) (q : Q) :
    ‖u - (lift + (uh : U))‖ + ‖(p : P) - (ph : P)‖ ≤
      (1 + M / γ) * (‖u - (lift + (v : U))‖ + ‖(p : P) - (q : P)‖) := by
  let B := stokesMixedForms Ω
  let A := stokesDiscreteMixedForm Ω X Q
  let ι := stokesPairInclusion Ω X Q
  let e : W := (u - (lift + (v : U)), (p : P) - (q : P))
  let d : StokesDiscretePair Ω X Q := WithLp.toLp 1 (uh - v, ph - q)
  let F := stokesMixedLoad Ω (stokesWeakLoad Ω traceN s)
  have hExact' (z : StokesDiscretePair Ω X Q) : B (u, (p : P)) (ι z) = F (ι z) :=
    ((isWeakStokesSolution_iff_mixed Ω traceD traceN w s Q₀ u p).mp hExact).2
      ⟨z.fst, hX z.fst.property⟩ ⟨z.snd, hQ z.snd.property⟩
  have hDiscrete' (z : StokesDiscretePair Ω X Q) :
      B (lift + (uh : U), (ph : P)) (ι z) = F (ι z) :=
    (mixedStokesGalerkin_iff_mixed Ω _ lift uh ph).mp hDiscrete z.fst z.snd
  have he (z : StokesDiscretePair Ω X Q) : A d z = B e (ι z) := by
    have hd' : ι d = (lift + (uh : U), (ph : P)) - (lift + (v : U), (q : P)) := by
      apply Prod.ext
      · change (uh : U) - (v : U) = (lift + (uh : U)) - (lift + (v : U))
        abel
      · rfl
    change B (ι d) (ι z) = B ((u, (p : P)) - (lift + (v : U), (q : P))) (ι z)
    rw [hd', map_sub, map_sub, sub_apply, sub_apply, hExact' z, hDiscrete' z]
  have heNorm : ‖e‖ ≤ ‖e.1‖ + ‖e.2‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hR : ‖A d‖ ≤ M * (‖e.1‖ + ‖e.2‖) :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => calc
      ‖A d z‖ = ‖B e (ι z)‖ := by rw [he z]
      _ ≤ M * ‖e‖ * ‖ι z‖ := hM e (ι z)
      _ ≤ M * (‖e.1‖ + ‖e.2‖) * ‖z‖ := by
        gcongr
        exact stokesPairInclusion_norm_le Ω X Q z
  have hd : ‖d‖ ≤ (M / γ) * (‖e.1‖ + ‖e.2‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hγ]
    exact (hB d).trans hR
  have hu : ‖u - (lift + (uh : U))‖ ≤ ‖e.1‖ + ‖d.fst‖ := by
    change ‖u - (lift + (uh : U))‖ ≤ ‖u - (lift + (v : U))‖ + ‖(uh : U) - (v : U)‖
    rw [show u - (lift + (uh : U)) = u - (lift + (v : U)) - ((uh : U) - (v : U)) by abel]
    exact norm_sub_le _ _
  have hp : ‖(p : P) - (ph : P)‖ ≤ ‖e.2‖ + ‖d.snd‖ := by
    change ‖(p : P) - (ph : P)‖ ≤ ‖(p : P) - (q : P)‖ + ‖(ph : P) - (q : P)‖
    rw [show (p : P) - (ph : P) = (p : P) - (q : P) - ((ph : P) - (q : P)) by abel]
    exact norm_sub_le _ _
  rw [WithLp.prod_norm_eq_of_L1] at hd
  change _ ≤ (1 + M / γ) * (‖e.1‖ + ‖e.2‖)
  linarith only [hu, hp, hd]

/-- **Lemma 3.3**, estimate (3.105), of [elman2014finite]. The best approximation
distances use the affine discrete velocity trial space and the chosen discrete
pressure subspace. The velocity is measured in the full Sobolev norm and the
pressure in the $L^2$ norm of its chosen representative. -/
theorem lemma_3_3 {σD σN : Measure V}
    {traceD : U →L[ℝ] StokesBoundaryValues σD} {traceN : U →L[ℝ] StokesBoundaryValues σN}
    {w : StokesBoundaryValues σD} {s : StokesBoundaryValues σN}
    {X : Submodule ℝ U} {Q Q₀ : Submodule ℝ P}
    (hX : X ≤ traceD.ker) (hQ : Q ≤ Q₀)
    {u lift : U} {p : Q₀} {uh : X} {ph : Q}
    (hExact : isWeakStokesSolution Ω traceD traceN w s Q₀ u p)
    (hDiscrete : mixedStokesGalerkin Ω (stokesWeakLoad Ω traceN s) lift uh ph)
    {γ M : ℝ} (hγ : 0 < γ) (hB : stokesBStability Ω X Q γ) (hM₀ : 0 ≤ M)
    (hM : ∀ e z : W, ‖stokesMixedForms Ω e z‖ ≤ M * ‖e‖ * ‖z‖) :
    ‖u - (lift + (uh : U))‖ + ‖(p : P) - (ph : P)‖ ≤
      (1 + M / γ) *
        (Metric.infDist u (Set.range fun v : X => lift + (v : U)) +
          Metric.infDist (p : P) (Q : Set P)) := by
  let C := 1 + M / γ
  let err := ‖u - (lift + (uh : U))‖ + ‖(p : P) - (ph : P)‖
  have hC : 0 < C := by dsimp [C]; positivity
  have h (v : X) (q : Q) :
      err / C ≤ dist u (lift + (v : U)) + dist (p : P) (q : P) := by
    apply (div_le_iff₀ hC).2
    rw [mul_comm, dist_eq_norm, dist_eq_norm]
    exact lemma_3_3_le_approximation Ω hX hQ hExact hDiscrete hγ hB hM₀ hM v q
  have hp' (v : X) : err / C - dist u (lift + (v : U)) ≤ Metric.infDist (p : P) (Q : Set P) :=
    (Metric.le_infDist ⟨0, Q.zero_mem⟩).2 (fun q hq => by linarith only [h v ⟨q, hq⟩])
  have hv' : err / C - Metric.infDist (p : P) (Q : Set P) ≤
      Metric.infDist u (Set.range fun v : X => lift + (v : U)) :=
    (Metric.le_infDist (Set.range_nonempty _)).2 (by rintro _ ⟨v, rfl⟩; linarith only [hp' v])
  change err ≤ C * _
  rw [mul_comm, ← div_le_iff₀ hC]
  linarith only [hv']

private theorem bijective_of_dual_lower_bound {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : Y →L[ℝ] Y →L[ℝ] ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hA : ∀ y, γ * ‖y‖ ≤ ‖A y‖) : Function.Bijective A := by
  have hinj : Function.Injective A := by
    intro x y hxy
    have h := hA (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hγ))
  let e : Module.Dual ℝ Y ≃ₗ[ℝ] (Y →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let L : Y →ₗ[ℝ] Module.Dual ℝ Y := e.symm.toLinearMap.comp A.toLinearMap
  have hdim : Module.finrank ℝ Y = Module.finrank ℝ (Module.Dual ℝ Y) :=
    Subspace.dual_finrank_eq.symm
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      (e.symm.injective.comp hinj)
  exact ⟨hinj, fun f => by
    obtain ⟨y, hy⟩ := hsurj (e.symm f)
    exact ⟨y, e.symm.injective hy⟩⟩

set_option maxHeartbeats 1500000 in
-- The residual identity unfolds the restriction of the mixed form to the discrete pair space.
/-- B-stability gives unique discrete solvability for a finite-dimensional pair.
The discrete operator is injective into the dual by stability and surjective by
equality of dimensions. The load is shifted by the full mixed form of the lift,
including its divergence contribution. -/
theorem mixedStokes_existsUnique_of_BStability
    (X : Submodule ℝ U) (Q : Submodule ℝ P) [FiniteDimensional ℝ X] [FiniteDimensional ℝ Q]
    (ℓ : U →L[ℝ] ℝ) (lift : U) {γ : ℝ} (hγ : 0 < γ) (hB : stokesBStability Ω X Q γ) :
    ∃! z : StokesDiscretePair Ω X Q, mixedStokesGalerkin Ω ℓ lift z.fst z.snd := by
  let Disc := StokesDiscretePair Ω X Q
  let A := stokesDiscreteMixedForm Ω X Q
  let ι := stokesPairInclusion Ω X Q
  let B := stokesMixedForms Ω
  let F₀ := stokesMixedLoad Ω ℓ
  let F : Disc →L[ℝ] ℝ := (F₀ - B (lift, 0)).comp ι
  let _ : FiniteDimensional ℝ Disc := (WithLp.linearEquiv 1 ℝ (X × Q)).symm.finiteDimensional
  have hA : Function.Bijective A :=
    bijective_of_dual_lower_bound (Y := Disc) A hγ hB
  have hres (z v : Disc) : A z v - F v =
      B (lift + (z.fst : U), (z.snd : P)) (ι v) - F₀ (ι v) := by
    have hsum : (lift + (z.fst : U), (z.snd : P)) = (lift, (0 : P)) + ι z := by
      apply Prod.ext
      · rfl
      · change (z.snd : P) = 0 + (z.snd : P)
        simp
    rw [hsum, map_add, add_apply]
    change A z v - (F₀ (ι v) - B (lift, 0) (ι v)) = B (lift, 0) (ι v) + A z v - F₀ (ι v)
    ring
  have hiff (z : Disc) : mixedStokesGalerkin Ω ℓ lift z.fst z.snd ↔ A z = F := by
    rw [mixedStokesGalerkin_iff_mixed]
    constructor
    · intro h
      apply ContinuousLinearMap.ext
      intro v
      exact sub_eq_zero.mp ((hres z v).trans (sub_eq_zero.mpr (h v.fst v.snd)))
    · intro h v q
      let test : Disc := WithLp.toLp 1 (v, q)
      have htest : A z test = F test := DFunLike.congr_fun h test
      have h' := (hres z test).symm.trans (sub_eq_zero.mpr htest)
      exact sub_eq_zero.mp h'
  obtain ⟨z, hz⟩ := hA.surjective F
  exact ⟨z, (hiff z).mpr hz, fun x hx => hA.injective (((hiff x).mp hx).trans hz.symm)⟩

/-- **Theorem 3.1** of [elman2014finite]. Under velocity coercivity and the
discrete pressure inf–sup condition, the conforming discrete mixed problem has
a unique solution. Its physical velocity has the prescribed essential trace
when the discrete lift has that trace. For any exact weak solution in the
matching pressure space the sum-norm error satisfies (3.105). The constant
depends on the fixed forms and the two stability constants. -/
theorem theorem_3_1 {σD σN : Measure V}
    {traceD : U →L[ℝ] StokesBoundaryValues σD} {traceN : U →L[ℝ] StokesBoundaryValues σN}
    {w : StokesBoundaryValues σD} (s : StokesBoundaryValues σN)
    (X : Submodule ℝ U) (Q Q₀ : Submodule ℝ P) [FiniteDimensional ℝ X] [FiniteDimensional ℝ Q]
    (hX : X ≤ traceD.ker) (hQ : Q ≤ Q₀)
    (lift : U) (hLift : traceD lift = w)
    {α β Mₐ M : ℝ} (hα : 0 < α) (hβ : 0 < β) (hMₐ₀ : 0 ≤ Mₐ) (hM₀ : 0 ≤ M)
    (hMₐ : ∀ u v : U, ‖stokesVelocityForm Ω u v‖ ≤ Mₐ * ‖u‖ * ‖v‖)
    (hM : ∀ e z : W, ‖stokesMixedForms Ω e z‖ ≤ M * ‖e‖ * ‖z‖)
    (ha : ∀ v : X, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hb : ∀ p : Q, β * ‖p‖ ≤ ‖(stokesPressureForm Ω p).comp X.subtypeL‖) :
    let γ := stokesBStabilityConstant α β Mₐ
    ∃! z : StokesDiscretePair Ω X Q,
      mixedStokesGalerkin Ω (stokesWeakLoad Ω traceN s) lift z.fst z.snd ∧
      traceD (lift + (z.fst : U)) = w ∧
      ∀ (u : U) (p : Q₀), isWeakStokesSolution Ω traceD traceN w s Q₀ u p →
        ‖u - (lift + (z.fst : U))‖ + ‖(p : P) - (z.snd : P)‖ ≤
          (1 + M / γ) *
            (Metric.infDist u (Set.range fun v : X => lift + (v : U)) +
              Metric.infDist (p : P) (Q : Set P)) := by
  have hγ := stokesBStabilityConstant_pos hα hβ hMₐ₀
  have hB := lemma_3_2 Ω X Q hα hβ hMₐ₀ hMₐ ha hb
  obtain ⟨z, hz, hu⟩ := mixedStokes_existsUnique_of_BStability Ω X Q
    (stokesWeakLoad Ω traceN s) lift hγ hB
  refine ⟨z, ⟨hz, (mixedStokes_velocity_trace Ω traceD hX lift z.fst).trans hLift, ?_⟩, ?_⟩
  · exact fun _ _ h => lemma_3_3 Ω hX hQ h hz hγ hB hM₀ hM
  · exact fun y hy => hu y hy.1

end MixedStability

section Assembly

variable (M : StokesElementPartition Ω E)
variable {Kp Kv : E → Type*}

/-- Local pressure mass block, using the global pressure shapes restricted to this cell. -/
noncomputable def stokesElementPressureMass (ψ : I → StokesPressure Ω)
    (ip : ∀ e, Kp e → I) (e : E) : Matrix (Kp e) (Kp e) ℝ :=
  Matrix.of fun i j => ∫ x in (M.cell e : Set V), ψ (ip e i) x * ψ (ip e j) x

/-- Local negative divergence block for component $a$, with separate pressure and velocity
connectivity. -/
noncomputable def stokesElementComponentDivergence (a : Fin n) (ψ : I → StokesPressure Ω)
    (φ : J → H) (ip : ∀ e, Kp e → I) (iv : ∀ e, Kv e → J) (e : E) :
    Matrix (Kp e) (Kv e) ℝ :=
  Matrix.of fun i j => -(∫ x in (M.cell e : Set V), ψ (ip e i) x * D (φ (iv e j)) a x)

private theorem cellIntegral_mul_zero_of_ae_zero {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {p q : A → ℝ}
    (h : p =ᵐ[μ] 0 ∨ q =ᵐ[μ] 0) : (∫ x, p x * q x ∂μ) = 0 := by
  rw [← integral_zero (μ := μ) (G := ℝ)]
  rcases h with h | h
  · exact integral_congr_ae (h.mono fun x hx => by
      change p x = 0 at hx
      simp [hx])
  · exact integral_congr_ae (h.mono fun x hx => by
      change q x = 0 at hx
      simp [hx])

variable [Fintype E]

/-- The pressure mass is the sum of element masses scattered by the pressure connectivity.
A pressure shape outside the connectivity of a cell must vanish almost everywhere there. -/
theorem assembleStokesPressureMass [∀ e, Fintype (Kp e)] [DecidableEq I]
    (ψ : I → StokesPressure Ω) (ip : ∀ e, Kp e → I)
    (hip : ∀ e, Function.Injective (ip e))
    (hp : ∀ e i, i ∉ Set.range (ip e) →
      (ψ i : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] 0) :
    stokesPressureMass ψ = ∑ e, connectivity (ip e) * stokesElementPressureMass M ψ ip e *
      (connectivity (ip e))ᵀ := by
  let A (e : E) : Matrix I I ℝ :=
    Matrix.of fun i j => ∫ x in (M.cell e : Set V), ψ i x * ψ j x
  have hA : stokesPressureMass ψ = ∑ e, A e := by
    ext i j
    rw [stokesPressureMass_apply, Matrix.sum_apply]
    exact M.integral_mul_eq_sum (ψ i) (ψ j)
  rw [hA]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact (connectivity_mul_submatrix_mul_transpose (hip e) (M := A e) fun i j h =>
    cellIntegral_mul_zero_of_ae_zero (h.imp (hp e i) (hp e j))).symm

/-- Each component divergence block is the sum of its rectangular element blocks.
For a velocity shape outside the cell connectivity, vanishing of the shape itself suffices
by locality of the weak derivative. -/
theorem assembleStokesComponentDivergence [∀ e, Fintype (Kp e)] [∀ e, Fintype (Kv e)]
    [DecidableEq I] [DecidableEq J] (a : Fin n) (ψ : I → StokesPressure Ω) (φ : J → H)
    (ip : ∀ e, Kp e → I) (iv : ∀ e, Kv e → J)
    (hip : ∀ e, Function.Injective (ip e)) (hiv : ∀ e, Function.Injective (iv e))
    (hp : ∀ e i, i ∉ Set.range (ip e) →
      (ψ i : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] 0)
    (hv : ∀ e j, j ∉ Set.range (iv e) →
      SobolevMultiIndex.fn (φ j) =ᵐ[volume.restrict (M.cell e : Set V)] 0) :
    stokesComponentDivergence a ψ φ =
      ∑ e, connectivity (ip e) * stokesElementComponentDivergence M a ψ φ ip iv e *
        (connectivity (iv e))ᵀ := by
  let B (e : E) : Matrix I J ℝ :=
    Matrix.of fun i j => -(∫ x in (M.cell e : Set V), ψ i x * D (φ j) a x)
  have hB : stokesComponentDivergence a ψ φ = ∑ e, B e := by
    ext i j
    rw [stokesComponentDivergence_apply, Matrix.sum_apply, M.integral_mul_eq_sum,
      ← Finset.sum_neg_distrib]
    rfl
  rw [hB]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine (connectivity_mul_submatrix_mul_transpose_rect (hip e) (hiv e) (M := B e) ?_).symm
  intro i j h
  change -(∫ x in (M.cell e : Set V), ψ i x * D (φ j) a x) = 0
  rw [cellIntegral_mul_zero_of_ae_zero
    (h.imp (hp e i) (fun hj => M.weakDeriv_eq_zero e (φ j) (hv e j hj) a)), neg_zero]

end Assembly

section Quadrature

open MvPolynomial
local notation "P" => MvPolynomial (Fin n) ℝ
local notation "basis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin n) ℝ)

variable {K : Type*} [Fintype K] {w : K → ℝ} {x : K → Fin n → ℝ}

private theorem polynomialProduct_eq_quadrature (S : Set V) {m : ℕ}
    (hQ : Approximation.IsExactOn (volume.restrict (WithLp.ofLp '' S)) w x m)
    (p q : P) (hpq : (p * q).totalDegree ≤ m) :
    (∫ y in S, evalBasis basis p y * evalBasis basis q y) =
      ∑ k, w k * (eval (x k) p * eval (x k) q) := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hpre : (WithLp.ofLp : V → Fin n → ℝ) ⁻¹' (WithLp.ofLp '' S) = S :=
    Set.preimage_image_eq _ e.injective
  have h := (PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb e.measurableEmbedding
    (fun y => eval y (p * q)) (WithLp.ofLp '' S)
  rw [hpre] at h
  simpa only [evalBasis_basisFun, map_mul] using h.trans (hQ _ hpq).symm

/-- The element pressure mass entry of degree-$r$ and degree-$s$ polynomial
representatives is integrated exactly by a rule of total degree $r+s$. -/
theorem stokesElementPressureMass_quadrature {Kp : E → Type*}
    (M : StokesElementPartition Ω E) (ψ : I → StokesPressure Ω) (ip : ∀ e, Kp e → I)
    (e : E) (i j : Kp e) {p q : P} {r s : ℕ}
    (hp : p.totalDegree ≤ r) (hq : q.totalDegree ≤ s)
    (hi : (ψ (ip e i) : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] evalBasis basis p)
    (hj : (ψ (ip e j) : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] evalBasis basis q)
    (hQ : Approximation.IsExactOn (volume.restrict (WithLp.ofLp '' (M.cell e : Set V))) w x
      (r + s)) :
    stokesElementPressureMass M ψ ip e i j = ∑ k, w k * (eval (x k) p * eval (x k) q) := by
  change (∫ y in (M.cell e : Set V), ψ (ip e i) y * ψ (ip e j) y) = _
  exact (integral_congr_ae (hi.mul hj)).trans
    (polynomialProduct_eq_quadrature (M.cell e) hQ p q
      ((totalDegree_mul p q).trans (add_le_add hp hq)))

/-- The negative component divergence entry of degree-$r$ pressure and degree-$s$
velocity shapes is integrated exactly by a rule of total degree $r+(s-1)$.
Classical derivatives of the polynomial representatives compute the cellwise weak derivatives. -/
theorem stokesElementComponentDivergence_quadrature {Kp Kv : E → Type*}
    (M : StokesElementPartition Ω E) (a : Fin n) (ψ : I → StokesPressure Ω)
    (φ : J → H) (ip : ∀ e, Kp e → I) (iv : ∀ e, Kv e → J)
    (e : E) (i : Kp e) (j : Kv e) {p q : P} {r s : ℕ}
    (hp : p.totalDegree ≤ r) (hq : q.totalDegree ≤ s)
    (hi : (ψ (ip e i) : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] evalBasis basis p)
    (hj : SobolevMultiIndex.fn (φ (iv e j)) =ᵐ[volume.restrict (M.cell e : Set V)]
      evalBasis basis q)
    (hQ : Approximation.IsExactOn (volume.restrict (WithLp.ofLp '' (M.cell e : Set V))) w x
      (r + (s - 1))) :
    stokesElementComponentDivergence M a ψ φ ip iv e i j =
      -(∑ k, w k * (eval (x k) p * eval (x k) (pderiv a q))) := by
  have hderiv : (D (φ (iv e j)) a : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)]
      evalBasis basis (pderiv a q) := by
    have hc : ContDiffOn ℝ 1 (evalBasis basis q) (M.cell e) :=
      ((contDiff_evalBasis basis q).of_le (by simp)).contDiffOn
    refine (M.weakDeriv_eq_fderiv e (φ (iv e j)) hc hj a).trans
      (Filter.Eventually.of_forall fun y => ?_)
    simpa only [EuclideanSpace.basisFun_toBasis_apply] using
      fderiv_evalBasis_apply_basis basis q y a
  have hdegree : (p * pderiv a q).totalDegree ≤ r + (s - 1) :=
    (totalDegree_mul _ _).trans
      (add_le_add hp ((totalDegree_pderiv_le a q).trans (Nat.sub_le_sub_right hq 1)))
  change -(∫ y in (M.cell e : Set V), ψ (ip e i) y * D (φ (iv e j)) a y) = _
  congr 1
  exact (integral_congr_ae (hi.mul hderiv)).trans
    (polynomialProduct_eq_quadrature (M.cell e) hQ p (pderiv a q) hdegree)

/-- On an affine cell, a degree-exact reference rule supplies the physical rule for the
pressure mass and component divergence entries. The nodes are mapped forward and the
weights are multiplied by the absolute determinant. -/
theorem stokesElementQuadrature_affine {T : Set (Fin n → ℝ)} (hT : MeasurableSet T)
    (M : StokesElementPartition Ω E) (e : E)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hA : Function.Injective A) (c : Fin n → ℝ)
    (hcell : WithLp.ofLp '' (M.cell e : Set V) =ᵐ[volume] (fun y => A y + c) '' T)
    {m : ℕ} (hQ : Approximation.IsExactOn (volume.restrict T) w x m) :
    Approximation.IsExactOn (volume.restrict (WithLp.ofLp '' (M.cell e : Set V)))
      (fun k => |LinearMap.det A| * w k) (fun k => A (x k) + c) m := by
  rw [Measure.restrict_congr_set hcell]
  exact Quadrature.isExactOn_affineImage hT A hA c hQ

end Quadrature

section TriangleQuadrature

local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "C₂" => Fin 2 → ℝ
local notation "coordinates" => WithLp.linearEquiv 2 ℝ C₂

/-- The linear part of the triangle map expressed in Euclidean coordinates. -/
noncomputable def stokesTriangleQuadratureMap {Ω : Opens V₂} (T : Triangulation Ω) (e : T.elems) :
    C₂ ≃ₗ[ℝ] C₂ :=
  let C := coordinates
  (C.symm.trans (T.linearPart e).toLinearEquiv).trans C

/-- A reference triangle rule of degree $m$ gives a rule of the same degree for an open
triangular element. The reference rule may use boundary nodes, since the boundary has
zero volume and the integrands are polynomials. -/
theorem stokesTriangleQuadrature {Ω : Opens V₂} (T : Triangulation Ω) (e : T.elems)
    {K : Type*} [Fintype K] {w : K → ℝ} {x : K → C₂} {m : ℕ}
    (hQ : Approximation.IsExactOn (volume.restrict Quadrature.refTriangle) w x m) :
    let A := stokesTriangleQuadratureMap T e
    let cell := (StokesElementPartition.ofTriangulation T).cell e
    Approximation.IsExactOn (volume.restrict (WithLp.ofLp '' (cell : Set V₂)))
      (fun k => |LinearMap.det A.toLinearMap| * w k)
      (fun k => A (x k) + WithLp.ofLp (e.1 0)) m := by
  dsimp only
  let A := stokesTriangleQuadratureMap T e
  let f := (MeasurableEquiv.toLp 2 C₂).symm
  have href : f '' EuclideanSpace.closedReferenceTriangle = Quadrature.refTriangle := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨f.symm y, hy, f.apply_symm_apply y⟩
  have hclosed : (fun y => A y + WithLp.ofLp (e.1 0)) '' Quadrature.refTriangle =
      f '' (T.closedK e) := by
    rw [← href, ← T.image_closedReferenceTriangle, ← Set.image_comp, ← Set.image_comp]
    rfl
  have hs : T.K e =ᵐ[(volume : Measure V₂)] T.closedK e := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by simp [Set.sdiff_eq_empty.mpr (T.K_subset_closedK e)], ?_⟩
    rw [← T.closure_K e, ← (T.isOpen_K e).frontier_eq]
    exact EuclideanSpace.volume_frontier_openTriangle _ _ _
  have hcoords : f '' T.K e =ᵐ[(volume : Measure C₂)] f '' T.closedK e := by
    rw [← (PiLp.volume_preserving_ofLp (Fin 2)).map_eq]
    apply f.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hs] with y hy
    simpa only [← Set.mem_preimage, Set.preimage_image_eq _ f.injective] using hy
  refine stokesElementQuadrature_affine Quadrature.measurableSet_refTriangle
    (StokesElementPartition.ofTriangulation T) e A.toLinearMap A.injective _ ?_ hQ
  change f '' T.K e =ᵐ[volume] (fun y => A y + WithLp.ofLp (e.1 0)) '' Quadrature.refTriangle
  rw [hclosed]
  exact hcoords

end TriangleQuadrature

end ElmanSilvesterWathen.Chapter03
