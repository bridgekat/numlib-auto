/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.PressureGradient
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section03

/-!
# Elman, Silvester and Wathen, Chapter 3: The pressure-gradient inf–sup quotient

Sections 3.5.1 and 3.5.2 of [elman2014finite] compare the consistent pressure Poisson matrix with
the conforming pressure stiffness. Velocity mass takes the place of velocity stiffness in the
weighted divergence quotient. The upper bound follows from Green's formula and the $L^2$
Cauchy–Schwarz inequality for the gradient pairing.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter09 Chapter10 EuclideanSpace Matrix MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace Matrix

noncomputable section

variable {d : ℕ} (Ω : Opens (FlowSpace d))
variable {v p : Type*} [Fintype v] [Fintype p]

local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "valL" => fnL ℝ (OrthonormalBasis.toBasis (basisFun (Fin d) ℝ)) 1 2 Ω volume

/-- The three matrices in the pressure-gradient inf–sup comparison. -/
structure StokesPressurePoissonForms (v p : Type*) where
  /-- The Galerkin $L^2$ velocity mass matrix. -/
  velocityMass : Matrix v v ℝ
  /-- The conforming pressure gradient Gram matrix. -/
  pressureLaplacian : Matrix p p ℝ
  /-- The pressure Gram matrix obtained by the inverse velocity mass. -/
  consistentPressurePoisson : Matrix p p ℝ

section Conforming

variable {X : Submodule ℝ (StokesVelocity Ω)}
  {Y : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}
  (φ : Basis v ℝ X) (ψ : Basis p ℝ Y)

local notation "Qv" => unsteadyVelocityMass Ω φ
local notation "Ap" => Chapter01.poissonStiffness (Ω := Ω) ψ
local notation "B" =>
  Chapter09.pressureGradientDivergenceMatrix (Ω := Ω)
    (fun j : v => Subtype.val (φ j)) (fun i : p => Subtype.val (ψ i))

set_option synthInstance.maxHeartbeats 100000 in
-- Resolve the nested Sobolev basis spaces.
set_option maxHeartbeats 1500000 in
-- Elaborate the two physical Sobolev basis families.
open scoped Classical in
/-- **Equations (3.171)–(3.173)** of [elman2014finite]. The velocity mass and
the conforming pressure gradient Gram matrix weight the discrete divergence.
The consistent pressure Poisson matrix is $BQ_v^{-1}B^T$. -/
def stokesPressurePoissonMatrices
    (velocityBasis : Basis v ℝ X) (pressureBasis : Basis p ℝ Y) :
    StokesPressurePoissonForms v p where
  velocityMass := Chapter10.unsteadyVelocityMass Ω velocityBasis
  pressureLaplacian := Chapter01.poissonStiffness pressureBasis
  consistentPressurePoisson :=
    stokesPressureSchur (Chapter10.unsteadyVelocityMass Ω velocityBasis)
      (Chapter09.pressureGradientDivergenceMatrix (Ω := Ω)
        (fun j : v => (velocityBasis j).val) (fun i : p => (pressureBasis i).val))

set_option maxHeartbeats 1500000 in
-- Reduce the pressure basis coercions in the Gram identity.
private theorem dirichletForm_eq_pressureQuadratic (q : p → ℝ) :
    q ⬝ᵥ (Ap *ᵥ q) = Elliptic.dirichletForm Ω (ψ.equivFun.symm q) (ψ.equivFun.symm q) := by
  have he : (ψ.equivFun.symm q : H) = (∑ i : p, q i • (ψ i).val : H) := by
    change Y.subtype (ψ.equivFun.symm q) = _
    rw [Basis.equivFun_symm_apply, map_sum]
    simp only [map_smul, Submodule.subtype_apply]
  rw [he]
  exact SesqForm.dotProduct_gramMatrix_mulVec_real (Elliptic.dirichletForm Ω)
    (fun i => (ψ i : H)) q q

set_option maxHeartbeats 1500000 in
-- Elaborate the pressure Poisson matrices in both weighted expressions.
open scoped Classical in
/-- **Equation (3.173)** of [elman2014finite]. The pressure-gradient inf–sup
quotient at a fixed pressure is the square root of the consistent pressure
Poisson form divided by the conforming pressure gradient seminorm. -/
theorem stokesPressurePoisson_quotient (q : p → ℝ) :
    stokesWeightedInfSup Qv B Ap q =
      Real.sqrt (q ⬝ᵥ ((stokesPressurePoissonMatrices Ω φ ψ).consistentPressurePoisson *ᵥ q)) /
        Real.sqrt (q ⬝ᵥ (Ap *ᵥ q)) :=
  stokesWeightedInfSup_eq (unsteadyVelocityMass_posDef Ω φ) B Ap q

set_option maxHeartbeats 1500000 in
-- Expand the Galerkin pressure and velocity bases in the physical pairing.
private theorem divergenceMatrix_pairing (x : v → ℝ) (q : p → ℝ) :
    q ⬝ᵥ (B *ᵥ x) =
      -conformingPressureDivergenceForm Ω (ψ.equivFun.symm q) (φ.equivFun.symm x) := by
  have hp : (ψ.equivFun.symm q : H) = (∑ i : p, q i • (ψ i).val : H) := by
    change Y.subtype (ψ.equivFun.symm q) = _
    rw [Basis.equivFun_symm_apply, map_sum]
    simp only [map_smul, Submodule.subtype_apply]
  have hv : (φ.equivFun.symm x : U) = (∑ j : v, x j • (φ j).val : U) := by
    change X.subtype (φ.equivFun.symm x) = _
    rw [Basis.equivFun_symm_apply, map_sum]
    simp only [map_smul, Submodule.subtype_apply]
  rw [hp, hv]
  let F (i : p) (j : v) := conformingPressureDivergenceForm Ω (ψ i).val (φ j).val
  calc
    _ = ∑ j, ∑ i, q i * (-F i j * x j) := by
      simp only [dotProduct, Matrix.mulVec, pressureGradientDivergenceMatrix, Finset.mul_sum, F]
      exact Finset.sum_comm
    _ = _ := by
      simp only [F, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

set_option maxHeartbeats 1500000 in
-- Use the weak Green identity and the component mass norm.
open scoped Classical in
/-- **Equation (3.174)** of [elman2014finite]. For tests with zero normal
trace, the conforming pressure Laplacian dominates the consistent pressure
Poisson form. Zero full velocity trace is a sufficient boundary condition. -/
theorem stokesPressurePoisson_le_laplacian {D : BoundaryData Ω} (T : D.TraceFamily)
    (hX : ∀ u : X, pressureGradientNormalTrace T univ (u : U) = 0) (q : p → ℝ) :
    q ⬝ᵥ ((stokesPressurePoissonMatrices Ω φ ψ).consistentPressurePoisson *ᵥ q) ≤
      q ⬝ᵥ (Ap *ᵥ q) := by
  let u (x : v → ℝ) := (φ.equivFun.symm x : U)
  let r := (ψ.equivFun.symm q : H)
  let C := stokesPressureSchur Qv B
  have hA := unsteadyVelocityMass_posDef Ω φ
  have hg (x : v → ℝ) : q ⬝ᵥ (B *ᵥ x) = pressureGradientForm Ω r (u x) := by
    have h := pressureGradientForm_green T (ΓN := ∅) MeasurableSet.empty r (u x)
      (by
        rw [compl_empty]
        exact hX (φ.equivFun.symm x))
    have h₀ : pressureGradientBoundaryForm T ∅ r (u x) = 0 := by
      simp [pressureGradientBoundaryForm_apply]
    rw [h₀, add_zero] at h
    exact (divergenceMatrix_pairing Ω φ ψ x q).trans h.symm
  have henergy : q ⬝ᵥ (Ap *ᵥ q) = ∑ i : Fin d, ‖weakDeriv r (MultiIndexLE.single i)‖ ^ 2 := by
    rw [dirichletForm_eq_pressureQuadratic, Elliptic.dirichletForm_apply_inner]
    simp only [real_inner_self_eq_norm_sq, r]
  have hbound (x : v → ℝ) :
      |q ⬝ᵥ (B *ᵥ x)| ≤ Real.sqrt (q ⬝ᵥ (Ap *ᵥ q)) *
        Real.sqrt (x ⬝ᵥ (Qv *ᵥ x)) := by
    rw [hg, pressureGradientForm_apply, henergy, unsteadyVelocityMass_quadratic]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _).trans ?_
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hgreat := stokesPressureSchur_isGreatest hA B q
  obtain ⟨x, hx⟩ := hgreat.1
  have hsqrt : Real.sqrt (q ⬝ᵥ (C *ᵥ q)) ≤ Real.sqrt (q ⬝ᵥ (Ap *ᵥ q)) := by
    rw [← hx]
    by_cases hx₀ : x = 0
    · simp [hx₀]
    · have hp : 0 < x ⬝ᵥ (Qv *ᵥ x) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx₀
      exact (div_le_iff₀ (Real.sqrt_pos.2 hp)).mpr (hbound x)
  have hCs : 0 ≤ q ⬝ᵥ (C *ᵥ q) := by
    simpa only [star_trivial] using (stokesPressureSchur_posSemidef hA B).dotProduct_mulVec_nonneg q
  have hAs : 0 ≤ q ⬝ᵥ (Ap *ᵥ q) := by rw [henergy]; positivity
  exact (Real.sqrt_le_sqrt_iff hAs).mp hsqrt

set_option maxHeartbeats 1500000 in
-- Match the conforming Galerkin pressure stiffness with the Poisson kernel.
/-- **Remark 3.26** of [elman2014finite]. The conforming pressure stiffness
on a connected domain, in a basis forming a partition of unity, has exactly
the constant pressure coefficient line as its kernel. -/
theorem remark_3_26 (hΩ : IsConnected (Ω : Set (FlowSpace d)))
    (hψ : IsPoissonPartitionOfUnity ψ) :
    (Ap).mulVecLin.ker = ℝ ∙ (1 : p → ℝ) :=
  poissonStiffness_ker ψ hΩ.isPreconnected hψ

end Conforming

open scoped Classical in
/-- The consistent pressure Poisson matrix uses only $L^2$ pressure basis
functions and remains defined for discontinuous pressures. -/
def stokesConsistentPressurePoisson
    {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Q) : Matrix p p ℝ :=
  stokesPressureSchur (unsteadyVelocityMass Ω φ) (mixedStokesDivergence Ω φ ψ)

section ComponentMass

variable {ι : Type*} {X : Submodule ℝ (StokesVelocity Ω)}
  (φV : Basis (ι × Fin d) ℝ X) (φ : ι → SobolevEuclidean d 1 2 Ω)

set_option maxHeartbeats 2500000 in
-- Infer the scalar Sobolev and vector volume coercions.
open scoped Classical in
/-- **Remark 3.25** of [elman2014finite]. With the same scalar basis in each
coordinate direction, the physical velocity mass is a repeated block
diagonal of the scalar mass matrices. -/
theorem remark_3_25
    (hφ : ∀ (i : ι) (a : Fin d), (φV (i, a)).val = PiLp.single 2 a (φ i)) :
    unsteadyVelocityMass Ω φV =
      blockDiagonal (fun _ : Fin d => stokesPressureMass (Ω := Ω)
        (fun (i : ι) => valL (φ i))) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [unsteadyVelocityMass, Matrix.of_apply, hφ, unsteadyVelocityMassForm_single,
    blockDiagonal_apply, stokesPressureMass]
  by_cases hab : a = b <;> simp [hab, eq_comm, real_inner_comm]

private theorem repeatedMass_mulVec [Fintype ι] (M : Matrix ι ι ℝ)
    (z : ι × Fin d → ℝ) (i : ι) (a : Fin d) :
    (blockDiagonal (fun _ : Fin d => M) *ᵥ z) (i, a) = (M *ᵥ (fun j => z (j, a))) i := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  change (∑ j : ι, ∑ b : Fin d, blockDiagonal (fun _ : Fin d => M) (i, a) (j, b) *
    z (j, b)) = _
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [blockDiagonal_apply]

set_option maxHeartbeats 1500000 in
-- Elaborate both finite index families of the component basis.
open scoped Classical in
/-- The scalar coefficient bounds in (3.175)–(3.176) pass to the physical
velocity mass with the same constants in every component. -/
theorem stokesComponentMass_scaling [Fintype ι]
    (hφ : ∀ (i : ι) (a : Fin d), (φV (i, a)).val = PiLp.single 2 a (φ i))
    {a b : ℝ}
    (hlo : let M := stokesPressureMass (Ω := Ω) (fun (i : ι) => valL (φ i))
      ∀ x : ι → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x))
    (hhi : let M := stokesPressureMass (Ω := Ω) (fun (i : ι) => valL (φ i))
      ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ b * (x ⬝ᵥ x))
    (z : ι × Fin d → ℝ) :
    a * (z ⬝ᵥ z) ≤ z ⬝ᵥ (unsteadyVelocityMass Ω φV *ᵥ z) ∧
      z ⬝ᵥ (unsteadyVelocityMass Ω φV *ᵥ z) ≤ b * (z ⬝ᵥ z) := by
  let M := stokesPressureMass (Ω := Ω) (fun (i : ι) => valL (φ i))
  let x (k : Fin d) (i : ι) := z (i, k)
  have hn : z ⬝ᵥ z = ∑ k, x k ⬝ᵥ x k := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have hm : z ⬝ᵥ (unsteadyVelocityMass Ω φV *ᵥ z) = ∑ k, x k ⬝ᵥ (M *ᵥ x k) := by
    rw [remark_3_25 Ω φV φ hφ, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [repeatedMass_mulVec]
  rw [hn, hm, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => hlo (x k), Finset.sum_le_sum fun k _ => hhi (x k)⟩

end ComponentMass

end

end ElmanSilvesterWathen.Chapter03
