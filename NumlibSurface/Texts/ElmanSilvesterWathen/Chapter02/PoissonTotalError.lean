/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section01

/-!
# Elman, Silvester and Wathen, Chapter 2: Conforming Poisson finite element error and CG

Equation (2.7) of [elman2014finite] splits the squared total gradient error into the squared
Galerkin discretization error and the coefficient energy error. Remark 2.3 follows by applying CG
energy optimality to the stiffness system with the prescribed discrete lift.
-/

open MeasureTheory TopologicalSpace SobolevMultiIndex Matrix
open scoped InnerProductSpace Matrix

namespace ElmanSilvesterWathen.Chapter02

open Chapter01

variable {d n : ℕ} {Ω : Opens (FlowSpace d)}

local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "Vec" => EuclideanSpace ℝ (Fin n)

/-- The free finite element expansion in the Poisson coefficient basis. -/
noncomputable def poissonCoefficientExpansion {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) : Vec →ₗ[ℝ] H :=
  free.subtype.comp
    (φ.equivFun.symm.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)

/-- The expansion is the linear combination of the free shapes. -/
theorem poissonCoefficientExpansion_apply {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (x : Vec) :
    poissonCoefficientExpansion φ x = ∑ i, x i • (φ i : H) := by
  simp [poissonCoefficientExpansion, Module.Basis.equivFun_symm_apply]

private theorem poissonCoefficientExpansion_mem {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (x : Vec) :
    poissonCoefficientExpansion φ x ∈ free := by
  rw [poissonCoefficientExpansion_apply]
  exact free.sum_mem (fun i _ => free.smul_mem _ (φ i).property)

/-- The coefficient energy norm of the Poisson stiffness matrix equals the
gradient norm of the reconstructed free finite element function. -/
theorem poissonEnergyNorm_eq_gradNorm {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (x : Vec) :
    poissonEnergyNorm (poissonStiffness φ) x = gradNorm (poissonCoefficientExpansion φ x) := by
  have h : inner ℝ (toEuclideanLin (poissonStiffness φ) x) x =
      gradNorm (poissonCoefficientExpansion φ x) ^ 2 := by
    rw [poissonCoefficientExpansion_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin]
    simpa [star_trivial] using poissonStiffness_quadratic φ (WithLp.ofLp x)
  change Real.sqrt (inner ℝ (toEuclideanLin (poissonStiffness φ) x) x) = _
  rw [h, Real.sqrt_sq (gradNorm_nonneg _)]

/-- Reconstruct an affine finite element trial using the prescribed lift. -/
noncomputable def poissonCoefficientTrial {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (lift : H) (x : Vec) : H :=
  lift + poissonCoefficientExpansion φ x

/-- A reconstructed coefficient vector belongs to the affine trial space. -/
theorem poissonCoefficientTrial_mem {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (lift : H) (x : Vec) :
    poissonCoefficientTrial φ lift x ∈ poissonDiscreteSpaces free lift := by
  change lift + poissonCoefficientExpansion φ x - lift ∈ free
  rw [add_sub_cancel_left]
  exact poissonCoefficientExpansion_mem φ x

private theorem poissonCoefficientTrial_sub {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (lift : H) (x y : Vec) :
    poissonCoefficientTrial φ lift x - poissonCoefficientTrial φ lift y =
      poissonCoefficientExpansion φ (x - y) := by
  unfold poissonCoefficientTrial
  rw [map_sub]
  abel

/-- The assembled right-hand side contains the free load moments after
subtracting the essential lift's contribution. -/
noncomputable def poissonCoefficientLoad {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (lift : H) (load : H →L[ℝ] ℝ) : Vec :=
  WithLp.toLp 2 (fun i => load (φ i) - Elliptic.dirichletForm Ω lift (φ i))

/-- The Galerkin equations are exactly the stiffness system in Euclidean coordinates. -/
theorem poissonGalerkin_iff_coefficientSystem {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (lift : H) (load : H →L[ℝ] ℝ) (x : Vec) :
    isPoissonGalerkinSolution free lift load (poissonCoefficientTrial φ lift x) ↔
      toEuclideanLin (poissonStiffness φ) x = poissonCoefficientLoad φ lift load := by
  rw [poissonCoefficientTrial, poissonCoefficientExpansion_apply, poissonGalerkinIffMatrix]
  change _ = _ ↔ WithLp.toLp 2 ((poissonStiffness φ).mulVec (WithLp.ofLp x)) = WithLp.toLp 2 _
  constructor
  · intro h
    exact congrArg (WithLp.toLp 2) h
  · intro h
    exact congrArg WithLp.ofLp h

section
variable {σD σN : Measure (FlowSpace d)}
  {traceD : SobolevEuclidean d 1 2 Ω →L[ℝ] Lp ℝ 2 σD} {traceN :
    SobolevEuclidean d 1 2 Ω →L[ℝ] Lp ℝ 2 σN}
  {gD : Lp ℝ 2 σD} {gN : Lp ℝ 2 σN} {f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace d)))}
  {free : Submodule ℝ (SobolevEuclidean d 1 2 Ω)} {lift u : SobolevEuclidean d 1 2 Ω}

/-- **Equation (2.7)** of [elman2014finite]. The squared total gradient error
equals the squared Galerkin discretization error plus the squared coefficient
energy error for every trial with the same discrete Dirichlet lift. -/
theorem poisson_totalError_sq (φ : Module.Basis (Fin n) ℝ free) (hfree : free ≤ traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN gD gN f u) (x y : Vec)
    (hx : isPoissonGalerkinSolution free lift (poissonLoad traceN f gN)
      (poissonCoefficientTrial φ lift x)) :
    gradNorm (u - poissonCoefficientTrial φ lift y) ^ 2 =
      gradNorm (u - poissonCoefficientTrial φ lift x) ^ 2 +
        poissonEnergyNorm (poissonStiffness φ) (x - y) ^ 2 := by
  have h := Chapter01.poissonGalerkin_error_pythagoras hfree hu hx
    (poissonCoefficientTrial_mem φ lift y)
  rw [poissonCoefficientTrial_sub φ lift x y, ← poissonEnergyNorm_eq_gradNorm φ (x - y)] at h
  exact h

/-- **Remark 2.3** of [elman2014finite]. The CG iterate is the unique coefficient
vector that minimizes the total gradient error among the reconstructions in its
affine Krylov space. The exact Galerkin coefficients solve the assembled system. -/
theorem remark_2_3 (φ : Module.Basis (Fin n) ℝ free) (hfree : free ≤ traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN gD gN f u) {x u₀ : Vec}
    (hx : isPoissonGalerkinSolution free lift (poissonLoad traceN f gN)
      (poissonCoefficientTrial φ lift x))
    (hA : (poissonStiffness φ).PosDef) (k : ℕ) :
    let A := poissonStiffness φ
    let rhs := poissonCoefficientLoad φ lift (poissonLoad traceN f gN)
    let K := poissonKrylovSubspace A (rhs - toEuclideanLin A u₀) k
    let xk := (algorithm_2_1 A rhs u₀ k).x
    let totalError := fun y : Vec => gradNorm (u - poissonCoefficientTrial φ lift y)
    ∀ y : Vec, y = xk ↔ y - u₀ ∈ K ∧
      ∀ z : Vec, z - u₀ ∈ K → totalError y ≤ totalError z := by
  intro A rhs K xk totalError y
  have hsys : toEuclideanLin A x = rhs :=
    (poissonGalerkin_iff_coefficientSystem φ lift (poissonLoad traceN f gN) x).mp hx
  have hcompare (z : Vec) : totalError y ≤ totalError z ↔
      poissonEnergyNorm A (x - y) ≤ poissonEnergyNorm A (x - z) := by
    change gradNorm (u - poissonCoefficientTrial φ lift y) ≤
      gradNorm (u - poissonCoefficientTrial φ lift z) ↔
      poissonEnergyNorm A (x - y) ≤ poissonEnergyNorm A (x - z)
    rw [← sq_le_sq₀ (gradNorm_nonneg _) (gradNorm_nonneg _),
      poisson_totalError_sq φ hfree hu x y hx, poisson_totalError_sq φ hfree hu x z hx,
      add_le_add_iff_left]
    exact sq_le_sq₀ (energyNorm_nonneg _ _) (energyNorm_nonneg _ _)
  simp_rw [hcompare]
  exact ((theorem_2_2 (u₀ := u₀) hA hsys k).2 y).1

end
end ElmanSilvesterWathen.Chapter02
