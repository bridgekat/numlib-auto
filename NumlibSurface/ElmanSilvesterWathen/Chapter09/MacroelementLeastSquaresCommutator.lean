/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementPressure

/-! # Macroelement pressure stabilization for the least-squares commutator -/

open Matrix MeasureTheory ContinuousLinearMap TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03

noncomputable section

variable {Ω : Opens (FlowSpace 2)} {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

local notation "P" => StokesPressure Ω

/-- The area of a macroelement is the sum of the areas of its disjoint
fine-cell interiors. -/
def lscMacroelementArea (j : J) : ℝ :=
  ∑ i ∈ stokesRectangleMacroelementCells A j, (M.cells i).width * (M.cells i).height

private def lscMacroelementPressureForm (weight : J → ℝ) : P →L[ℝ] P →L[ℝ] ℝ := by
  classical
  exact ∑ j, weight j • ∑ e : ↥(A.internal j),
    let jump := stokesRectanglePressureMean M e.val.1 -
      stokesRectanglePressureMean M
        (poissonRectanglePartner M R e.val (A.isInterior j e.val e.property)).1
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp jump jump

/-- **Equation (9.55)** of [elman2014finite]. The first $Q_1$–$P_0$
least-squares commutator stabilizer uses the normalized side jump
pairing with constant weight one quarter. -/
def leastSquaresCommutatorFirstStabilizer : P →L[ℝ] P →L[ℝ] ℝ :=
  lscMacroelementPressureForm A (fun _ => 1 / 4)

/-- **Equation (9.57)** of [elman2014finite]. The second $Q_1$–$P_0$
least-squares commutator stabilizer uses viscosity divided by four times
the area of the macroelement. -/
def leastSquaresCommutatorSecondStabilizer (ν : ℝ) : P →L[ℝ] P →L[ℝ] ℝ :=
  lscMacroelementPressureForm A (fun j => ν / (4 * lscMacroelementArea A j))

private theorem lscMacroelementPressureForm_expansion (weight : J → ℝ) (p q : I → ℝ) :
    lscMacroelementPressureForm A weight (stokesRectanglePZeroExpansion M p)
      (stokesRectanglePZeroExpansion M q) =
      ∑ j, weight j * ∑ e : ↥(A.internal j),
        (∫ _x, stokesRectanglePZeroJump A p j e * stokesRectanglePZeroJump A q j e
          ∂poissonRectangleSideMeasure M e.val) /
          (poissonRectangleSideMeasure M e.val).real Set.univ := by
  classical
  simp only [lscMacroelementPressureForm, sum_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, sub_apply,
    ContinuousLinearMap.mul_apply', smul_eq_mul, stokesRectanglePZeroExpansion_mean]
  refine Finset.sum_congr rfl fun j _ => congrArg (weight j * ·) ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_const, smul_eq_mul]
  exact (mul_div_cancel_left₀ _ (poissonRectangleSideMeasure_real_pos M e.val).ne').symm

/-- On assembled cell constants, the two pressure forms in (9.55) and
(9.57) are the weighted normalized arclength pairings on physical sides. -/
theorem leastSquaresCommutatorStabilizers_expansion (ν : ℝ) (p q : I → ℝ) :
    let pp := stokesRectanglePZeroExpansion M p
    let qq := stokesRectanglePZeroExpansion M q
    let side (j : J) (e : ↥(A.internal j)) :=
      (∫ _x, stokesRectanglePZeroJump A p j e * stokesRectanglePZeroJump A q j e
        ∂poissonRectangleSideMeasure M e.val) / (poissonRectangleSideMeasure M e.val).real Set.univ
    leastSquaresCommutatorFirstStabilizer A pp qq =
        ∑ j, (1 / 4) * ∑ e : ↥(A.internal j), side j e ∧
      leastSquaresCommutatorSecondStabilizer A ν pp qq =
        ∑ j, (ν / (4 * lscMacroelementArea A j)) * ∑ e : ↥(A.internal j), side j e := by
  exact ⟨lscMacroelementPressureForm_expansion A (fun _ => 1 / 4) p q,
    lscMacroelementPressureForm_expansion A (fun j => ν / (4 * lscMacroelementArea A j)) p q⟩

/-- **Equation (9.54)** of [elman2014finite]. The auxiliary potential
equation has the pressure row of a stabilized divergence block. -/
def IsLeastSquaresCommutatorPotentialRow (u : StokesVelocity Ω) (p : I → ℝ) : Prop :=
  ∀ q : I → ℝ,
    -stokesPressureForm Ω (stokesRectanglePZeroExpansion M q) u -
      leastSquaresCommutatorFirstStabilizer A (stokesRectanglePZeroExpansion M p)
        (stokesRectanglePZeroExpansion M q) = 0

/-- The auxiliary incompressibility equation pairs exactly the physical
weak divergence and its normalized internal arclength stabilization. -/
theorem leastSquaresCommutatorPotentialRow_iff (u : StokesVelocity Ω) (p : I → ℝ) :
    IsLeastSquaresCommutatorPotentialRow A u p ↔
      ∀ q : I → ℝ,
        -stokesPressureForm Ω (stokesRectanglePZeroExpansion M q) u =
          ∑ j, (1 / 4) * ∑ e : ↥(A.internal j),
            (∫ _x, stokesRectanglePZeroJump A p j e * stokesRectanglePZeroJump A q j e
              ∂poissonRectangleSideMeasure M e.val) /
              (poissonRectangleSideMeasure M e.val).real Set.univ := by
  unfold IsLeastSquaresCommutatorPotentialRow
  apply forall_congr'
  intro q
  rw [(leastSquaresCommutatorStabilizers_expansion A 0 p q).1, sub_eq_zero]

/-- The stabilization matrix is assembled in the physical cell-indicator
basis. The weight is constant for (9.55) and varies by macroelement for (9.57). -/
def leastSquaresCommutatorMacroelementMatrix
    (C : P →L[ℝ] P →L[ℝ] ℝ) : Matrix I I ℝ :=
  fun i k => C (stokesRectanglePressureBasis M k) (stokesRectanglePressureBasis M i)

/-- In coefficient coordinates the assembled matrix represents the
physical pressure pairing. -/
theorem leastSquaresCommutatorMacroelementMatrix_bilinear
    (C : P →L[ℝ] P →L[ℝ] ℝ) (p q : I → ℝ) :
    q ⬝ᵥ (leastSquaresCommutatorMacroelementMatrix (M := M) C *ᵥ p) =
      C (stokesRectanglePZeroExpansion M p) (stokesRectanglePZeroExpansion M q) := by
  rw [stokesRectanglePZeroExpansion_apply, stokesRectanglePZeroExpansion_apply]
  simp only [leastSquaresCommutatorMacroelementMatrix, dotProduct, mulVec, map_sum, sum_apply,
    map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end

/-- For the rectangular patch, the second mass-weighted Schur factor
scales the Stokes Schur complement with an explicit aspect-ratio factor.
When the fine cells are square this factor reduces to $36\nu/h^4$. -/
theorem q1p0MacroelementSecondSchur_eq_scaled {hx hy : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) (ν : ℝ) :
    let Q := q1p0MacroelementVelocityMass hx hy
    let A := Matrix.diagonal (fun _ : Fin 2 => q1p0ViscousDiagonal hx hy)
    let Bt := q1p0DivergenceTranspose hx hy
    Btᵀ * (Q⁻¹ * (ν • A) * Q⁻¹) * Bt =
      (9 * ν * (hx / hy + hy / hx) ^ 2 / (hx * hy) ^ 2) • q1p0Schur hx hy := by
  dsimp only
  have hd : 0 < q1p0ViscousDiagonal hx hy := by
    unfold q1p0ViscousDiagonal
    positivity
  rw [q1p0Macroelement_massScaled_diffusion hxpos hypos, ← Matrix.smul_one_eq_diagonal]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, q1p0Schur, smul_smul]
  congr 1
  have hcoef : 9 * ν * (hx / hy + hy / hx) ^ 2 / (hx * hy) ^ 2 =
      (81 * ν / (16 * (hx * hy) ^ 2)) * q1p0ViscousDiagonal hx hy ^ 2 := by
    rw [q1p0ViscousDiagonal, add_comm (hy / hx)]
    ring
  let d := q1p0ViscousDiagonal hx hy
  rw [hcoef]
  change _ * d = _ * d ^ 2 * d⁻¹
  rw [mul_assoc _ (d ^ 2) d⁻¹, pow_two d, mul_assoc d d d⁻¹, mul_inv_cancel₀ hd.ne', mul_one]

end ElmanSilvesterWathen.Chapter09
