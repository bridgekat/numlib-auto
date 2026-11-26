/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1ProjectionPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section05

/-!
# The fitted equal-order pressure projection matrix

The Gram matrix of the physical pressure fluctuations represents the sum of
the cell integrals in (3.93) of [elman2014finite]. In the full continuous
bilinear pressure space its null vectors represent constant pressures.
The enclosed volume-mean-zero pressure matrix is positive definite.
-/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 Matrix MeasureTheory Module Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I n m : Type*} [Fintype I]
variable (M : PoissonRectangleQ1Mesh Ω I)

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω

/-- The physical pressure projection matrix of (3.90)–(3.94), with the
trial pressure in the column slot. -/
def stokesFittedQ1Q1ProjectionMatrix {presSpace : Submodule ℝ (StokesPressure Ω)}
    (ψ : Basis m ℝ presSpace) : Matrix m m ℝ :=
  SesqForm.gramMatrix (stokesRectanglePressureProjectionForm M) (fun i => (ψ i : P))

/-- The stiffness, divergence, pressure mass and pressure projection of the
equal-order fitted pair in the supplied Galerkin bases. -/
def stokesFittedQ1Q1Matrices {velSpace : Submodule ℝ (StokesVelocity Ω)}
    {presSpace : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis n ℝ velSpace) (ψ : Basis m ℝ presSpace) : StokesMatrixForms n m :=
  stokesMatrixForms Ω φ ψ (stokesFittedQ1Q1ProjectionMatrix M ψ)

local notation "C[" ψ "]" => stokesFittedQ1Q1ProjectionMatrix M ψ

/-- The Gram pairing is the physical cell-average fluctuation pairing of the
represented discrete pressures. -/
theorem stokesFittedQ1Q1ProjectionMatrix_pairing [Fintype m]
    {presSpace : Submodule ℝ (StokesPressure Ω)}
    (ψ : Basis m ℝ presSpace) (q r : m → ℝ) :
    r ⬝ᵥ (C[ψ] *ᵥ q) =
      stokesRectanglePressureProjectionForm M (ψ.equivFun.symm q) (ψ.equivFun.symm r) := by
  have hsum (x : m → ℝ) : (ψ.equivFun.symm x : P) = ∑ i, x i • (ψ i : P) := by
    change presSpace.subtype (ψ.equivFun.symm x) = _
    rw [ψ.equivFun_symm_apply, map_sum]
    simp
  rw [hsum q, hsum r]
  exact SesqForm.dotProduct_gramMatrix_mulVec_real
    (stokesRectanglePressureProjectionForm M) (fun i => (ψ i : P)) q r

private theorem projectionMatrix_isHermitian {presSpace : Submodule ℝ (StokesPressure Ω)}
    (ψ : Basis m ℝ presSpace) : C[ψ].IsHermitian := by
  apply isHermitian_iff_isSymm.mpr
  ext i j
  change stokesRectanglePressureProjectionForm M (ψ i) (ψ j) =
    stokesRectanglePressureProjectionForm M (ψ j) (ψ i)
  rw [stokesRectanglePressureProjectionForm_apply, stokesRectanglePressureProjectionForm_apply,
    real_inner_comm]

/-- The fitted physical stabilization is positive semidefinite in any pressure basis. -/
theorem stokesFittedQ1Q1ProjectionMatrix_posSemidef [Finite m]
    {presSpace : Submodule ℝ (StokesPressure Ω)}
    (ψ : Basis m ℝ presSpace) :
    C[ψ].PosSemidef := by
  let := Fintype.ofFinite m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (projectionMatrix_isHermitian M ψ) ?_
  intro q
  rw [star_trivial, stokesFittedQ1Q1ProjectionMatrix_pairing,
    stokesRectanglePressureProjectionForm_self]
  positivity

/-- The consistent pressure mass dominates the stabilization in the quadratic
form order of (3.96). -/
theorem stokesFittedQ1Q1ProjectionMatrix_le_mass [Finite n] [Finite m]
    {velSpace : Submodule ℝ (StokesVelocity Ω)} {presSpace : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis n ℝ velSpace) (ψ : Basis m ℝ presSpace) :
    ((stokesFittedQ1Q1Matrices M φ ψ).pressureMass - C[ψ]).PosSemidef := by
  let := Fintype.ofFinite n
  let := Fintype.ofFinite m
  have hQ := stokesMatrixForms_pressureMass_posDef Ω φ ψ C[ψ]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hQ.isHermitian.sub (projectionMatrix_isHermitian M ψ)) ?_
  intro q
  rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg,
    stokesFittedQ1Q1ProjectionMatrix_pairing, stokesRectanglePressureProjectionForm_self]
  change _ ≤ q ⬝ᵥ ((stokesMatrixForms Ω φ ψ C[ψ]).pressureMass *ᵥ q)
  rw [(stokesMatrixForms_quadratic Ω φ ψ C[ψ] 0 q).2]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (stokesRectanglePressureFluctuation_norm_le M (ψ.equivFun.symm q)) 2

variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]

/-- The full fitted pressure matrix vanishes exactly on coefficients of a
physical constant pressure. -/
theorem stokesFittedQ1Q1ProjectionMatrix_mulVec_eq_zero_iff [Fintype m]
    (hΩ : IsConnected (Ω : Set V))
    (ψ : Basis m ℝ (stokesRectangleQ1PressureSpace M)) (q : m → ℝ) :
    C[ψ] *ᵥ q = 0 ↔ ∃ t : ℝ, (ψ.equivFun.symm q : P) = t • stokesConstantPressure Ω := by
  rw [← (stokesFittedQ1Q1ProjectionMatrix_posSemidef M ψ).dotProduct_mulVec_zero_iff,
    star_trivial, stokesFittedQ1Q1ProjectionMatrix_pairing]
  exact stokesRectangleQ1Projection_self_eq_zero_iff M hΩ (ψ.equivFun.symm q)

/-- After imposing the physical volume-mean-zero gauge the fitted
stabilization matrix is positive definite. -/
theorem stokesFittedQ1Q1ProjectionMatrix_posDef [Finite m] (hΩ : IsConnected (Ω : Set V))
    (ψ : Basis m ℝ (stokesRectangleQ1MeanZero M)) :
    C[ψ].PosDef := by
  let := Fintype.ofFinite m
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (projectionMatrix_isHermitian M ψ) ?_
  intro q hq
  rw [star_trivial, stokesFittedQ1Q1ProjectionMatrix_pairing]
  apply stokesRectangleQ1Projection_self_pos M hΩ
  exact fun h => hq (ψ.equivFun.symm.injective (h.trans ψ.equivFun.symm.map_zero.symm))

end
end ElmanSilvesterWathen.Chapter04
