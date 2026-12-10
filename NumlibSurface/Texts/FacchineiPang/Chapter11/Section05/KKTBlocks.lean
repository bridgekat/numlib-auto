/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.KKTBlocks

/-!
# The mixed P₀ test for the KKT Jacobian
-/

open Complementarity Complementarity.InteriorPoint

namespace FacchineiPang.Chapter11

variable {ι X U : Type*} [Fintype ι]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
local notation "V" => EuclideanSpace ℝ ι

/-- Lemma 11.5.10 of [facchinei2003finite]. At a point in the positive
domain, `G` and `H` are the inequality and equality Jacobians and `J`
is the primal Jacobian of the Lagrangian field. The displayed three KKT
blocks satisfy the mixed P₀ property under (PD) and (LI). -/
theorem lemma_11_5_10
    (G : X →ₗ[ℝ] V) (J : X →ₗ[ℝ] X) (H : X →ₗ[ℝ] U)
    (hPD : KKTPositiveDefiniteness G J H) (hLI : Function.Injective H.adjoint) :
    IsMixedPZero (kktMultiplierBlock (U := U) G) (kktSlackBlock (ι := ι) (X := X) (U := U))
      (kktFreeBlock G J H) :=
  isMixedPZero_kktBlocks G J H hPD hLI

end FacchineiPang.Chapter11
