/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.CoerciveProjection

/-!
# The inverse of a coercive normal map

Section 4.3.1 of [facchinei2003finite] uses the loaded weighted projector
to invert a normal map associated with a symmetric positive definite
matrix. Nonemptiness of the feasible set is implicit in the use of its
projector.
-/

open Set

namespace FacchineiPang.Chapter04

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- The loaded weighted projector $Pi_K^M$ used in Proposition 4.3.3
of [facchinei2003finite]. Its input is the linear term in the quadratic
projection problem. -/
noncomputable def weightedProjector_4_3 (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (M : Mat) (hM : M.PosDef) : E → E :=
  AffineVI.coerciveProjection hne hcl hcv hM.isSymmetricCoercive_toEuclideanLin.2

/-- The loaded weighted projector in Section 4.3.1 of [facchinei2003finite]
returns the unique minimizer of the loaded quadratic energy. -/
theorem weightedProjector_4_3_eq_iff_isMinOn (K : Set E) (hne : K.Nonempty)
    (hcl : IsClosed K) (hcv : Convex ℝ K) (M : Mat) (hM : M.PosDef) (d : E)
    {y : E} (hy : y ∈ K) :
    weightedProjector_4_3 K hne hcl hcv M hM d = y ↔
      IsMinOn (fun u => (1 / 2 : ℝ) * inner ℝ (M.toEuclideanLin u) u - inner ℝ d u) K y :=
  AffineVI.coerciveProjection_eq_iff_isMinOn hne hcl hcv
    hM.isSymmetricCoercive_toEuclideanLin.2 hM.isSymmetricCoercive_toEuclideanLin.1 d hy

/-- Equation (4.3.1) of [facchinei2003finite]. The weighted projector returns
a feasible point when loaded with its image under the stiffness matrix. -/
theorem equation_4_3_1 (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (M : Mat) (hM : M.PosDef) {x : E} (hx : x ∈ K) :
    weightedProjector_4_3 K hne hcl hcv M hM (M.toEuclideanLin x) = x :=
  AffineVI.coerciveProjection_apply_field hne hcl hcv
    hM.isSymmetricCoercive_toEuclideanLin.2 hx

/-- Proposition 4.3.3 of [facchinei2003finite]. The normal map of a symmetric
positive definite matrix has the indicated Lipschitz inverse, and composition
with the metric projector gives the loaded weighted projector. -/
theorem proposition_4_3_3 (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (M : Mat) (hM : M.PosDef) :
    let P := weightedProjector_4_3 K hne hcl hcv M hM
    let N := variationalInequalityNormalMap K M.toEuclideanLin
    let H := fun d => (1 - M.toEuclideanLin) (P d) + d
    ∃ e : E ≃ₜ E, (e : E → E) = N ∧ (e.symm : E → E) = H ∧
      bestApprox K ∘ H = P ∧ P ∘ N = bestApprox K ∧
      ∃ (L L' : NNReal), LipschitzWith L e ∧ LipschitzWith L' e.symm :=
  AffineVI.normalMap_coercive_homeomorph hne hcl hcv hM.isSymmetricCoercive_toEuclideanLin.2

end FacchineiPang.Chapter04
