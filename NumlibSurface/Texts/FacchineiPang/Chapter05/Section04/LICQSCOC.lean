/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.LICQSCOC

/-!
# The combined LICQ and SCOC test
-/

open Constrained

namespace FacchineiPang.Chapter05

/-- **Proposition 5.4.17** of [facchinei2003finite], in coordinates at a KKT
pair. The active constraint gradients and the primal Lagrangian Jacobian
are evaluated at the base point. -/
theorem proposition_5_4_17 {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (a : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ ι → Matrix (Fin n) (Fin n) ℝ)
    (ell : EuclideanSpace ℝ ι) (hell : ell ∈ inequalityMultiplierSet A a f) :
    let S := multiplierSupport ell
    let C := signedKKTComplement (B ell) a S A
    (IsUnit (signedKKTMatrix (J := S) (B ell) a) ∧ ∀ T : Finset ↥(A \ S), 0 <
      (C.submatrix (Subtype.val : T → ↥(A \ S)) Subtype.val).det) ↔
      LinearIndependent ℝ (fun i : A => a i) ∧ HasStrongCoherentOrientation A a f B :=
  isUnit_and_hasPositivePrincipalMinors_iff_licq_scoc A a f B ell hell

end FacchineiPang.Chapter05
