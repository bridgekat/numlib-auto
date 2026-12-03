/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ExtremeMultiplierSupport

/-!
# The Schur criterion stated with extreme multipliers
-/

open Constrained Set

namespace FacchineiPang.Chapter05

/-- **Lemma 5.4.16** of [facchinei2003finite], quantified over the extreme
points of the multiplier polyhedron. -/
theorem lemma_5_4_16_extreme_multipliers {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Set ι) (a : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ ι → Matrix (Fin n) (Fin n) ℝ) :
    HasStrongCoherentOrientation I a f B ↔
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ ell ∈ (inequalityMultiplierSet I a f).extremePoints ℝ,
          0 < σ * (signedKKTMatrix (J := multiplierSupport ell) (B ell) a).det) ∧
      ∀ J ell, isSCOCBlock I a f J ell →
        0 < (signedKKTComplement (B ell) a (multiplierSupport ell) J).det := by
  rw [hasStrongCoherentOrientation_iff_signedKKTComplement]
  simp only [mem_extremePoints_inequalityMultiplierSet_iff, and_imp]

end FacchineiPang.Chapter05
