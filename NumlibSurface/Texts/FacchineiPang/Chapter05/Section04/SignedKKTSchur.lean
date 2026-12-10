/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.SignedKKTSchur

/-!
# The Schur complement criterion for strong coherent orientation
-/

open Constrained

namespace FacchineiPang.Chapter05

/-- **Lemma 5.4.16** of [facchinei2003finite]. The extreme multipliers are
specified by linear independence of their support gradients. -/
theorem lemma_5_4_16 {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Set ι) (a : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ ι → Matrix (Fin n) (Fin n) ℝ) :
    HasStrongCoherentOrientation I a f B ↔
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ell ∈ inequalityMultiplierSet I a f,
        LinearIndependent ℝ (fun i : multiplierSupport ell => a i) →
          0 < σ * (signedKKTMatrix (J := multiplierSupport ell) (B ell) a).det) ∧
      ∀ J ell, isSCOCBlock I a f J ell →
        0 < (signedKKTComplement (B ell) a (multiplierSupport ell) J).det :=
  hasStrongCoherentOrientation_iff_signedKKTComplement I a f B

end FacchineiPang.Chapter05
