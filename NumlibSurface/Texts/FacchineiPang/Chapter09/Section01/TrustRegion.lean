/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Basic
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section04.DirectionalTrustRegion

/-!
# Fischer–Burmeister trust-region method

Source: [facchinei2003finite], Volume II, §9.1.7, pp. 840–841.
-/

open Complementarity Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Algorithm 9.1.35 applies the Chapter 8 trust-region update on the whole Euclidean
space using the merit derivative and the Gram operator of each selected model. -/
def algorithm_9_1_35 (F : E → E) (T : E → Set (E →L[ℝ] E)) (γ₁ γ₂ Δmin ρ : ℝ)
    (H : ℕ → E →L[ℝ] E) (x d : ℕ → E) (Δ : ℕ → ℝ) : Prop :=
  (∀ k, H k ∈ T (x k)) ∧
    Chapter08.TrustRegionRun (fischerBurmeisterMerit F)
      (fun z v ↦ fderiv ℝ (fischerBurmeisterMerit F) z v) univ γ₁ γ₂ Δmin ρ
      (fun k ↦ (H k).adjoint * H k) x d Δ

end FacchineiPang.Chapter09
