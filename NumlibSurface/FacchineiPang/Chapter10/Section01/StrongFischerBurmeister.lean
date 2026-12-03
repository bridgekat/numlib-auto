/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.StrongFischerBurmeister

/-!
# The strong Fischer–Burmeister KKT approximation
-/

open Complementarity.KKT Filter Set Topology

namespace FacchineiPang.Chapter10

variable {n e m : ℕ}
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : Fin e → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

local notation "X" => EuclideanSpace ℝ ((Fin n ⊕ Fin e) ⊕ Fin m)

/-- **Proposition 10.1.1** of [facchinei2003finite], quadratic model.
The Lipschitz hypotheses are expressed directly on the derivatives of the
smooth KKT fields in a neighborhood of the base point. -/
theorem proposition_10_1_1_strong (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) (z : X)
    (hFree : ∃ K : NNReal, ∃ S ∈ 𝓝 z, LipschitzOnWith K (fderiv ℝ (freeField F h g)) S)
    (hSlack : ∃ K : NNReal, ∃ S ∈ 𝓝 z, LipschitzOnWith K (fderiv ℝ (slackField (e := Fin e) g)) S) :
    Newton.StrongApproximationAt (fischerBurmeisterResidual F h g)
      (fun x => (fun A : X →L[ℝ] X => (A : X → X)) '' fischerBurmeisterModels
        (freeField F h g) (slackField g) x) z :=
  strongApproximationAt_fischerBurmeisterModels (contDiff_freeField hF hh hg)
    (contDiff_slackField fun i => (hg i).of_le (by norm_num)) z hFree hSlack

end FacchineiPang.Chapter10
