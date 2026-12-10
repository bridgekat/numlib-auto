/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.LipschitzFields
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section01.StrongFischerBurmeister

/-!
# Strong approximation from Lipschitz KKT Hessians
-/

open Complementarity.KKT Topology
open scoped NNReal

namespace FacchineiPang.Chapter10

variable {n e m : ℕ}
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : Fin e → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

local notation "X" => EuclideanSpace ℝ ((Fin n ⊕ Fin e) ⊕ Fin m)

/-- **Proposition 10.1.1** of [facchinei2003finite], strong approximation.
The full Fischer–Burmeister model has a uniform quadratic remainder if the
field Jacobian and constraint Hessians are locally Lipschitz at the primal point. -/
theorem proposition_10_1_1_strong_of_hessians (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) (z : X)
    (hJF : ∃ K : ℝ≥0, ∃ S ∈ 𝓝 (primalPoint z), LipschitzOnWith K (fderiv ℝ F) S)
    (hHh : ∀ j, ∃ K : ℝ≥0, ∃ S ∈ 𝓝 (primalPoint z),
      LipschitzOnWith K (fderiv ℝ (fderiv ℝ (h j))) S)
    (hHg : ∀ i, ∃ K : ℝ≥0, ∃ S ∈ 𝓝 (primalPoint z),
      LipschitzOnWith K (fderiv ℝ (fderiv ℝ (g i))) S) :
    Newton.StrongApproximationAt (fischerBurmeisterResidual F h g)
      (fun x => (fun A : X →L[ℝ] X => (A : X → X)) '' fischerBurmeisterModels
        (freeField F h g) (slackField g) x) z :=
  proposition_10_1_1_strong hF hh hg z
    (exists_local_lipschitz_fderiv_freeField_of_hessians hF hh hg z hJF hHh hHg)
    (exists_local_lipschitz_fderiv_slackField hg z)

end FacchineiPang.Chapter10
