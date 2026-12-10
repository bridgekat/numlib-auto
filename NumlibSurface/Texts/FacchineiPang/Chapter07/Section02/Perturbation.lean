/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Topology.BilipschitzPerturbation

/-!
# Perturbations of Newton models

Lipschitz perturbations preserve well-conditioned local model inverses on
explicit balls.
-/

open Set Metric
open scoped NNReal

namespace FacchineiPang.Chapter07

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Lemma 7.2.12** of [facchinei2003finite]. A small Lipschitz perturbation remains
bi-Lipschitz onto its image, with inverse modulus $L/(1-LL')$. The image contains the
stated ball about the perturbed center. -/
theorem lemma_7_2_12 {A B : E → E} {U : Set E} {a : E} {δ : ℝ} {K L L' : ℝ≥0}
    (hA : LipschitzOnWith K A U) (hL : 0 < L) (hInv : AntilipschitzWith L (fun x : U ↦ A x))
    (hP : LipschitzOnWith L' (fun x ↦ B x - A x) U) (hsmall : L * L' < 1)
    (hδ : 0 < δ) (hU : closedBall a δ ⊆ U)
    (hImage : closedBall (A a) (δ / (L : ℝ)) ⊆ A '' U) :
    LipschitzOnWith (K + L') B U ∧
      AntilipschitzWith ⟨(L : ℝ) / (1 - (L : ℝ) * (L' : ℝ)),
        div_nonneg L.2 (sub_nonneg.mpr (show (L : ℝ) * (L' : ℝ) < 1 from hsmall).le)⟩
        (fun x : U ↦ B x) ∧
      ball (B a) ((1 - (L : ℝ) * (L' : ℝ)) * δ / (L : ℝ)) ⊆ B '' U :=
  bilipschitz_perturbation hA hL hInv hP hsmall hδ hU hImage

end FacchineiPang.Chapter07
