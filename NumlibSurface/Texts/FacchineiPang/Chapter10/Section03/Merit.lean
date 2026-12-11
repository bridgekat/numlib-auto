/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Energy
import Numlib.Analysis.Variational.Inequality.Gap.DGap
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section02.Regularized

/-!
# The D-gap as an unconstrained merit function
-/

open Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter10

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- **Definition 10.3.1** of [facchinei2003finite]. The D-gap is the difference of
the regularized gaps at weights `a` and `b` in the same metric. -/
noncomputable abbrev definition_10_3_1 (K : Set E) (F : E → E) (a b : ℝ) (G : Mat) (x : E) : ℝ :=
  DGap.value K G.toEuclideanLin F a b x

/-- **Lemma 10.3.2** of [facchinei2003finite]. The squared weighted residual at
weight `b` gives a lower bound on the D-gap. -/
theorem lemma_10_3_2 {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    {G : Mat} (hG : G.PosDef) {a b : ℝ} (ha : 0 < a) (hab : a < b) (F : E → E) (x : E) :
    let yᵦ := DGap.point hne hcl hcv hG.isSymmetricCoercive_toEuclideanLin.isCoercive
      (ha.trans hab) F x
    (b - a) / 2 * energyNorm G.toEuclideanLin (x - yᵦ) ^ 2 ≤ definition_10_3_1 K F a b G x := by
  let hG' := hG.isSymmetricCoercive_toEuclideanLin
  exact by
    simpa only [hG'.energyNorm_sq, RCLike.re_to_real] using
      (DGap.value_bounds hne hcl hcv hG'.isCoercive hG'.isSymmetric ha (ha.trans hab) F x).1

/-- **Theorem 10.3.3** of [facchinei2003finite]. The D-gap is a nonnegative continuous
function whose zeros solve the VI. For a continuously differentiable field the
function is continuously differentiable and has the given gradient. -/
theorem theorem_10_3_3 {K : Set E} {F : E → E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hF : Continuous F) {G : Mat} (hG : G.PosDef)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let hG' := hG.isSymmetricCoercive_toEuclideanLin
    let yₐ := DGap.point hne hcl hcv hG'.isCoercive ha F
    let yᵦ := DGap.point hne hcl hcv hG'.isCoercive (ha.trans hab) F
    Continuous (definition_10_3_1 K F a b G) ∧
      (∀ x, 0 ≤ definition_10_3_1 K F a b G x) ∧
      (∀ x, definition_10_3_1 K F a b G x = 0 ↔ definition_1_1_1 K F x) ∧
      (ContDiff ℝ 1 F → ContDiff ℝ 1 (definition_10_3_1 K F a b G) ∧
        ∀ x, HasGradientAt (definition_10_3_1 K F a b G)
          ((fderiv ℝ F x).adjoint (yᵦ x - yₐ x) + a • G.toEuclideanLin (yₐ x - x) -
            b • G.toEuclideanLin (yᵦ x - x)) x) := by
  let hG' := hG.isSymmetricCoercive_toEuclideanLin
  have hb := ha.trans hab
  refine ⟨continuousOn_univ.mp
    (DGap.continuousOn_value hne hcl hcv hG'.isCoercive hG'.isSymmetric ha hb hF.continuousOn),
    DGap.value_nonneg hne hcl hcv hG'.isCoercive hG'.isSymmetric ha hab F,
    DGap.value_eq_zero_iff hne hcl hcv hG'.isCoercive hG'.isSymmetric ha hab F,
    fun hd => ⟨contDiffOn_univ.mp (DGap.contDiffOn_value hne hcl hcv hG'.isCoercive hG'.isSymmetric
      ha hb hd.contDiffOn), fun x => ?_⟩⟩
  exact DGap.hasGradientAt_value hne hcl hcv hG'.isCoercive hG'.isSymmetric ha hb
    ((hd.differentiable (by norm_num)) x).hasFDerivAt

end FacchineiPang.Chapter10
