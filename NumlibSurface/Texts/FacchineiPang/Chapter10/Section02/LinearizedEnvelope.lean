/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.LinearizedEnvelope
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section02.Linearized

/-!
# The directional derivative of the linearized gap and its consequences
-/

open Constrained LinearizedGap RegularizedGap Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter10

variable {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x y : EuclideanSpace ℝ (Fin n)} {c : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "K" => feasible (Fin.elim0 : Fin 0 → E → ℝ) g
local notation "A" => (c • G.toEuclideanLin)

/-- **Theorem 10.2.13** of [facchinei2003finite], in its multiplier form.
The right directional derivative subtracts the maximum weighted variation
of the linearized constraints from the fixed-maximizer objective variation.
The multiplier maximization is the program (10.2.14) in the source. -/
theorem theorem_10_2_13 (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hF : ContDiffOn ℝ 1 F Ω) (hg : ∀ i, ContDiffOn ℝ 2 (g i) Ω)
    (hconv : ∀ i, ConvexOn ℝ Ω (g i)) {s : E} (hs : s ∈ Ω) (hslater : ∀ i, g i s < 0)
    (hc : 0 < c) (hG : G.PosDef) {hne : (linearizedFeasible g x).Nonempty}
    (hy : y = maximizer hne (isClosed_linearizedFeasible g x) (convex_linearizedFeasible g x)
      (isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc) F x) :
    HasMultiplierDerivative g A F x y :=
  hasMultiplierDerivative_of_slater hΩ hx hF hg hconv hs hslater
    ⟨isSymmetric_smul hG.isSymmetricCoercive_toEuclideanLin.1 c,
      isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc⟩ hy

/-- **Corollary 10.2.14** of [facchinei2003finite]. A unique multiplier gives
the two-sided Gâteaux derivative. -/
theorem corollary_10_2_14 (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hF : ContDiffOn ℝ 1 F Ω) (hg : ∀ i, ContDiffOn ℝ 2 (g i) Ω)
    (hconv : ∀ i, ConvexOn ℝ Ω (g i)) {s : E} (hs : s ∈ Ω) (hslater : ∀ i, g i s < 0)
    (hc : 0 < c) (hG : G.PosDef) {hne : (linearizedFeasible g x).Nonempty}
    (hy : y = maximizer hne (isClosed_linearizedFeasible g x) (convex_linearizedFeasible g x)
      (isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc) F x)
    {l : Fin m → ℝ} (hl : ∀ a ∈ multiplierSet g A F x y, a = l) :
    ∃ D : E →L[ℝ] ℝ, ∀ d,
      HasLineDerivAt ℝ (LinearizedGap.value g A F) (D d) x d :=
  ⟨lagrangianVariation g A F x y l,
    (theorem_10_2_13 hΩ hx hF hg hconv hs hslater hc hG hy).hasLineDerivAt_of_unique hl⟩

/-- **Lemma 10.2.15** of [facchinei2003finite]. The descent inequality holds
for every multiplier. The positive part retains only violated constraints. -/
theorem lemma_10_2_15 (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hF : ContDiffOn ℝ 1 F Ω) (hg : ∀ i, ContDiffOn ℝ 2 (g i) Ω)
    (hconv : ∀ i, ConvexOn ℝ Ω (g i)) {s : E} (hs : s ∈ Ω) (hslater : ∀ i, g i s < 0)
    (hc : 0 < c) (hG : G.PosDef) {hne : (linearizedFeasible g x).Nonempty}
    (hy : y = maximizer hne (isClosed_linearizedFeasible g x) (convex_linearizedFeasible g x)
      (isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc) F x) :
    let d := y - x
    ∃ v, HasRightLineDerivAt (LinearizedGap.value g A F) v x d ∧
      ∀ l ∈ multiplierSet g A F x y,
        v ≤ -inner ℝ (fderiv ℝ F x d) d + ∑ i, l i * max (g i x) 0 -
          ∑ i, l i * constraintVariation g x y i d :=
  (theorem_10_2_13 hΩ hx hF hg hconv hs hslater hc hG hy).exists_descent_bound

/-- **Theorem 10.2.16** of [facchinei2003finite]. Stationarity uses tangent
displacements. The proof uses Slater to obtain tangency of the displacement
to the linearized maximizer, which can lie outside the original feasible set. -/
theorem theorem_10_2_16 (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hxK : x ∈ K)
    (hF : ContDiffOn ℝ 1 F Ω) (hg : ∀ i, ContDiffOn ℝ 2 (g i) Ω)
    (hconv : ∀ i, ConvexOn ℝ Ω (g i)) {s : E} (hs : s ∈ Ω) (hslater : ∀ i, g i s < 0)
    (hc : 0 < c) (hG : G.PosDef) {hne : (linearizedFeasible g x).Nonempty}
    (hy : y = maximizer hne (isClosed_linearizedFeasible g x) (convex_linearizedFeasible g x)
      (isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc) F x)
    (hstat : ∀ d ∈ posTangentConeAt K x, ∀ v,
      HasRightLineDerivAt (LinearizedGap.value g A F) v x d → 0 ≤ v)
    {l : Fin m → ℝ} (hl : l ∈ multiplierSet g A F x y)
    (hcop : ∀ d ∈ posTangentConeAt K x, inner ℝ (F x) d ≤ 0 → d ≠ 0 →
      0 < inner ℝ (fderiv ℝ F x d) d + ∑ i, l i * constraintVariation g x (x + d) i d) :
    definition_1_1_1 K F x :=
  isSolution_of_stationary_of_strictlyCopositive hΩ hKΩ
    (fun i => (hg i).differentiableOn (by norm_num)) hconv hs hslater
    ⟨isSymmetric_smul hG.isSymmetricCoercive_toEuclideanLin.1 c,
      isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc⟩ hxK hne hy
    (theorem_10_2_13 hΩ (hKΩ hxK) hF hg hconv hs hslater hc hG hy) hstat hl hcop

end FacchineiPang.Chapter10
