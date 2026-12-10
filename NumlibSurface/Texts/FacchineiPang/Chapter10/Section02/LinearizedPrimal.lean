/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.LinearizedPrimalDerivative
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section02.LinearizedEnvelope

/-!
# The directional primal linear program for the linearized gap
-/

open LinearizedGap RegularizedGap Set

namespace FacchineiPang.Chapter10

variable {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x y : EuclideanSpace ℝ (Fin n)} {c : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "A" => (c • G.toEuclideanLin)

/-- **Theorem 10.2.13** of [facchinei2003finite], primal form. The directional
linear program (10.2.15) attains its minimum, and subtracting that minimum
from the fixed-maximizer objective variation yields the right derivative. -/
theorem theorem_10_2_13_primal (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hF : ContDiffOn ℝ 1 F Ω) (hg : ∀ i, ContDiffOn ℝ 2 (g i) Ω)
    (hconv : ∀ i, ConvexOn ℝ Ω (g i)) {s : E} (hs : s ∈ Ω) (hslater : ∀ i, g i s < 0)
    (hc : 0 < c) (hG : G.PosDef) {hne : (linearizedFeasible g x).Nonempty}
    (hy : y = maximizer hne (isClosed_linearizedFeasible g x) (convex_linearizedFeasible g x)
      (isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc) F x) (d : E) :
    ∃ v ∈ directionalPrimalFeasible g x y d,
      IsMinOn (inner ℝ (F x + A (y - x))) (directionalPrimalFeasible g x y d) v ∧
      HasRightLineDerivAt (LinearizedGap.value g A F)
        (baseVariation A F x y d - inner ℝ (F x + A (y - x)) v) x d := by
  have h := theorem_10_2_13 hΩ hx hF hg hconv hs hslater hc hG hy
  refine h.exists_primal_minimizer (s := s) (fun i => ?_) d
  have hdiff := ((hg i).differentiableOn (by norm_num) x hx).differentiableAt (hΩ.mem_nhds hx)
  exact (affine_le_of_convexOn (hconv i) hx hs hdiff.hasFDerivAt).trans_lt (hslater i)

end FacchineiPang.Chapter10
