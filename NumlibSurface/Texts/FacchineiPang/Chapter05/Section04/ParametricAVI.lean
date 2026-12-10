/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ParametricAVI

/-!
# Directional affine variational inequalities
-/

open Constrained Filter Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {n m : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)

/-- The core of **Proposition 5.4.8** of [facchinei2003finite]. The limiting
parameter is the base parameter. A limit of normalized solutions satisfies
the directional AVI at an optimal directional multiplier. -/
theorem proposition_5_4_8 {g : ι → E × P → ℝ} {F : E × P → E} {x v : E} {p₀ dp : P}
    {xSeq : ℕ → E} {pSeq : ℕ → P}
    (hp : Tendsto pSeq atTop (𝓝 p₀)) (hx : Tendsto xSeq atTop (𝓝 x))
    (hdp : Tendsto (fun k => ‖pSeq k - p₀‖⁻¹ • (pSeq k - p₀)) atTop (𝓝 dp))
    (hdx : Tendsto (fun k => ‖pSeq k - p₀‖⁻¹ • (xSeq k - x)) atTop (𝓝 v))
    (hsol : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0
      {y | ∀ i, g i (y, p₀) ≤ 0} x)
    (hsolSeq : ∀ k, IsVariationalInequalitySolution (fun y => F (y, pSeq k)) 0 0
      {y | ∀ i, g i (y, pSeq k) ≤ 0} (xSeq k))
    (hF : ContDiffAt ℝ 1 F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hMFCQ : ∃ d : E, ∀ i, g i (x, p₀) = 0 → ⟪partialGradient (g i) (x, p₀), d⟫ < 0) :
    let I := {i | g i (x, p₀) = 0}
    let a := fun i => partialGradient (g i) (x, p₀)
    let b := fun i => fderiv ℝ (g i) (x, p₀) (0, dp)
    ∃ ell ∈ directionalCriticalMultipliers I a b (F (x, p₀)),
      let L := fderiv ℝ (fun p => F p + ∑ i, ell i • partialGradient (g i) p) (x, p₀)
      IsVariationalInequalitySolution (fun z => L (z, dp)) 0 0
        (directionalCriticalPrimalSet I a b (F (x, p₀))) v :=
  exists_directional_avi_of_tendsto_parametric_solutions (q := fun k => (xSeq k, pSeq k))
    (s := fun k => ‖pSeq k - p₀‖⁻¹) (hx.prodMk_nhds hp)
    (Eventually.of_forall fun _ => inv_nonneg.mpr (norm_nonneg _))
    (hdx.prodMk_nhds hdp) hsol (Eventually.of_forall hsolSeq) (hF.differentiableAt one_ne_zero)
    hg hMFCQ

end FacchineiPang.Chapter05
