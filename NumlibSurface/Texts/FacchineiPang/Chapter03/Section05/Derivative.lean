/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.Derivative

/-!
# Jacobian criteria on open rectangles

For scalar blocks the derivative pairings are ordinary signed products.
Continuity of the derivative is unnecessary for the two conclusions below.
-/

open Set

namespace FacchineiPang.Chapter03

variable {n : ℕ}

local notation "Profile" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 3.5.9(c)** of [facchinei2003finite]. The Jacobian of a P₀
function is P₀ at each point of its open domain, in the coordinate sign
characterization of P₀ matrices. -/
theorem proposition_3_5_9_c {K : Set Profile} {F : Profile → Profile}
    (hK : IsOpen K) (hF : DifferentiableOn ℝ F K) (hP : ProductVI.IsPZeroOn F K)
    {x : Profile} (hx : x ∈ K) (v : Profile) (hv : v ≠ 0) :
    ∃ i, v i ≠ 0 ∧ 0 ≤ v i * (fderiv ℝ F x v) i := by
  have hD := (hF.differentiableAt (hK.mem_nhds hx)).hasFDerivAt
  have hP' := hP.hasFDerivAt hK hx hD
  obtain ⟨i, hi, hp⟩ := hP' (mem_univ v) (mem_univ 0) hv
  refine ⟨i, by simpa using hi, ?_⟩
  simpa [ProductVI.blockPairing, Real.inner_apply, mul_comm] using hp

/-- **Proposition 3.5.9(d)** of [facchinei2003finite]. One positive
constant gives a coordinate lower bound for every Jacobian on the domain. -/
theorem proposition_3_5_9_d {K : Set Profile} {F : Profile → Profile}
    (hK : IsOpen K) (hF : DifferentiableOn ℝ F K) (hP : ProductVI.IsUniformlyPOn F K) :
    ∃ c > (0 : ℝ), ∀ x ∈ K, ∀ v : Profile,
      ∃ i, c * ‖v‖ ^ 2 ≤ v i * (fderiv ℝ F x v) i := by
  obtain ⟨c, hc, hb⟩ := hP.hasFDerivAt hK
  refine ⟨c, hc, fun x hx v => ?_⟩
  obtain ⟨i, hi⟩ := hb hx (hF.differentiableAt (hK.mem_nhds hx)).hasFDerivAt v
  exact ⟨i, by simpa [Real.inner_apply, mul_comm] using hi⟩

end FacchineiPang.Chapter03
