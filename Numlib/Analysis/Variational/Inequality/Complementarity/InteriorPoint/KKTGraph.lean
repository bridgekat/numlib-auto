/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.EquiMonotone
import Numlib.Analysis.Variational.Inequality.Gap.Linearized
import Numlib.Analysis.InnerProductSpace.Monotonicity
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Co-monotonicity of the KKT graph
-/

open Set
open scoped RealInnerProductSpace Gradient

namespace Complementarity.InteriorPoint

variable {ι X U : Type*} [Fintype ι]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × X × U
local notation "W" => WithLp 2 (V × WithLp 2 (X × U))

/-- The Lagrangian stationarity field of a variational inequality. -/
noncomputable def lagrangianField (F : X → X) (g : ι → X → ℝ) (A : X →ₗ[ℝ] U)
    (lambda : V) (x : X) (μ : U) : X :=
  F x + (∑ i, lambda i • ∇ (g i) x) + A.adjoint μ

/-- The implicit KKT field has a slack equation, a stationarity equation,
and an affine equality equation. -/
noncomputable def kktField (F : X → X) (g : ι → X → ℝ) (A : X →ₗ[ℝ] U) (b : U)
    (p : E) : W :=
  WithLp.toLp 2
    (p.2.1 + WithLp.toLp 2 (fun i => g i p.2.2.1),
      WithLp.toLp 2 (lagrangianField F g A p.1 p.2.2.1 p.2.2.2, A p.2.2.1 + b))

private theorem inner_gradient_difference_bound
    (g : ι → X → ℝ) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hd : ∀ i, Differentiable ℝ (g i)) {lambda lambdap : V}
    (hlambda : lambda ∈ nonnegOrthant ι) (hlambdap : lambdap ∈ nonnegOrthant ι) (x x' : X) :
    ⟪(WithLp.toLp 2 (fun i => g i x - g i x') : V), lambda - lambdap⟫ ≤
      ⟪(∑ i, lambda i • ∇ (g i) x) - (∑ i, lambdap i • ∇ (g i) x'), x - x'⟫ := by
  simp only [PiLp.inner_apply, PiLp.sub_apply, Real.inner_apply, inner_sub_left, sum_inner,
    real_inner_smul_left, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hp := LinearizedGap.affine_le_of_convexOn (hg i) (mem_univ x) (mem_univ x')
    ((hd i x).hasFDerivAt)
  have hq := LinearizedGap.affine_le_of_convexOn (hg i) (mem_univ x') (mem_univ x)
    ((hd i x').hasFDerivAt)
  rw [← inner_gradient_left, ← neg_sub x x', inner_neg_right] at hp
  rw [← inner_gradient_left] at hq
  have hp' : g i x - g i x' ≤ ⟪∇ (g i) x, x - x'⟫ := by linarith only [hp]
  have hq' : ⟪∇ (g i) x', x - x'⟫ ≤ g i x - g i x' := by linarith only [hq]
  nlinarith only [mul_le_mul_of_nonneg_left hp' (hlambda i),
    mul_le_mul_of_nonneg_left hq' (hlambdap i)]

/-- Monotonicity of the field and convexity of the inequalities imply
co-monotonicity of the KKT map on nonnegative multiplier and slack pairs. -/
theorem isCoMonotoneOn_kktField {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (hF : IsMonotoneOperatorOn F univ)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hd : ∀ i, Differentiable ℝ (g i)) :
    IsCoMonotoneOn (kktField F g A b) (nonnegPairs ι) := by
  let h (p : E) : W := WithLp.toLp 2 (p.1, WithLp.toLp 2 (-p.2.2.1, p.2.2.2))
  have hh : Continuous h := by unfold h; fun_prop
  refine ⟨h, 0, hh.continuousOn, continuous_const, fun _ => rfl, ?_⟩
  intro p hp q hq
  let x := p.2.2.1
  let y := q.2.2.1
  let u := p.2.2.2
  let v := q.2.2.2
  let gp : V := WithLp.toLp 2 (fun i => g i x)
  let gq : V := WithLp.toLp 2 (fun i => g i y)
  let sp := ∑ i, p.1 i • ∇ (g i) x
  let sq := ∑ i, q.1 i • ∇ (g i) y
  have hmon : 0 ≤ ⟪F x - F y, x - y⟫ := (isMonotoneOperatorOn_iff.mp hF) (mem_univ x) (mem_univ y)
  have hgrad : ⟪gp - gq, p.1 - q.1⟫ ≤ ⟪sp - sq, x - y⟫ :=
    inner_gradient_difference_bound g hg hd hp.1 hq.1 x y
  change ⟪p.2.1 + gp - (q.2.1 + gq), p.1 - q.1⟫ +
    (⟪F x + sp + A.adjoint u - (F y + sq + A.adjoint v), -x - -y⟫ +
      ⟪A x + b - (A y + b), u - v⟫) + 0 ≤ ⟪p.1 - q.1, p.2.1 - q.2.1⟫
  have hw : p.2.1 + gp - (q.2.1 + gq) = (p.2.1 - q.2.1) + (gp - gq) := by abel
  have hs : F x + sp + A.adjoint u - (F y + sq + A.adjoint v) =
      (F x - F y) + (sp - sq) + A.adjoint (u - v) := by rw [map_sub]; abel
  have he : A x + b - (A y + b) = A (x - y) := by rw [map_sub]; abel
  have hx : -x - -y = -(x - y) := by abel
  rw [hw, hs, he, hx, inner_neg_right, inner_add_left, inner_add_left, inner_add_left,
    LinearMap.adjoint_inner_left, real_inner_comm (A (x - y)) (u - v),
    real_inner_comm (p.1 - q.1) (p.2.1 - q.2.1)]
  linarith only [hmon, hgrad]

private theorem inner_gradient_sub_nonneg {f : X → ℝ} (hc : ConvexOn ℝ univ f)
    (hd : Differentiable ℝ f) (x y : X) : 0 ≤ ⟪∇ f x - ∇ f y, x - y⟫ := by
  have hx := LinearizedGap.affine_le_of_convexOn hc (mem_univ x) (mem_univ y) (hd x).hasFDerivAt
  have hy := LinearizedGap.affine_le_of_convexOn hc (mem_univ y) (mem_univ x) (hd y).hasFDerivAt
  rw [← inner_gradient_left, ← neg_sub x y, inner_neg_right] at hx
  rw [← inner_gradient_left] at hy
  rw [inner_sub_left]
  linarith only [hx, hy]

private theorem inner_gradient_sub_pos {f : X → ℝ} (hc : StrictConvexOn ℝ univ f)
    (hd : Differentiable ℝ f) {x y : X} (hne : x ≠ y) :
    0 < ⟪∇ f x - ∇ f y, x - y⟫ := by
  let m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm : m - x = (1 / 2 : ℝ) • (y - x) := by dsimp [m]; module
  have hs : f m < (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f y :=
    hc.2 (mem_univ x) (mem_univ y) hne (by norm_num) (by norm_num) (by norm_num)
  have hx := LinearizedGap.affine_le_of_convexOn hc.convexOn (mem_univ x) (mem_univ m)
    (hd x).hasFDerivAt
  have hy := LinearizedGap.affine_le_of_convexOn hc.convexOn (mem_univ y) (mem_univ x)
    (hd y).hasFDerivAt
  rw [← inner_gradient_left, hm, real_inner_smul_right, ← neg_sub x y, inner_neg_right] at hx
  rw [← inner_gradient_left] at hy
  rw [inner_sub_left]
  simp only [smul_eq_mul] at hs
  linarith only [hx, hy, hs]

/-- Strict monotonicity of the primal field or strict convexity of one
inequality gives injectivity in the free block of the KKT map when all
inequality multipliers are positive and the equality adjoint is injective. -/
theorem isFreeBlockInjectiveOn_kktField {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (hF : IsMonotoneOperatorOn F univ)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hd : ∀ i, Differentiable ℝ (g i))
    (hstrict : IsStrictlyMonotoneOn F univ ∨ ∃ i, StrictConvexOn ℝ univ (g i))
    (hA : Function.Injective A.adjoint) :
    IsFreeBlockInjectiveOn (kktField F g A b) (positivePairs ι) := by
  intro p hp r s he
  let x := r.1
  let y := s.1
  let T (z : X) := ∑ i, p.1 i • ∇ (g i) z
  have hp0 (i : ι) : 0 < p.1 i := mem_interior_nonnegOrthant_iff.mp hp.1 i
  have hEq : A x + b = A y + b :=
    congrArg (fun w : W => (WithLp.ofLp (WithLp.ofLp w).2).2) he
  have hAx : A (x - y) = 0 := by rw [map_sub, add_right_cancel hEq, sub_self]
  have hstat : F x + T x + A.adjoint r.2 = F y + T y + A.adjoint s.2 :=
    congrArg (fun w : W => (WithLp.ofLp (WithLp.ofLp w).2).1) he
  have hstat0 : (F x - F y) + (T x - T y) + A.adjoint (r.2 - s.2) = 0 := by
    rw [map_sub, ← sub_eq_zero.mpr hstat]
    abel
  have hpair := congrArg (fun z : X => ⟪z, x - y⟫) hstat0
  rw [inner_add_left, inner_add_left, LinearMap.adjoint_inner_left, hAx,
    inner_zero_right, add_zero, inner_zero_left] at hpair
  have hTs : ⟪T x - T y, x - y⟫ = ∑ i, p.1 i * ⟪∇ (g i) x - ∇ (g i) y, x - y⟫ := by
    simp only [T, inner_sub_left, sum_inner, real_inner_smul_left, ← Finset.sum_sub_distrib,
      mul_sub]
  have hrow (i : ι) : 0 ≤ p.1 i * ⟪∇ (g i) x - ∇ (g i) y, x - y⟫ :=
    mul_nonneg (hp0 i).le (inner_gradient_sub_nonneg (hg i) (hd i) x y)
  have hxy : x = y := by
    by_contra hne
    rcases hstrict with hs | ⟨i, hi⟩
    · have hpos : 0 < ⟪F x - F y, x - y⟫ := hs (mem_univ x) (mem_univ y) hne
      have hn : 0 ≤ ⟪T x - T y, x - y⟫ := hTs ▸ Finset.sum_nonneg fun j _ => hrow j
      linarith only [hpair, hpos, hn]
    · have hpos : 0 < p.1 i * ⟪∇ (g i) x - ∇ (g i) y, x - y⟫ :=
        mul_pos (hp0 i) (inner_gradient_sub_pos hi (hd i) hne)
      have hh := Finset.sum_pos' (s := Finset.univ) (fun j _ => hrow j)
        ⟨i, Finset.mem_univ i, hpos⟩
      rw [← hTs] at hh
      have hn : 0 ≤ ⟪F x - F y, x - y⟫ := (isMonotoneOperatorOn_iff.mp hF) (mem_univ x) (mem_univ y)
      linarith only [hpair, hh, hn]
  rw [hxy] at hstat
  exact Prod.ext hxy (hA (add_left_cancel hstat))

end Complementarity.InteriorPoint
