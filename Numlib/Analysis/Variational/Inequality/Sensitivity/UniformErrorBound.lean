/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Lipschitz
import Numlib.Analysis.Calculus.PiecewiseAffine.OpenInverse
import Numlib.Analysis.Variational.Inequality.AffineKernel
import Numlib.Analysis.Variational.Inequality.AffineResidual
import Numlib.Analysis.Variational.Inequality.AffineUniqueSolvability

/-!
# Uniform affine VI error bounds

Projection converts an approximate solution into an exact solution at a
nearby shift. Conversely, a shift perturbs the natural residual by at
most its norm. These estimates identify uniform natural error bounds
with Lipschitz dependence of the solution fibers.
-/

open ConvexAnalysis Metric Set

namespace AffineVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
  {A : E →ₗ[ℝ] E}

local notation "Sol(" q ")" => Set.ofPred (fun x => IsVariationalInequalitySolution
  (fun y => q + A y) 0 0 K x)
local notation "Res(" q "," x ")" => variationalInequalityNaturalMap K (fun y => q + A y) x

/-- A single global natural residual bound at the specified solvable shift. -/
def HasGlobalNaturalErrorBound (K : Set E) (A : E →ₗ[ℝ] E) (q : E) : Prop :=
  ∃ c > (0 : ℝ), ∀ x,
    infDist x {y | IsVariationalInequalitySolution (fun z => q + A z) 0 0 K y} ≤
      c * ‖variationalInequalityNaturalMap K (fun y => q + A y) x‖

/-- A global natural residual bound with one constant for all solvable shifts. -/
def HasUniformNaturalErrorBound (K : Set E) (A : E →ₗ[ℝ] E) : Prop :=
  ∃ c > (0 : ℝ), ∀ q ∈ range K A, ∀ x,
    infDist x {y | IsVariationalInequalitySolution (fun z => q + A z) 0 0 K y} ≤
      c * ‖variationalInequalityNaturalMap K (fun y => q + A y) x‖

/-- A Lipschitzian pair has a uniform bound on the one-sided distance between solutions
at solvable shifts. The witness form is the inclusion in a closed-ball enlargement. -/
def IsLipschitzian (K : Set E) (A : E →ₗ[ℝ] E) : Prop :=
  ∃ c > (0 : ℝ), ∀ q ∈ range K A, ∀ p ∈ range K A, ∀ x,
    IsVariationalInequalitySolution (fun z => p + A z) 0 0 K x →
    ∃ y : E, IsVariationalInequalitySolution (fun z => q + A z) 0 0 K y ∧
      dist x y ≤ c * ‖p - q‖

variable [FiniteDimensional ℝ E]

/-- Subtracting the natural residual gives a solution of the affine VI with
shift changed by $Ar-r$. -/
theorem isSolution_sub_naturalResidual (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) (q x : E) :
    let r := Res(q, x)
    x - r ∈ Sol(q + A r - r) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let y := bestApprox K (x - (q + A x))
  let r := x - y
  have he : x - r = y := sub_sub_cancel _ _
  have harg : y - ((q + A r - r) + A y) = x - (q + A x) := by
    dsimp only [r]
    rw [map_sub]
    abel
  change x - r ∈ Sol(q + A r - r)
  rw [he]
  change IsVariationalInequalitySolution (fun z => (q + A r - r) + A z) 0 0 K y
  apply (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mpr
  simp only [variationalInequalityNaturalMap, harg, y, sub_self]

/-- A common natural residual bound is equivalent to uniform Lipschitz
dependence of the solution sets on solvable shifts. -/
theorem hasUniformNaturalErrorBound_iff_isLipschitzian
    (hcl : IsClosed K) (hK : Convex ℝ K) :
    HasUniformNaturalErrorBound K A ↔ IsLipschitzian K A := by
  let _ := FiniteDimensional.completeSpace ℝ E
  constructor
  · rintro ⟨c, hc, hb⟩
    refine ⟨c, hc, fun q hq p hp x hx => ?_⟩
    have hne : K.Nonempty := ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1⟩
    have hs : IsClosed (Sol(q)) := isClosed_setOf_isVariationalInequalitySolution_zero_zero hcl
      ((continuous_const.add A.continuous_of_finiteDimensional).continuousOn)
    obtain ⟨y, hy, hd⟩ := hs.exists_infDist_eq_dist hq x
    have hzero : Res(p, x) = 0 :=
      (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mp hx
    have he : (fun z => (q - p) + (p + A z)) = fun z => q + A z := by
      funext z
      abel
    have hr : ‖Res(q, x)‖ ≤ ‖p - q‖ := by
      have hh := norm_naturalMap_add_const_sub_le (q := q - p) (F := fun z => p + A z)
        (x := x) hK hcl hne
      simpa only [he, hzero, sub_zero, norm_sub_rev q p] using hh
    exact ⟨y, hy, hd ▸ (hb q hq x).trans (mul_le_mul_of_nonneg_left hr hc.le)⟩
  · rintro ⟨c, hc, hb⟩
    let L := A.toContinuousLinearMap
    refine ⟨1 + c * (1 + ‖L‖), by positivity, fun q hq x => ?_⟩
    let r := Res(q, x)
    let y := x - r
    let p := q + A r - r
    obtain ⟨u, hu⟩ := hq
    have hne : K.Nonempty := ⟨u, (isVariationalInequalitySolution_zero_zero_iff.mp hu).1⟩
    have hy : y ∈ Sol(p) := isSolution_sub_naturalResidual hne hcl hK q x
    obtain ⟨z, hz, hd⟩ := hb q ⟨u, hu⟩ p ⟨y, hy⟩ y hy
    have hshift : ‖p - q‖ ≤ (1 + ‖L‖) * ‖r‖ := by
      have he : p - q = L r - r := by dsimp only [p]; change q + L r - r - q = _; abel
      rw [he]
      have hbL := L.le_opNorm r
      linarith only [norm_sub_le (L r) r, hbL]
    have he : dist x y = ‖r‖ := by rw [dist_eq_norm]; exact congrArg norm (sub_sub_cancel _ _)
    calc
      infDist x (Sol(q)) ≤ dist x z := infDist_le_dist_of_mem hz
      _ ≤ dist x y + dist y z := dist_triangle _ _ _
      _ ≤ ‖r‖ + c * ((1 + ‖L‖) * ‖r‖) := by
        rw [he]
        exact add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_left hshift hc.le))
      _ = _ := by change _ = (1 + c * (1 + ‖L‖)) * ‖r‖; ring

/-- A Lipschitzian affine pair with a full solvability range has an open normal map. -/
theorem IsLipschitzian.isOpenMap_normalMap (hlip : IsLipschitzian K A)
    (hcl : IsClosed K) (hK : Convex ℝ K) (hf : range K A = univ) :
    IsOpenMap (variationalInequalityNormalMap K A) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let N := variationalInequalityNormalMap K A
  let L := A.toContinuousLinearMap
  have hR (q : E) : q ∈ range K A := hf ▸ mem_univ q
  obtain ⟨u, hu⟩ := hR 0
  have hne : K.Nonempty := ⟨u, (isVariationalInequalitySolution_zero_zero_iff.mp hu).1⟩
  obtain ⟨c, hc, hb⟩ := hlip
  let D := 1 + (1 + ‖L‖) * c
  have hD : 0 < D := by dsimp [D]; positivity
  intro U hU
  rw [Metric.isOpen_iff]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff.mp hU) z hz
  refine ⟨ε / D, div_pos hε hD, fun p hp => ?_⟩
  let x := bestApprox K z
  let q := -N z
  have hz₀ : variationalInequalityNormalMap K (fun y => q + A y) z = 0 := by
    rw [variationalInequalityNormalMap_add_const]
    change -N z + N z = 0
    exact neg_add_cancel _
  obtain ⟨hx, hz'⟩ := (variationalInequalityNormalMap_eq_zero_iff hne hcl hK).mp hz₀
  obtain ⟨y, hy, hxy⟩ := hb (-p) (hR _) q (hR _) x hx
  obtain ⟨v, hv, hzv⟩ := (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero
    hne hcl hK).mp hy
  have hvN : N v = p := by
    rw [variationalInequalityNormalMap_add_const] at hzv
    change -p + N v = 0 at hzv
    simpa only [neg_neg] using eq_neg_of_add_eq_zero_right hzv
  refine ⟨v, hball (mem_ball.mpr ?_), hvN⟩
  have hv' := ((variationalInequalityNormalMap_eq_zero_iff hne hcl hK).mp hzv).2
  have hvE : v = y - (-p + L y) := by
    change v = y - (-p + A y)
    simpa only [← hv] using hv'
  have hzE : z = x - (q + L x) := hz'
  have he : v - z = (y - x) - L (y - x) + (p - N z) := by
    calc
      _ = (y - (-p + L y)) - (x - (q + L x)) := congrArg₂ (· - ·) hvE hzE
      _ = _ := by rw [show q = -N z from rfl, map_sub]; abel
  have hxy' : ‖y - x‖ ≤ c * ‖p - N z‖ := by
    simpa only [dist_eq_norm, norm_sub_rev x y, q, neg_sub_neg] using hxy
  have hnorm : ‖v - z‖ ≤ D * ‖p - N z‖ := by
    rw [he]
    have hn := norm_add_le ((y - x) - L (y - x)) (p - N z)
    have hl := L.le_opNorm (y - x)
    have hm := norm_sub_le (y - x) (L (y - x))
    have hub := mul_le_mul_of_nonneg_left hxy' (by positivity : 0 ≤ 1 + ‖L‖)
    dsimp only [D]
    nlinarith only [hn, hl, hm, hub]
  rw [dist_eq_norm]
  have hr : ‖p - N z‖ < ε / D := by
    simpa only [dist_eq_norm] using mem_ball.mp hp
  exact hnorm.trans_lt (by linarith only [(lt_div_iff₀ hD).mp hr])

/-- An open normal map of a polyhedral affine pair makes its solution fibers
Lipschitz in the shift. -/
theorem isLipschitzian_of_isOpenMap_normalMap_polyhedral (hK : Polyhedral K) (hne : K.Nonempty)
    (ho : IsOpenMap (variationalInequalityNormalMap K A)) : IsLipschitzian K A := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let N := variationalInequalityNormalMap K A
  obtain ⟨L, hL, hbound⟩ :=
    ((isPiecewiseAffine_normalMap A hK hne).isOpenMap_iff_surjective_and_hasLipschitzFibers.mp ho).2
  refine ⟨L, hL, fun q _ p _ x hx => ?_⟩
  obtain ⟨z, he, hz⟩ :=
    (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero hne hK.isClosed hK.convex).mp hx
  have hzN : N z = -p := by
    rw [variationalInequalityNormalMap_add_const] at hz
    exact eq_neg_of_add_eq_zero_right hz
  obtain ⟨z', hz', hdist⟩ := hbound z (-q)
  change N z' = -q at hz'
  change dist z z' ≤ L * dist (N z) (-q) at hdist
  have hzq : variationalInequalityNormalMap K (fun y => q + A y) z' = 0 := by
    rw [variationalInequalityNormalMap_add_const]
    change q + N z' = 0
    rw [hz', add_neg_cancel]
  have hy := ((variationalInequalityNormalMap_eq_zero_iff hne hK.isClosed hK.convex).mp hzq).1
  refine ⟨bestApprox K z', hy, ?_⟩
  rw [he]
  refine ((lipschitzWith_bestApprox hne hK.isClosed hK.convex).dist_le_mul z z').trans ?_
  change 1 * dist z z' ≤ _
  rw [one_mul]
  simpa only [hzN, dist_eq_norm, neg_sub_neg, norm_sub_rev q p] using hdist

/-- Global unique solvability of a polyhedral affine VI makes the pair Lipschitzian. -/
theorem isLipschitzian_of_globally_unique_polyhedral (hK : Polyhedral K)
    (hu : ∀ q : E, ∃! x, x ∈ Sol(q)) : IsLipschitzian K A := by
  obtain ⟨x, hx, -⟩ := hu 0
  have hx' : IsVariationalInequalitySolution (fun y => (0 : E) + A y) 0 0 K x := hx
  have hne : K.Nonempty := ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx').1⟩
  obtain ⟨g, hg, hgs⟩ := exists_isPiecewiseAffine_solutionMap A hne hK hu
  obtain ⟨c, hc⟩ := hg.exists_lipschitzWith
  refine ⟨c + 1, by positivity, fun q _ p _ z hz => ?_⟩
  have he : z = g p := (hu p).unique hz (hgs p)
  refine ⟨g q, hgs q, ?_⟩
  rw [he]
  exact (hc.dist_le_mul p q).trans (by
    rw [dist_eq_norm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith)

end AffineVI
