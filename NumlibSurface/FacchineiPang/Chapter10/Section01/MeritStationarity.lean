/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Recession.Cone
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.MeritMonotonicity
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.MeritStationarity

/-!
# Stationarity and correctness of the Fischer–Burmeister KKT merit
-/

open Bornology Complementarity.KKT Constrained ConvexAnalysis InnerProductSpace
  Numlib.Optimization Set

namespace FacchineiPang.Chapter10

variable {n e m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => EuclideanSpace ℝ (Fin e)
local notation "V" => EuclideanSpace ℝ (Fin m)

variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : Fin e → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

private theorem equality_residual_range (x : E)
    (hRank : (∀ b : Fin e → ℝ, ∃ v : E, ∀ j, fderiv ℝ (h j) x v = b j) ∨
      ∃ hA : Fin e → E →ᵃ[ℝ] ℝ, h = (fun j y ↦ hA j y) ∧ ∃ y, ∀ j, hA j y = 0) :
    ∃ v : E, ∀ j, fderiv ℝ (h j) x v = h j x := by
  rcases hRank with hrank | ⟨ha, rfl, hzero⟩
  · exact hrank (fun j ↦ h j x)
  · exact exists_fderiv_eq_equality_residual_of_affine ha x hzero

/-- **Theorem 10.1.10** of [facchinei2003finite]. A stationary merit point is
a KKT triple under semidefiniteness, positivity on the common null space,
and either equality rank or affine equality consistency. -/
theorem theorem_10_1_10 (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (x : E) (μ : M) (lam : V)
    (hstat : gradient (fischerBurmeisterMerit F h g) (triple x μ lam) = 0)
    (hpsd : ∀ v : E, 0 ≤ inner ℝ v (fderiv ℝ (fun y ↦ vectorLagrangian F h g y μ lam) x v))
    (hstrict : ∀ v : E, (∀ j, fderiv ℝ (h j) x v = 0) → (∀ i, fderiv ℝ (g i) x v = 0) →
      v ≠ 0 → 0 < inner ℝ v (fderiv ℝ (fun y ↦ vectorLagrangian F h g y μ lam) x v))
    (hRank : (∀ b : Fin e → ℝ, ∃ v : E, ∀ j, fderiv ℝ (h j) x v = b j) ∨
      ∃ hA : Fin e → E →ᵃ[ℝ] ℝ, h = (fun j y ↦ hA j y) ∧ ∃ y, ∀ j, hA j y = 0) :
    IsVIKKTPoint F h g x μ lam := by
  have hd : fderiv ℝ (fischerBurmeisterMerit F h g) (triple x μ lam) = 0 := by
    ext v
    rw [← inner_gradient_left, hstat, inner_zero_left, zero_apply]
  exact isVIKKTPoint_of_fischerBurmeisterMerit_stationary hF hh hg x μ lam hd hpsd hstrict
    (equality_residual_range x hRank)

private theorem contDiff_affine (a : E →ᵃ[ℝ] ℝ) :
    ContDiff ℝ 2 (fun y ↦ a y) := by
  let A := a.linear.toContinuousLinearMap
  have he : (fun y ↦ a y) = fun y ↦ A y + a 0 := by
    funext y
    simpa [A, vadd_eq_add] using a.map_vadd (0 : E) y
  rw [he]
  exact A.contDiff.add contDiff_const

private theorem map_add_smul_eq_of_fderiv_eq_zero (a : E →ᵃ[ℝ] ℝ) {x v : E}
    (hv : fderiv ℝ (fun y ↦ a y) x v = 0) (y : E) (t : ℝ) : a (y + t • v) = a y := by
  rw [(a.hasFDerivAt_of_finiteDimensional x).fderiv] at hv
  change a.linear v = 0 at hv
  rw [add_comm y, ← vadd_eq_add, a.map_vadd, map_smul, hv, smul_zero, zero_vadd]

/-- **Corollary 10.1.11** of [facchinei2003finite]. For a nonempty affine
constraint system, the stationary point solves the VI when the field
Jacobian is positive semidefinite and one of the three stated conditions
holds. -/
theorem corollary_10_1_11 (hF : ContDiff ℝ 1 F)
    (hA : Fin e → E →ᵃ[ℝ] ℝ) (gA : Fin m → E →ᵃ[ℝ] ℝ)
    (x : E) (μ : M) (lam : V)
    (hne : (feasible (fun j y ↦ hA j y) (fun i y ↦ gA i y)).Nonempty)
    (hstat : gradient (fischerBurmeisterMerit F (fun j y ↦ hA j y) (fun i y ↦ gA i y))
      (triple x μ lam) = 0)
    (hpsd : ∀ v : E, 0 ≤ inner ℝ v (fderiv ℝ F x v))
    (hcases : let K := feasible (fun j y ↦ hA j y) (fun i y ↦ gA i y)
      (∀ v ∈ linealitySpace K, v ≠ 0 → 0 < inner ℝ v (fderiv ℝ F x v)) ∨
        IsBounded K ∨ K ⊆ {v | ∀ i : Fin n, 0 ≤ v i}) :
    IsVariationalInequalitySolution F 0 0 (feasible (fun j y ↦ hA j y) (fun i y ↦ gA i y)) x := by
  let h := fun j (y : E) ↦ hA j y
  let g := fun i (y : E) ↦ gA i y
  let K := feasible h g
  obtain ⟨y, hy⟩ := hne
  have hQ : fderiv ℝ (fun z ↦ vectorLagrangian F h g z μ lam) x = fderiv ℝ F x := by
    have hgrad (a : E →ᵃ[ℝ] ℝ) (z : E) :
        gradient (fun y ↦ a y) z = gradient (fun y ↦ a y) x := by
      rw [gradient, gradient, (a.hasFDerivAt_of_finiteDimensional z).fderiv,
        (a.hasFDerivAt_of_finiteDimensional x).fderiv]
    have he : (fun z ↦ vectorLagrangian F h g z μ lam) =
        fun z ↦ F z + (∑ j, μ j • gradient (h j) x) + ∑ i, lam i • gradient (g i) x := by
      funext z
      simp only [vectorLagrangian, h, g, hgrad]
    rw [he, fderiv_add_const, fderiv_add_const]
  have hstrict (v : E) (hh : ∀ j, fderiv ℝ (h j) x v = 0) (hg : ∀ i, fderiv ℝ (g i) x v = 0)
      (hv : v ≠ 0) : 0 < inner ℝ v (fderiv ℝ F x v) := by
    have hshift (z : E) (hz : z ∈ K) (t : ℝ) : z + t • v ∈ K := by
      have he := mem_feasible.mp hz
      exact mem_feasible.mpr ⟨fun j ↦ (map_add_smul_eq_of_fderiv_eq_zero (hA j) (hh j) z t).trans
        (he.1 j), fun i ↦ (map_add_smul_eq_of_fderiv_eq_zero (gA i) (hg i) z t).trans_le (he.2 i)⟩
    have hl : v ∈ linealitySpace K := by
      rw [mem_linealitySpace, mem_recessionCone, mem_recessionCone]
      exact ⟨fun z hz t _ ↦ hshift z hz t,
        fun z hz t _ ↦ by simpa only [smul_neg, neg_smul] using hshift z hz (-t)⟩
    rcases hcases with h | hb | ho
    · exact h v hl hv
    · have hc := (mem_linealitySpace.mp hl).1
      rw [recessionCone_eq_zero_of_isBounded (show K.Nonempty from ⟨y, hy⟩) hb] at hc
      exact (hv (mem_singleton_iff.mp hc)).elim
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
        by_contra! h
        exact hv (by ext i; simpa using h i)
      have ht := ho (hshift y hy (-(y i + 1) / v i)) i
      change 0 ≤ y i + (-(y i + 1) / v i) * v i at ht
      rw [div_mul_cancel₀ _ hi] at ht
      linarith only [ht]
  have hk := theorem_10_1_10 (h := h) (g := g) hF (fun j ↦ contDiff_affine (hA j))
    (fun i ↦ contDiff_affine (gA i)) x μ lam hstat
    (by rwa [hQ]) (by rwa [hQ]) (Or.inr ⟨hA, rfl, y, (mem_feasible.mp hy).1⟩)
  refine hk.isVariationalInequalitySolution_of_affine (fun i ↦ ?_)
    (fun i ↦ (gA i).hasFDerivAt_of_finiteDimensional x |>.differentiableAt)
  simpa using (convexOn_id (𝕜 := ℝ) (convex_univ : Convex ℝ (univ : Set ℝ))).comp_affineMap (gA i)

/-- **Theorem 10.1.14** of [facchinei2003finite]. Strict copositivity is
required only in the directions selected by the multiplier stationarity
conditions. The affine case uses consistency of the equality system. -/
theorem theorem_10_1_14 (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (x : E) (μ : M) (lam : V) (hstat : IsNonnegMultiplierStationary F h g x μ lam)
    (hpsd : ∀ v : E, 0 ≤ inner ℝ v (fderiv ℝ (fun y ↦ vectorLagrangian F h g y μ lam) x v))
    (hstrict : ∀ v : E, (∀ j, fderiv ℝ (h j) x v = 0) →
      (∀ i, if lam i = 0 ∧ g i x ≤ 0 then 0 ≤ fderiv ℝ (g i) x v else fderiv ℝ (g i) x v = 0) →
      v ≠ 0 → 0 < inner ℝ v (fderiv ℝ (fun y ↦ vectorLagrangian F h g y μ lam) x v))
    (hRank : (∀ b : Fin e → ℝ, ∃ v : E, ∀ j, fderiv ℝ (h j) x v = b j) ∨
      ∃ hA : Fin e → E →ᵃ[ℝ] ℝ, h = (fun j y ↦ hA j y) ∧ ∃ y, ∀ j, hA j y = 0) :
    IsVIKKTPoint F h g x μ lam := by
  refine isVIKKTPoint_of_fischerBurmeisterMerit_nonnegMultiplierStationary hF hh hg x μ lam
    hstat hpsd ?_ (equality_residual_range x hRank)
  intro v he hi hv
  apply hstrict v he (fun i ↦ ?_) hv
  have hcase : (lam i = 0 ∧ fischerBurmeister (lam i) (-g i x) = 0) ↔
      (lam i = 0 ∧ g i x ≤ 0) := by
    simp only [fischerBurmeister_eq_zero_iff, and_congr_right_iff]
    intro hz
    simp [hz]
  simpa only [hcase] using hi i

/-- **Corollary 10.1.15** of [facchinei2003finite]. For a monotone field,
affine equalities, and convex inequalities, strict copositivity on the
stationarity cone makes the primal point solve the VI. -/
theorem corollary_10_1_15 (hF : ContDiff ℝ 1 F) (hmono : IsMonotoneOperatorOn F univ)
    (hA : Fin e → E →ᵃ[ℝ] ℝ) (hg : ∀ i, ContDiff ℝ 2 (g i)) (hconv : ∀ i, ConvexOn ℝ univ (g i))
    (x : E) (μ : M) (lam : V) (hconsistent : ∃ y : E, ∀ j, hA j y = 0)
    (hstat : IsNonnegMultiplierStationary F (fun j y ↦ hA j y) g x μ lam)
    (hstrict : ∀ v : E, (∀ j, fderiv ℝ (fun y ↦ hA j y) x v = 0) →
      (∀ i, if lam i = 0 ∧ g i x ≤ 0 then 0 ≤ fderiv ℝ (g i) x v else fderiv ℝ (g i) x v = 0) →
      v ≠ 0 →
      0 < inner ℝ v (fderiv ℝ (fun y ↦ vectorLagrangian F (fun j y ↦ hA j y) g y μ lam) x v)) :
    IsVariationalInequalitySolution F 0 0 (feasible (fun j y ↦ hA j y) g) x := by
  have hk := theorem_10_1_14 hF (fun j ↦ contDiff_affine (hA j)) hg x μ lam hstat
    (fderiv_vectorLagrangian_nonneg_of_monotone_affine_convex
      (hF.differentiable one_ne_zero) hmono hA hg hconv μ lam (fun i ↦ (hstat.2.2 i).1) x)
    hstrict (Or.inr ⟨hA, rfl, hconsistent⟩)
  exact hk.isVariationalInequalitySolution_of_affine hconv
    (fun i ↦ (hg i).differentiable (by norm_num) x)

end FacchineiPang.Chapter10
