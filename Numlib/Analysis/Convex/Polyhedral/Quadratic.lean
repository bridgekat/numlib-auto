/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Positive
import Numlib.Analysis.Convex.Polyhedral.Calculus

/-!
# Convex quadratic attainment on polyhedra

A bounded-below sum of a squared norm of a linear image and a linear functional attains
a minimum on a nonempty polyhedron. This gives the convex case of the Frank–Wolfe
attainment theorem. The polyhedral image that records the squared-norm argument and the
linear functional has bounded sublevels: one defining row bounds the linear coordinate
below by an affine function of the squared-norm argument.
-/

open Metric Set

namespace ConvexAnalysis

/-- Let $C$ be a nonempty polyhedron in a finite-dimensional real vector space, let
$A$ be a linear map into a finite-dimensional real normed space, and let $\ell$ be a
linear functional. If $\|Ax\|^2+\ell(x)$ is bounded below on $C$, it attains its
minimum there. -/
theorem Polyhedral.exists_isMinOn_norm_sq_add
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set E} (hC : Polyhedral C) (hne : C.Nonempty)
    (A : E →ₗ[ℝ] V) (l : E →ₗ[ℝ] ℝ)
    (hB : BddBelow ((fun x => ‖A x‖ ^ 2 + l x) '' C)) :
    ∃ x ∈ C, IsMinOn (fun x => ‖A x‖ ^ 2 + l x) C x := by
  let P := A.prod l '' C
  let f (p : V × ℝ) := ‖p.1‖ ^ 2 + p.2
  have hP : Polyhedral P := hC.image (A.prod l)
  obtain ⟨x₀, hx₀⟩ := hne
  let z₀ := A.prod l x₀
  have hz₀ : z₀ ∈ P := ⟨x₀, hx₀, rfl⟩
  obtain ⟨m, hm⟩ := hB
  have hbelow (z : V × ℝ) (hz : z ∈ P) : m ≤ f z := by
    obtain ⟨x, hx, rfl⟩ := hz
    exact hm ⟨x, hx, rfl⟩
  have hPclosed := hP.isClosed
  obtain ⟨s, hrows⟩ := hP
  let e : V × ℝ := (0, 1)
  obtain ⟨row, hrow, hneg⟩ : ∃ r ∈ s, r.1 e < 0 := by
    by_contra! h
    let t := max 0 (f z₀ - m) + 1
    have ht : 0 ≤ t := by dsimp only [t]; positivity
    have hz : z₀ - t • e ∈ P := by
      rw [hrows] at hz₀ ⊢
      intro r hr
      rw [map_sub, map_smul, smul_eq_mul]
      exact (sub_le_self _ (mul_nonneg ht (h r hr))).trans (hz₀ r hr)
    have hx := hbelow _ hz
    change m ≤ ‖z₀.1 - t • (0 : V)‖ ^ 2 + (z₀.2 - t * 1) at hx
    simp only [smul_zero, sub_zero, mul_one] at hx
    rw [← add_sub_assoc] at hx
    change m ≤ f z₀ - t at hx
    have hmax := le_max_right (0 : ℝ) (f z₀ - m)
    dsimp only [t] at hx
    linarith
  let D := P ∩ {z | f z ≤ f z₀}
  let a : V →L[ℝ] ℝ := (row.1.comp (LinearMap.inl ℝ V ℝ)).toContinuousLinearMap
  let c := -row.1 e
  have hc : 0 < c := neg_pos.mpr hneg
  have hrowbound (z : V × ℝ) (hz : z ∈ P) : -‖a‖ * ‖z.1‖ - row.2 ≤ c * z.2 := by
    have hrow' : row.1 z ≤ row.2 := (hrows ▸ hz) row hrow
    have hsplit : (z.1, 0) + z.2 • e = z := by ext <;> simp [e]
    rw [← hsplit, map_add, map_smul, smul_eq_mul] at hrow'
    change a z.1 + z.2 * row.1 e ≤ row.2 at hrow'
    have he : row.1 e = -c := by simp [c]
    rw [he] at hrow'
    have ha := neg_le_of_abs_le (show |a z.1| ≤ ‖a‖ * ‖z.1‖ from a.le_opNorm _)
    linarith
  let M := c * f z₀ + row.2
  let R := max 1 ((‖a‖ + |M|) / c)
  have hR (z : V × ℝ) (hz : z ∈ D) : ‖z.1‖ ≤ R := by
    have ht := mul_le_mul_of_nonneg_left hz.2 hc.le
    change c * (‖z.1‖ ^ 2 + z.2) ≤ c * f z₀ at ht
    have hq : c * ‖z.1‖ ^ 2 ≤ ‖a‖ * ‖z.1‖ + M := by
      dsimp only [M]
      nlinarith only [ht, hrowbound z hz.1]
    by_contra! hlarge
    have hn : 1 ≤ ‖z.1‖ := (le_max_left _ _).trans hlarge.le
    have hratio : (‖a‖ + |M|) / c < ‖z.1‖ := (le_max_right _ _).trans_lt hlarge
    have hstrict := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hratio)
      (zero_lt_one.trans_le hn)
    have hM := mul_le_mul_of_nonneg_left hn (abs_nonneg M)
    nlinarith only [hq, hstrict, hM, le_abs_self M]
  let L := (-‖a‖ * R - row.2) / c
  have hsub : D ⊆ closedBall (0 : V) R ×ˢ Icc L (f z₀) := by
    intro z hz
    refine ⟨mem_closedBall_zero_iff.mpr (hR z hz), ?_, ?_⟩
    · dsimp only [L]
      rw [div_le_iff₀ hc]
      exact (sub_le_sub_right (mul_le_mul_of_nonpos_left (hR z hz) (neg_nonpos.mpr
        (norm_nonneg a))) _).trans (by simpa only [mul_comm z.2 c] using hrowbound z hz.1)
    · have ht := hz.2
      change ‖z.1‖ ^ 2 + z.2 ≤ f z₀ at ht
      linarith only [ht, sq_nonneg ‖z.1‖]
  have hcont : Continuous f := (continuous_fst.norm.pow 2).add continuous_snd
  have hDc : IsCompact D :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset
      (hPclosed.inter (isClosed_le hcont continuous_const)) hsub
  have hz₀D : z₀ ∈ D := ⟨hz₀, show f z₀ ≤ f z₀ from le_rfl⟩
  obtain ⟨z, hz, hmin⟩ := hDc.exists_isMinOn ⟨z₀, hz₀D⟩ hcont.continuousOn
  have hmin' : IsMinOn f P z := by
    intro y hy
    by_cases htest : f y ≤ f z₀
    · exact hmin ⟨hy, htest⟩
    · exact hz.2.trans (le_of_not_ge htest)
  obtain ⟨x, hx, rfl⟩ := hz.1
  refine ⟨x, hx, fun y hy => ?_⟩
  exact hmin' ⟨y, hy, rfl⟩

/-- The bounded-below sum of a positive semidefinite quadratic form and a linear
functional attains its minimum on a nonempty polyhedron. The quadratic form only
depends on the symmetric part of its linear map. -/
theorem Polyhedral.exists_isMinOn_inner_linearMap_add
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set V} (hC : Polyhedral C) (hne : C.Nonempty)
    (A : V →ₗ[ℝ] V) (hA : ∀ x, 0 ≤ inner ℝ (A x) x) (l : V →ₗ[ℝ] ℝ)
    (hB : BddBelow ((fun x => inner ℝ (A x) x + l x) '' C)) :
    ∃ x ∈ C, IsMinOn (fun x => inner ℝ (A x) x + l x) C x := by
  let S : V →ₗ[ℝ] V := (2 : ℝ)⁻¹ • (A + A.adjoint)
  have hSinner (x : V) : inner ℝ (S x) x = inner ℝ (A x) x := by
    simp only [S, LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_left,
      inner_add_left, LinearMap.adjoint_inner_left, real_inner_comm x (A x)]
    ring
  have hS : S.IsPositive := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [S, LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_left,
        real_inner_smul_right, inner_add_left, inner_add_right, LinearMap.adjoint_inner_left,
        LinearMap.adjoint_inner_right, add_comm]
    · exact (hSinner x).symm ▸ hA x
  have hS' : S.toContinuousLinearMap.IsPositive := by
    exact hS
  obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hS'
  let B : V →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi fun i => innerₗ V (u i))
  have hBsq (x : V) : ‖B x‖ ^ 2 = inner ℝ (A x) x := by
    rw [← hSinner, ← real_inner_self_eq_norm_sq]
    change _ = inner ℝ (S.toContinuousLinearMap x) x
    rw [hu]
    simp only [_root_.sum_apply, sum_inner, InnerProductSpace.rankOne_apply,
      real_inner_smul_left, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
      star_trivial]
    rfl
  have hobj : (fun x => ‖B x‖ ^ 2 + l x) = fun x => inner ℝ (A x) x + l x :=
    funext fun x => congrArg (· + l x) (hBsq x)
  simpa only [hobj] using hC.exists_isMinOn_norm_sq_add hne B l (hobj.symm ▸ hB)

end ConvexAnalysis
