/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Coercive weighted projection and the normal map

A coercive linear field determines a unique variational inequality solution
for each load. The resulting Lipschitz projector gives the inverse of the
normal map, even when the feasible set is not polyhedral.
-/

open Set

namespace AffineVI

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V} {A : V →ₗ[ℝ] V}

private theorem existsUnique_coerciveProjection (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hA : A.IsCoercive) (d : V) :
    ∃! x, IsVariationalInequalitySolution A 0 d K x := by
  let _ := FiniteDimensional.completeSpace ℝ V
  obtain ⟨c, hc, hAc⟩ := hA
  apply stampacchia (L := ‖A.toContinuousLinearMap‖) hne hcl hcv hc
    hAc.isStronglyMonotoneWith _ d
  rw [← coe_nnNorm, Real.toNNReal_coe]
  exact A.toContinuousLinearMap.lipschitzWith

/-- The loaded weighted projector on a nonempty closed convex set is the
unique solution of the coercive linear variational inequality. -/
noncomputable def coerciveProjection (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (d : V) : V :=
  (existsUnique_coerciveProjection hne hcl hcv hA d).exists.choose

/-- The weighted projector satisfies the variational characterization for its load. -/
theorem coerciveProjection_spec (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (d : V) :
    IsVariationalInequalitySolution A 0 d K (coerciveProjection hne hcl hcv hA d) :=
  (existsUnique_coerciveProjection hne hcl hcv hA d).exists.choose_spec

private theorem coerciveProjection_eq_of_isSolution (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hA : A.IsCoercive) {d x : V}
    (hx : IsVariationalInequalitySolution A 0 d K x) :
    coerciveProjection hne hcl hcv hA d = x := by
  obtain ⟨c, hc, hAc⟩ := hA
  exact IsVariationalInequalitySolution.unique hc hAc.isStronglyMonotoneWith
    (coerciveProjection_spec hne hcl hcv ⟨c, hc, hAc⟩ d) hx

/-- The weighted projector returns a feasible point when loaded by its field value. -/
theorem coerciveProjection_apply_field (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) {x : V} (hx : x ∈ K) :
    coerciveProjection hne hcl hcv hA (A x) = x :=
  coerciveProjection_eq_of_isSolution hne hcl hcv hA ⟨hx, fun y _ => by simp⟩

/-- The weighted projector is globally Lipschitz. -/
theorem exists_lipschitzWith_coerciveProjection (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hA : A.IsCoercive) :
    ∃ L : NNReal, LipschitzWith L (coerciveProjection hne hcl hcv hA) := by
  obtain ⟨c, hc, hAc⟩ := hA
  refine ⟨(1 / c).toNNReal, LipschitzWith.of_dist_le_mul fun d e => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  rw [mul_comm, ← div_eq_mul_one_div]
  exact
    IsVariationalInequalitySolution.norm_sub_le hc hAc.isStronglyMonotoneWith
      (coerciveProjection_spec hne hcl hcv ⟨c, hc, hAc⟩ d)
      (coerciveProjection_spec hne hcl hcv ⟨c, hc, hAc⟩ e)

omit [FiniteDimensional ℝ V] in
private theorem loadedQuadratic_sub (hS : A.IsSymmetric) (d x y : V) :
    ((1 / 2 : ℝ) * inner ℝ (A y) y - inner ℝ d y) -
      ((1 / 2 : ℝ) * inner ℝ (A x) x - inner ℝ d x) =
    (1 / 2 : ℝ) * inner ℝ (A (y - x)) (y - x) + inner ℝ (A x - d) (y - x) := by
  have hs : inner ℝ (A y) x = inner ℝ (A x) y :=
    (hS y x).trans (real_inner_comm (A x) y)
  simp only [map_sub, inner_sub_left, inner_sub_right]
  linarith only [hs]

/-- In the symmetric case the weighted projector minimizes the
quadratic energy with its linear load. -/
theorem coerciveProjection_isMinOn (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (hS : A.IsSymmetric) (d : V) :
    IsMinOn (fun y => (1 / 2 : ℝ) * inner ℝ (A y) y - inner ℝ d y) K
      (coerciveProjection hne hcl hcv hA d) := by
  let x := coerciveProjection hne hcl hcv hA d
  have hx := coerciveProjection_spec hne hcl hcv hA d
  apply isMinOn_iff.mpr
  intro y hy
  obtain ⟨c, hc, hAc⟩ := hA
  have hp : 0 ≤ inner ℝ (A (y - x)) (y - x) :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hAc _)
  have hvi : 0 ≤ inner ℝ (A x - d) (y - x) := by
    rw [inner_sub_left, sub_nonneg]
    simpa only [Pi.zero_apply, add_zero, sub_zero] using hx.2 y hy
  exact sub_nonneg.mp ((loadedQuadratic_sub hS d x y).symm ▸ (by linarith only [hp, hvi]))

/-- The weighted projector is the unique feasible minimizer of its loaded quadratic
energy when the coercive operator is symmetric. -/
theorem coerciveProjection_eq_iff_isMinOn (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (hS : A.IsSymmetric) (d : V) {y : V} (hy : y ∈ K) :
    coerciveProjection hne hcl hcv hA d = y ↔
      IsMinOn (fun u => (1 / 2 : ℝ) * inner ℝ (A u) u - inner ℝ d u) K y := by
  let x := coerciveProjection hne hcl hcv hA d
  have hx := coerciveProjection_spec hne hcl hcv hA d
  refine ⟨fun he => he ▸ coerciveProjection_isMinOn hne hcl hcv hA hS d, fun hm => ?_⟩
  by_contra hne'
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hne' he.symm))
  obtain ⟨c, hc, hAc⟩ := hA
  have hp : 0 < inner ℝ (A (y - x)) (y - x) :=
    (mul_pos hc (sq_pos_of_pos hpos)).trans_le (hAc _)
  have hvi : 0 ≤ inner ℝ (A x - d) (y - x) := by
    rw [inner_sub_left, sub_nonneg]
    simpa only [Pi.zero_apply, add_zero, sub_zero] using hx.2 y hy
  have hmin := (isMinOn_iff.mp hm) x hx.1
  linarith only [hmin, loadedQuadratic_sub hS d x y, hp, hvi]

/-- The normal map of a coercive linear operator on a nonempty closed convex
set is a Lipschitz homeomorphism with a Lipschitz inverse. The formula for
the inverse and the projection identities use the loaded weighted projector. -/
theorem normalMap_coercive_homeomorph (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hA : A.IsCoercive) :
    let P := coerciveProjection hne hcl hcv hA
    let N := variationalInequalityNormalMap K A
    let H := fun d => P d - A (P d) + d
    ∃ e : V ≃ₜ V, (e : V → V) = N ∧ (e.symm : V → V) = H ∧
      bestApprox K ∘ H = P ∧ P ∘ N = bestApprox K ∧
      ∃ (L L' : NNReal), LipschitzWith L e ∧ LipschitzWith L' e.symm := by
  let _ := FiniteDimensional.completeSpace ℝ V
  let P := coerciveProjection hne hcl hcv hA
  let N := variationalInequalityNormalMap K A
  let H := fun d => P d - A (P d) + d
  have hNP (z : V) : P (N z) = bestApprox K z := by
    apply coerciveProjection_eq_of_isSolution
    refine ⟨bestApprox_mem hne hcl hcv z, fun y hy => ?_⟩
    have ht := (bestApprox_eq_iff hne hcl hcv).mp (rfl : bestApprox K z = bestApprox K z)
    have hproj := ht.2 y hy
    change inner ℝ (N z) (y - bestApprox K z) ≤
      inner ℝ (A (bestApprox K z)) (y - bestApprox K z) + 0 - 0
    simp only [N, variationalInequalityNormalMap, inner_sub_left, inner_add_left,
      add_zero, sub_zero] at *
    linarith only [hproj]
  have hPH (d : V) : bestApprox K (H d) = P d := by
    have hp := coerciveProjection_spec hne hcl hcv hA d
    refine (bestApprox_eq_iff hne hcl hcv).mpr ⟨hp.1, fun y hy => ?_⟩
    have he : H d - P d = d - A (P d) := by dsimp only [H]; abel
    rw [he, inner_sub_left, sub_nonpos]
    simpa only [Pi.zero_apply, add_zero, sub_zero] using hp.2 y hy
  have hleft (z : V) : H (N z) = z := by
    change P (N z) - A (P (N z)) + N z = z
    rw [hNP]
    dsimp only [N, variationalInequalityNormalMap]
    abel
  have hright (d : V) : N (H d) = d := by
    change A (bestApprox K (H d)) + H d - bestApprox K (H d) = d
    rw [hPH]
    dsimp only [H]
    abel
  have hProjection := lipschitzWith_bestApprox hne hcl hcv
  have hLin := A.toContinuousLinearMap.lipschitzWith
  have hId : LipschitzWith 1 (id : V → V) := LipschitzWith.of_dist_le_mul (by simp)
  have hN := ((hLin.comp hProjection).add hId).sub hProjection
  obtain ⟨L, hL⟩ := exists_lipschitzWith_coerciveProjection hne hcl hcv hA
  have hH := (hL.sub (hLin.comp hL)).add hId
  let e : V ≃ₜ V :=
    { toFun := N
      invFun := H
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hN.continuous
      continuous_invFun := hH.continuous }
  exact ⟨e, rfl, rfl, funext hPH, funext hNP, _, _, hN, hH⟩

end AffineVI
