/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Numlib.Analysis.Variational.Inequality.Gap.DGapResidual

/-!
# Counterexample to the unqualified global D-gap error bound
-/

open Set

namespace FacchineiPang.Chapter10

local notation "V" => WithLp 2 (ℝ × ℝ)

private theorem surjective_cube : Function.Surjective (fun x : ℝ => x ^ (3 : ℕ)) := by
  have hroot (y : ℝ) (hy : 0 ≤ y) : (y ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  intro y
  by_cases hy : 0 ≤ y
  · exact ⟨y ^ (1 / 3 : ℝ), hroot y hy⟩
  · refine ⟨-((-y) ^ (1 / 3 : ℝ)), ?_⟩
    change (-((-y) ^ (1 / 3 : ℝ))) ^ (3 : ℕ) = y
    rw [(by decide : Odd (3 : ℕ)).neg_pow, hroot (-y) (neg_nonneg.mpr (le_of_not_ge hy)), neg_neg]

private noncomputable def cube : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ (3 : ℕ))
    ((by decide : Odd (3 : ℕ)).strictMono_pow) surjective_cube

private theorem cube_apply (x : ℝ) : cube x = x ^ (3 : ℕ) := rfl

private theorem cube_symm_cubed (x : ℝ) : (cube.symm x) ^ (3 : ℕ) = x := cube.apply_symm_apply x

private theorem cube_symm_of_cube (x : ℝ) : cube.symm (x ^ (3 : ℕ)) = x := cube.symm_apply_apply x

private theorem square_delta_sq_le_cube_delta (s t : ℝ) :
    (s ^ 2 - t ^ 2) ^ 2 ≤ 4 * (s ^ 3 - t ^ 3) * (s - t) := by
  have h : 0 ≤ (s - t) ^ 2 * (2 * s ^ 2 + 2 * t ^ 2 + (s + t) ^ 2) := by positivity
  nlinarith only [h]

/-- A counterexample to the unqualified statement of **Proposition 10.3.11** of
[facchinei2003finite]. A continuous strongly monotone field with a line as its
feasible set has no global square-root D-gap bound. This fits the Cartesian-product
setting by taking the entire plane as one block. -/
theorem counterexample_10_3_11_without_field_regularity :
    ∃ (K : Set V) (F : V → V), K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧ Continuous F ∧
      (∀ x y : V, ‖x - y‖ ^ 2 ≤ inner ℝ (F x - F y) (x - y)) ∧
      IsVariationalInequalitySolution F 0 0 K 0 ∧
      ¬ ∃ η > (0 : ℝ), ∀ x : V, ‖x‖ ≤ η * Real.sqrt (2 * DGap.value K LinearMap.id F 1 2 x) := by
  let K : Set V := {x | x.snd = 0}
  let F (x : V) : V := WithLp.toLp 2
    (2 * x.fst - (cube.symm x.snd) ^ 2, x.snd + cube.symm x.snd)
  have hne : K.Nonempty := ⟨0, rfl⟩
  have hcl : IsClosed K := isClosed_eq (WithLp.continuous_snd 2 ℝ ℝ) continuous_const
  have hcv : Convex ℝ K := by
    intro x hx y hy a b _ _ _
    change (a • x + b • y).snd = 0
    simp only [WithLp.add_snd, WithLp.smul_snd, show x.snd = 0 from hx, show y.snd = 0 from hy,
      smul_zero, add_zero]
  have hF : Continuous F := by
    have hs : Continuous (fun x : V => cube.symm x.snd) := cube.symm.continuous.comp
      (WithLp.continuous_snd 2 ℝ ℝ)
    exact (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
      (((continuous_const.mul (WithLp.continuous_fst 2 ℝ ℝ)).sub (hs.pow 2)).prodMk
        ((WithLp.continuous_snd 2 ℝ ℝ).add hs))
  have hmono (x y : V) : ‖x - y‖ ^ 2 ≤ inner ℝ (F x - F y) (x - y) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd, F,
      WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, Real.inner_apply]
    have hq := square_delta_sq_le_cube_delta (cube.symm x.snd) (cube.symm y.snd)
    rw [cube_symm_cubed, cube_symm_cubed] at hq
    nlinarith only [hq, sq_nonneg (2 * (x.fst - y.fst) -
      ((cube.symm x.snd) ^ 2 - (cube.symm y.snd) ^ 2))]
  have hF0 : F 0 = 0 := by
    have ht : cube.symm 0 = 0 := by
      simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0)] using cube_symm_of_cube (0 : ℝ)
    simp [F, ht]
  have hx₀ : IsVariationalInequalitySolution F 0 0 K 0 :=
    isVariationalInequalitySolution_zero_zero_iff.mpr ⟨rfl, fun y _ => by simp [hF0]⟩
  refine ⟨K, F, hne, hcl, hcv, hF, hmono, hx₀, ?_⟩
  rintro ⟨η, hη, hbound⟩
  let t : ℝ := 1 / (4 * η)
  have ht : 0 < t := by dsimp [t]; positivity
  let x : V := WithLp.toLp 2 (t ^ 2 / 2, t ^ 3)
  let y : V := WithLp.toLp 2 (t ^ 2 / 2, 0)
  have hFx : F x = WithLp.toLp 2 (0, t ^ 3 + t) := by
    simp only [F, x, WithLp.toLp_snd, WithLp.toLp_fst, cube_symm_of_cube]
    congr 1
    congr 1
    ring
  have hy (c : ℝ) (hc : 0 < c) :
      DGap.point hne hcl hcv DGap.isSymmetricCoercive_id.isCoercive hc F x = y := by
    rw [DGap.point_eq_bestApprox hne hcl hcv hc,
      bestApprox_eq_iff hne hcl hcv]
    refine ⟨rfl, fun z hz => ?_⟩
    change z.snd = 0 at hz
    simp [WithLp.prod_inner_apply, hFx, x, y, hz]
  have hval : DGap.value K LinearMap.id F 1 2 x = (t ^ 3) ^ 2 / 2 := by
    rw [DGap.value, RegularizedGap.value_eq_objective_maximizer hne hcl hcv
        (RegularizedGap.isCoercive_smul DGap.isSymmetricCoercive_id.isCoercive
          (by norm_num : (0 : ℝ) < 1))
        (RegularizedGap.isSymmetric_smul DGap.isSymmetricCoercive_id.isSymmetric 1),
      RegularizedGap.value_eq_objective_maximizer hne hcl hcv
        (RegularizedGap.isCoercive_smul DGap.isSymmetricCoercive_id.isCoercive
          (by norm_num : (0 : ℝ) < 2))
        (RegularizedGap.isSymmetric_smul DGap.isSymmetricCoercive_id.isSymmetric 2)]
    rw [show RegularizedGap.maximizer hne hcl hcv
        (RegularizedGap.isCoercive_smul DGap.isSymmetricCoercive_id.isCoercive
          (by norm_num : (0 : ℝ) < 1)) F x = y from hy 1 (by norm_num),
      show RegularizedGap.maximizer hne hcl hcv
        (RegularizedGap.isCoercive_smul DGap.isSymmetricCoercive_id.isCoercive
          (by norm_num : (0 : ℝ) < 2)) F x = y from hy 2 (by norm_num)]
    simp [RegularizedGap.objective, x, y, hFx, WithLp.prod_inner_apply,
      WithLp.prod_norm_sq_eq_of_L2, abs_of_nonneg ht.le]
    ring
  have h := hbound x
  rw [hval, show 2 * ((t ^ 3) ^ 2 / 2) = (t ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h
  have hfst : t ^ 2 / 2 ≤ ‖x‖ := by
    have h' := WithLp.norm_fst_le ℝ x
    change ‖t ^ 2 / 2‖ ≤ ‖x‖ at h'
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)] using h'
  have hlt : η * t ^ 3 < t ^ 2 / 2 := by
    have htt : η * t = 1 / 4 := by
      dsimp only [t]
      field_simp
    have ht₂ := sq_pos_of_pos ht
    nlinarith only [congrArg (fun v : ℝ => v * t ^ 2) htt, ht₂]
  exact (not_le_of_gt hlt) (hfst.trans h)

end FacchineiPang.Chapter10
