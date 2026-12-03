/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Cone
import Numlib.Analysis.Normed.Module.Homogeneous
import Numlib.Analysis.Variational.Inequality.AffineKernel
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Coercivity of affine natural maps on cones

For a closed convex cone, the natural map of a homogeneous affine VI commutes
with nonnegative scaling. Its only zero is zero exactly when it satisfies a
linear norm lower bound. Adding a constant to the field changes the natural
map by at most the norm of that constant.
-/

open Set Metric Bornology ConvexAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {K : Set V} {F : V → V} {x q : V}

/-- A map is norm-coercive on a set if all of its norm sublevel sets there are bounded. -/
def IsNormCoerciveOn (F : V → V) (K : Set V) : Prop :=
  ∀ r : ℝ, IsBounded {x ∈ K | ‖F x‖ ≤ r}

/-- A constant shift in the field perturbs the natural map by at most the norm of the shift. -/
theorem norm_naturalMap_add_const_sub_le (hK : Convex ℝ K) (hcl : IsClosed K)
    (hne : K.Nonempty) :
    ‖variationalInequalityNaturalMap K (fun z => q + F z) x -
      variationalInequalityNaturalMap K F x‖ ≤ ‖q‖ := by
  have h := (lipschitzWith_bestApprox hne hcl hK).dist_le_mul (x - F x) (x - (q + F x))
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
    show x - F x - (x - (q + F x)) = q by abel] at h
  simpa only [variationalInequalityNaturalMap, sub_sub_sub_cancel_left] using h

namespace AffineVI

variable [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V}

omit [FiniteDimensional ℝ V] in
/-- On a closed convex cone, the zero set of the homogeneous natural map is the VI kernel. -/
theorem naturalMap_eq_zero_iff_mem_kernel (C : PointedCone ℝ V) (hcl : IsClosed (C : Set V)) :
    variationalInequalityNaturalMap (C : Set V) A x = 0 ↔ x ∈ kernel (C : Set V) A := by
  rw [← isVariationalInequalitySolution_iff_naturalMap_eq_zero ⟨0, C.zero_mem⟩ hcl
    ((C : ConvexCone ℝ V).convex : Convex ℝ (C : Set V)), kernel, mem_ofPred_eq,
    rayDirections_coe_pointedCone C hcl]

omit [FiniteDimensional ℝ V] in
/-- The homogeneous natural map on a closed convex cone commutes with nonnegative scaling. -/
theorem naturalMap_nonneg_smul (C : PointedCone ℝ V) (hcl : IsClosed (C : Set V))
    (t : ℝ) (ht : 0 ≤ t) :
    variationalInequalityNaturalMap (C : Set V) A (t • x) =
      t • variationalInequalityNaturalMap (C : Set V) A x := by
  rw [variationalInequalityNaturalMap, map_smul, ← smul_sub,
    bestApprox_pointedCone_nonneg_smul C hcl t ht, variationalInequalityNaturalMap, smul_sub]

/-- A homogeneous natural map with trivial VI kernel has a linear lower norm bound
on the entire ambient space. -/
theorem exists_pos_naturalMap_lower_bound_of_isRZero (C : PointedCone ℝ V)
    (hcl : IsClosed (C : Set V)) (h : IsRZero (C : Set V) A) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : V, c * ‖x‖ ≤ ‖variationalInequalityNaturalMap (C : Set V) A x‖ := by
  have hNcont : Continuous (variationalInequalityNaturalMap (C : Set V) A) := continuous_id.sub
    ((lipschitzWith_bestApprox ⟨0, C.zero_mem⟩ hcl (C : ConvexCone ℝ V).convex).continuous.comp
      (continuous_id.sub A.continuous_of_finiteDimensional))
  refine exists_pos_mul_norm_le_norm_of_homogeneous hNcont
    (fun t ht x => naturalMap_nonneg_smul C hcl t ht) (fun x hx hzero => ?_)
  have hxK := (naturalMap_eq_zero_iff_mem_kernel C hcl).mp hzero
  change kernel (C : Set V) A = {0} at h
  exact hx (mem_singleton_iff.mp (h ▸ hxK))

omit [FiniteDimensional ℝ V] in
/-- The homogeneous normal map on a closed convex cone commutes with nonnegative scaling. -/
theorem normalMap_nonneg_smul (C : PointedCone ℝ V) (hcl : IsClosed (C : Set V))
    (t : ℝ) (ht : 0 ≤ t) :
    variationalInequalityNormalMap (C : Set V) A (t • x) =
      t • variationalInequalityNormalMap (C : Set V) A x := by
  simp only [variationalInequalityNormalMap, bestApprox_pointedCone_nonneg_smul C hcl t ht,
    map_smul, smul_add, smul_sub]

omit [FiniteDimensional ℝ V] in
/-- For a trivial homogeneous VI kernel, the only zero of the normal map is zero. -/
theorem normalMap_eq_zero_iff_of_isRZero (C : PointedCone ℝ V) (hcl : IsClosed (C : Set V))
    (h : IsRZero (C : Set V) A) :
    variationalInequalityNormalMap (C : Set V) A x = 0 ↔ x = 0 := by
  have hK : Convex ℝ (C : Set V) := (C : ConvexCone ℝ V).convex
  have hne : (C : Set V).Nonempty := ⟨0, C.zero_mem⟩
  constructor
  · intro hx
    obtain ⟨hP, heq⟩ := (variationalInequalityNormalMap_eq_zero_iff hne hcl hK).mp hx
    have hker := (naturalMap_eq_zero_iff_mem_kernel C hcl).mp
      ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mp hP)
    change kernel (C : Set V) A = {0} at h
    rw [h] at hker
    rw [mem_singleton_iff] at hker
    rw [heq, hker, map_zero, sub_zero]
  · rintro rfl
    rw [variationalInequalityNormalMap, bestApprox_eq_self_of_mem hK C.zero_mem, map_zero, add_zero,
      sub_zero]

/-- The homogeneous normal map also has a linear lower norm bound when the VI kernel is
trivial. -/
theorem exists_pos_normalMap_lower_bound_of_isRZero (C : PointedCone ℝ V)
    (hcl : IsClosed (C : Set V)) (h : IsRZero (C : Set V) A) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : V, c * ‖x‖ ≤ ‖variationalInequalityNormalMap (C : Set V) A x‖ := by
  have hP := (lipschitzWith_bestApprox ⟨0, C.zero_mem⟩ hcl (C : ConvexCone ℝ V).convex).continuous
  have hN : Continuous (variationalInequalityNormalMap (C : Set V) A) :=
    ((A.continuous_of_finiteDimensional.comp hP).add continuous_id).sub hP
  exact exists_pos_mul_norm_le_norm_of_homogeneous hN
    (fun t ht x => normalMap_nonneg_smul C hcl t ht)
    (fun x hx he => hx ((normalMap_eq_zero_iff_of_isRZero C hcl h).mp he))

/-- For a closed convex cone, norm-coercivity of an affine natural map on any domain
containing the cone is equivalent to a trivial homogeneous kernel. -/
theorem isNormCoerciveOn_naturalMap_add_const_iff_isRZero (C : PointedCone ℝ V)
    (hcl : IsClosed (C : Set V)) {D : Set V} (hD : (C : Set V) ⊆ D) :
    IsNormCoerciveOn (variationalInequalityNaturalMap (C : Set V) (fun z => q + A z)) D ↔
      IsRZero (C : Set V) A := by
  let N := variationalInequalityNaturalMap (C : Set V) A
  let Nq := variationalInequalityNaturalMap (C : Set V) (fun z => q + A z)
  have hdiff (x : V) : ‖Nq x - N x‖ ≤ ‖q‖ :=
    norm_naturalMap_add_const_sub_le (C : ConvexCone ℝ V).convex hcl ⟨0, C.zero_mem⟩
  constructor
  · intro hc
    have hb := (hc ‖q‖).exists_norm_le
    obtain ⟨R, hR⟩ := hb
    refine subset_antisymm (fun d hd => ?_) ?_
    · have hzero := (naturalMap_eq_zero_iff_mem_kernel C hcl).mpr hd
      by_contra hn
      have hn' : d ≠ 0 := fun he => hn (mem_singleton_iff.mpr he)
      have hdK := (isVariationalInequalitySolution_zero_zero_iff.mp
        ((isVariationalInequalitySolution_iff_naturalMap_eq_zero ⟨0, C.zero_mem⟩ hcl
          (C : ConvexCone ℝ V).convex).mpr hzero)).1
      let t := (|R| + 1) / ‖d‖
      have ht : 0 < t := div_pos (by positivity) (norm_pos_iff.mpr hn')
      have htd : N (t • d) = 0 := by
        change N d = 0 at hzero
        rw [show N (t • d) = t • N d from naturalMap_nonneg_smul C hcl t ht.le, hzero, smul_zero]
      have hdq : ‖Nq (t • d)‖ ≤ ‖q‖ := by simpa only [htd, sub_zero] using hdiff (t • d)
      have he := hR (t • d) ⟨hD (C.smul_mem ht.le hdK), hdq⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at he
      dsimp only [t] at he
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn')] at he
      linarith [le_abs_self R]
    · refine singleton_subset_iff.mpr ((naturalMap_eq_zero_iff_mem_kernel C hcl).mp ?_)
      simp only [variationalInequalityNaturalMap, map_zero, sub_zero]
      rw [show bestApprox (C : Set V) (0 : V) = 0 from
        bestApprox_eq_self_of_mem (C : ConvexCone ℝ V).convex C.zero_mem, sub_zero]
  · intro h
    obtain ⟨c, hc, hb⟩ := exists_pos_naturalMap_lower_bound_of_isRZero C hcl h
    intro r
    refine isBounded_iff_forall_norm_le.mpr ⟨(r + ‖q‖) / c, fun x hx => ?_⟩
    have hdist : ‖N x - Nq x‖ ≤ ‖q‖ := by rw [norm_sub_rev]; exact hdiff x
    have he : N x = Nq x + (N x - Nq x) := by abel
    have hn : ‖N x‖ ≤ r + ‖q‖ := calc
      ‖N x‖ = ‖Nq x + (N x - Nq x)‖ := congrArg norm he
      _ ≤ r + ‖q‖ := (norm_add_le _ _).trans (add_le_add hx.2 hdist)
    exact (le_div_iff₀ hc).mpr ((mul_comm c ‖x‖ ▸ hb x).trans hn)

end AffineVI
