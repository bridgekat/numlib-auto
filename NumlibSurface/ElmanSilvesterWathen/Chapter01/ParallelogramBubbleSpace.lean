/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ParallelogramBubbleBounds

/-!
# Local affine parallelogram correction spaces

The same center and midpoint coefficients occur on the reference square
and the physical parallelogram. The pullback gradient estimate therefore
gives injectivity of the coefficients and coercivity of the physical
Dirichlet form on every selected bubble space.
-/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" K "]" => SobolevEuclidean 2 1 2 K
local notation "μ[" K "]" => volume.restrict (K : Set V)
local notation "S" => poissonUnitReferenceRectangle

variable {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
  (B : Finset (Fin 4))
local notation "K" => quadrilateralOpenCell v
private abbrev BubbleIndex (B : Finset (Fin 4)) := Option ↥B
local notation "Label" => BubbleIndex B

/-- The physical center and selected midpoint coefficients, expanded
as a weak Sobolev function on the open parallelogram. -/
def poissonParallelogramBubbleExpansion : (Label → ℝ) →ₗ[ℝ] H[K] :=
  ∑ a, (LinearMap.proj a).smulRight
    (poissonParallelogramBubbleH1 hv (a.map Subtype.val))

/-- The expansion is the sum of the physical Sobolev generators with their coefficients. -/
theorem poissonParallelogramBubbleExpansion_apply (c : Label → ℝ) :
    poissonParallelogramBubbleExpansion hv B c =
      ∑ a, c a • poissonParallelogramBubbleH1 hv (a.map Subtype.val) := by
  simp [poissonParallelogramBubbleExpansion, LinearMap.sum_apply]

/-- The physical polynomial with the given center and midpoint
coefficients. -/
def poissonParallelogramBubbleCombination (c : Label → ℝ) (x : V) : ℝ :=
  ∑ a, c a * poissonParallelogramBubble hv (a.map Subtype.val) x

/-- The bubble combination is a continuous physical polynomial. -/
theorem poissonParallelogramBubbleCombination_continuous (c : Label → ℝ) :
    Continuous (poissonParallelogramBubbleCombination hv B c) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul
    (poissonParallelogramBubble_contDiff hv (a.map Subtype.val) (m := 0)).continuous

/-- The weak expansion agrees almost everywhere with the physical polynomial combination. -/
theorem fn_poissonParallelogramBubbleExpansion (c : Label → ℝ) :
    fn (poissonParallelogramBubbleExpansion hv B c) =ᵐ[μ[K]]
      poissonParallelogramBubbleCombination hv B c := by
  let D := fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 K volume
  rw [← fnL_apply, poissonParallelogramBubbleExpansion_apply]
  change (D (∑ a, c a • poissonParallelogramBubbleH1 hv (a.map Subtype.val)) : V → ℝ) =ᵐ[_] _
  rw [map_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have h (a : Label) :
      (D (c a • poissonParallelogramBubbleH1 hv (a.map Subtype.val)) : V → ℝ) =ᵐ[μ[K]]
        fun x => c a * poissonParallelogramBubble hv (a.map Subtype.val) x := by
    rw [map_smul]
    exact (Lp.coeFn_smul _ _).trans
      ((fn_poissonParallelogramBubbleH1 hv (a.map Subtype.val)).mono fun x hx => by
        change c a * fn (poissonParallelogramBubbleH1 hv (a.map Subtype.val)) x = _
        rw [hx])
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact Finset.sum_congr rfl fun a _ => hx a

/-- Every linear combination vanishes on a physical side excluded from
the selected midpoint space. -/
theorem poissonParallelogramBubbleCombination_zero_on_side (hp : v 0 + v 2 = v 1 + v 3)
    (c : Label → ℝ) {a : Fin 4} (ha : a ∉ B) :
    EqOn (poissonParallelogramBubbleCombination hv B c) 0 (segment ℝ (v a) (v (a + 1))) := by
  intro x hx
  rw [← affineEdgePoint_image] at hx
  obtain ⟨t, _, rfl⟩ := hx
  unfold poissonParallelogramBubbleCombination
  exact Finset.sum_eq_zero fun b _ => by
    have hb : b.map Subtype.val ≠ some a := by
      cases b with
      | none => simp
      | some j =>
        intro h
        have hj : j.val = a := Option.some.inj h
        exact ha (hj ▸ j.property)
    rw [poissonParallelogramBubble_on_side hv hp, ite_eq_right hb, mul_zero]

/-- Uniform reference coefficient control transferred by the actual
physical affine chart. -/
theorem exists_poissonParallelogramBubbleExpansion_coordinates_le :
    ∃ C > 0, ∀ {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v),
      v 0 + v 2 = v 1 + v 3 → ∀ (B : Finset (Fin 4)) (c : Option ↥B → ℝ),
      ‖c‖ ≤ C * ‖(parallelogramLinearPart hv : V →L[ℝ] V)‖ *
        (Real.sqrt |LinearMap.det (parallelogramLinearPart hv : V →ₗ[ℝ] V)|)⁻¹ *
        gradNorm (poissonParallelogramBubbleExpansion hv B c) := by
  obtain ⟨C, hC, hbound⟩ := exists_poissonReferenceRectangleBubble_coordinates_le
  refine ⟨C, hC, fun {v} hv hp B c => ?_⟩
  let w := poissonRectangleBubbleCoordinates S B c
  let u := poissonParallelogramBubbleExpansion hv B c
  have h := fn_poissonRectangleBubbleRep S B w
  have hrep : fn (w : H[(S).cell]) =ᵐ[μ[(S).cell]]
      fun x => poissonParallelogramBubbleCombination hv B c (quadrilateralElementMap v x) := by
    apply h.trans (EventuallyEq.of_eq ?_)
    funext x
    simp only [poissonRectangleBubbleRep, poissonRectangleBubbleCombination, w,
      LinearEquiv.symm_apply_apply, poissonParallelogramBubbleCombination,
      poissonParallelogramBubble_comp_chart hv hp]
    rfl
  have hgrad := parallelogram_gradNorm_pullback_le hv hp u w
    (fn_poissonParallelogramBubbleExpansion hv B c) hrep
  have hc := hbound B w
  rw [show (poissonRectangleBubbleCoordinates S B).symm w = c from
    (poissonRectangleBubbleCoordinates S B).symm_apply_apply c] at hc
  exact hc.trans ((mul_le_mul_of_nonneg_left hgrad hC.le).trans_eq (by ring))

private theorem expansion_injective (hp : v 0 + v 2 = v 1 + v 3) :
    Function.Injective (poissonParallelogramBubbleExpansion hv B) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro g hg
  obtain ⟨C, _, hC⟩ := exists_poissonParallelogramBubbleExpansion_coordinates_le
  have h := hC hv hp B g
  have hz : gradNorm (0 : H[K]) = 0 := by
    have h := gradNorm_smul 0 (0 : H[K])
    simpa only [zero_smul, abs_zero, zero_mul] using h
  rw [hg, hz, mul_zero] at h
  exact norm_le_zero_iff.mp h

/-- The physical correction space spanned by the center and the
midpoints of the selected sides. -/
def poissonParallelogramBubbleSpace : Submodule ℝ H[K] :=
  (poissonParallelogramBubbleExpansion hv B).range

/-- The selected physical correction space has finitely many generators. -/
instance poissonParallelogramBubbleSpace_finiteDimensional :
    FiniteDimensional ℝ (poissonParallelogramBubbleSpace hv B) :=
  LinearMap.finiteDimensional_range (poissonParallelogramBubbleExpansion hv B)

/-- Coefficients in the physical local bubble space. -/
def poissonParallelogramBubbleCoordinates (hp : v 0 + v 2 = v 1 + v 3) :
    (Label → ℝ) ≃ₗ[ℝ] poissonParallelogramBubbleSpace hv B :=
  LinearEquiv.ofInjective (poissonParallelogramBubbleExpansion hv B) (expansion_injective hv B hp)

/-- The physical Dirichlet form is coercive on the selected local
bubble space. -/
theorem poissonParallelogramBubbleSpace_coercive (hp : v 0 + v 2 = v 1 + v 3) :
    ((Elliptic.dirichletForm K).restrict (poissonParallelogramBubbleSpace hv B)).IsCoercive := by
  let Q := poissonParallelogramBubbleSpace hv B
  let a : SesqForm ℝ Q := (Elliptic.dirichletForm K).restrict Q
  let F : Q →ₗ[ℝ] Q := (SesqForm.toOperator a).toLinearMap
  obtain ⟨C, _, hC⟩ := exists_poissonParallelogramBubbleExpansion_coordinates_le
  have h := (@LinearMap.isCoercive_iff_forall_pos ℝ Q inferInstance inferInstance
    (Submodule.innerProductSpace Q) inferInstance F).mpr fun z hz => by
    change 0 < RCLike.re ⟪SesqForm.toOperator a z, z⟫_ℝ
    rw [SesqForm.inner_toOperator, RCLike.re_to_real]
    change 0 < Elliptic.dirichletForm K (z : H[K]) z
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    refine sq_pos_of_pos (lt_of_le_of_ne (gradNorm_nonneg _) ?_)
    intro he
    let E := poissonParallelogramBubbleCoordinates hv B hp
    have hcoef := hC hv hp B (E.symm z)
    have hrep : poissonParallelogramBubbleExpansion hv B (E.symm z) = (z : H[K]) :=
      congrArg Subtype.val (E.apply_symm_apply z)
    rw [hrep, ← he, mul_zero] at hcoef
    exact hz (E.symm.injective ((norm_le_zero_iff.mp hcoef).trans (E.symm.map_zero).symm))
  obtain ⟨γ, hγ, hF⟩ := h
  exact ⟨γ, hγ, (a.isCoerciveWith_iff_toOperator γ).mpr hF⟩

/-- Bounds on the tested physical residual rows control the gradient of
the solved correction. The scale is the forward chart norm divided by
the square root of its volume Jacobian. -/
theorem exists_poissonParallelogramBubbleExpansion_gradNorm_le_rows :
    ∃ C > 0, ∀ {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v),
      v 0 + v 2 = v 1 + v 3 → ∀ (B : Finset (Fin 4)) (c m : Option ↥B → ℝ),
      let u := poissonParallelogramBubbleExpansion hv B c
      (∀ a : Option ↥B, Elliptic.dirichletForm (quadrilateralOpenCell v) u
        (poissonParallelogramBubbleH1 hv (a.map Subtype.val)) = m a) →
      gradNorm u ≤ C * ‖(parallelogramLinearPart hv : V →L[ℝ] V)‖ *
        (Real.sqrt |LinearMap.det (parallelogramLinearPart hv : V →ₗ[ℝ] V)|)⁻¹ *
        ∑ a, |m a| := by
  obtain ⟨C, hC, hcoeff⟩ := exists_poissonParallelogramBubbleExpansion_coordinates_le
  refine ⟨C, hC, ?_⟩
  intro v hv hp B c m u hrow
  let A := parallelogramLinearPart hv
  let σ := C * ‖(A : V →L[ℝ] V)‖ * (Real.sqrt |LinearMap.det (A : V →ₗ[ℝ] V)|)⁻¹
  have hσ : 0 ≤ σ := by dsimp only [σ]; positivity
  let M := ∑ a, |m a|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change gradNorm u ≤ σ * M
  have hval : gradNorm u ^ 2 = ∑ a, c a * m a := by
    rw [← Elliptic.dirichletForm_self_eq_gradNorm_sq]
    change Elliptic.dirichletForm (quadrilateralOpenCell v) u
      (poissonParallelogramBubbleExpansion hv B c) = _
    rw [poissonParallelogramBubbleExpansion_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, hrow]
  have hs : gradNorm u ^ 2 ≤ (σ * M) * gradNorm u := calc
    _ = ∑ a, c a * m a := hval
    _ ≤ |∑ a, c a * m a| := le_abs_self _
    _ ≤ ∑ a, ‖c‖ * |m a| := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm c a)
    _ = ‖c‖ * M := (Finset.mul_sum _ _ _).symm
    _ ≤ (σ * gradNorm u) * M := mul_le_mul_of_nonneg_right (hcoeff hv hp B c) hM
    _ = _ := by ring
  rcases (gradNorm_nonneg u).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg hσ hM
  · apply (mul_le_mul_iff_right₀ hz).mp
    simpa only [pow_two, mul_comm (σ * M) (gradNorm u)] using hs

/-- Each selected physical generator is in the local correction space. -/
theorem poissonParallelogramBubbleH1_mem_space (a : Label) :
    poissonParallelogramBubbleH1 hv (a.map Subtype.val) ∈ poissonParallelogramBubbleSpace hv B := by
  classical
  refine ⟨Pi.single a 1, ?_⟩
  rw [poissonParallelogramBubbleExpansion_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

end

end ElmanSilvesterWathen.Chapter01
