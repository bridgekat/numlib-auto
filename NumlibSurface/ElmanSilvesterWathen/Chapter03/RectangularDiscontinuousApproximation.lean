/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousCellRows
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectanglePartitionNorm
import Numlib.Analysis.Sobolev.AxisBoxExtension

/-!
# Physical approximation by discontinuous affine rectangular pressures

Local affine interpolation on the reference square gives second-order
volume approximation in the span of the three physical pressure shapes
on each cell. The mean-zero projection preserves the assembled space.
-/

open Approximation EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "R" => poissonReferenceSquare
local notation "H[" j "," D "]" => SobolevEuclidean 2 j 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "basis" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)

private theorem referenceSquare_eq_axisBox :
    R = axisBox (fun _ => -1) (fun _ => 1) := by
  ext x
  change x ∈ R ↔ x ∈ axisBox (fun _ => -1) (fun _ => 1)
  rw [mem_axisBox, Fin.forall_fin_two]
  change (-1 < x 0 ∧ x 0 < 1 ∧ -1 < x 1 ∧ x 1 < 1) ↔
    ((-1 < x 0 ∧ x 0 < 1) ∧ (-1 < x 1 ∧ x 1 < 1))
  tauto

private theorem referenceSquare_extension : IsSobolevExtensionDomainAll 2 R := by
  rw [referenceSquare_eq_axisBox]
  exact isSobolevExtensionDomainAll_axisBox _ _ (fun _ => by norm_num)

private theorem referenceSquare_bounded : Bornology.IsBounded (R : Set V) := by
  rw [referenceSquare_eq_axisBox]
  exact axisBox_isBounded _ _

private theorem referenceSquare_preconnected : IsPreconnected (R : Set V) := by
  rw [referenceSquare_eq_axisBox]
  exact (convex_axisBox _ _).isPreconnected

private theorem referenceP1_reproduces (q : MvPolynomial (Fin 2) ℝ)
    (hq : q.totalDegree ≤ 1) (x : V) :
    poissonReferenceP1 (fun y : V => MvPolynomial.eval (fun i => y i) q) x =
      MvPolynomial.eval (fun i => x i) q := by
  have he (i : Fin 3) (y : V) :
      MvPolynomial.eval (fun j => y j) (SimplexLagrange.bary i) = baryCoord i y := by
    fin_cases i
    · change MvPolynomial.eval (fun j => y j) (1 - ∑ j : Fin 2, MvPolynomial.X j) =
        1 - y 0 - y 1
      simp [Fin.sum_univ_two]
      ring
    · exact MvPolynomial.eval_X 0
    · exact MvPolynomial.eval_X 1
  have hn (i : Fin 3) : SimplexLagrange.p1Node i =
      fun j => referenceTriangleVertex i j := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [SimplexLagrange.p1Node,
      SimplexLagrange.point, referenceTriangleVertex]
  have h := (SimplexLagrange.p1_eval_eq_nodalInterp
    (⟨q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hq⟩ :
      SimplexLagrange.space 2 1) (fun j => x j)).symm
  simpa only [poissonReferenceP1, nodalInterp_apply, hn, he] using h

private theorem referenceP1_L2_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ,
      MemSobolev f 2 2 R volume → ContinuousOn f (closure (R : Set V)) →
      sobolevSeminorm (f - poissonReferenceP1 f) 0 2 R volume ≤
        ENNReal.ofReal C * sobolevSeminorm f 2 2 R volume := by
  refine FiniteElement.sobolevSeminorm_sub_nodalInterp_le
    referenceSquare_extension referenceSquare_bounded referenceSquare_preconnected
    (k := 1) (m := 0) (by decide) (by norm_num) referenceTriangleVertex baryCoord ?_ ?_ ?_
  · intro i
    apply referenceSquare_mem_closure
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [referenceTriangleVertex]
  · intro i
    exact ((contDiff_baryCoord i).of_le (by simp)).memSobolev_of_isBounded
      referenceSquare_bounded 2
  · exact fun q hq x _ => referenceP1_reproduces q hq x

private theorem derivativeSq_le_of_seminorm_le {D D' : Opens V} {j k : ℕ}
    {f g : V → ℝ} (hg : MemSobolev g k 2 D' volume) {A : ℝ} (hA : 0 ≤ A)
    (h : sobolevSeminorm f j 2 D volume ≤ ENNReal.ofReal A * sobolevSeminorm g k 2 D' volume) :
    poissonTriangleDerivativeSq D j f ≤ A ^ 2 * poissonTriangleDerivativeSq D' k g := by
  have he := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.sobolevSeminorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] at he
  unfold poissonTriangleDerivativeSq
  rw [← mul_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg he 2

private def affinePressure (T : PoissonRectangle) (c : Fin 3 → ℝ) (x : V) : ℝ :=
  stokesRectPMinusOnePressure T.width T.height c
    (x 0 - T.coordLower 0, x 1 - T.coordLower 1)

private theorem affinePressure_contDiff (T : PoissonRectangle) (c : Fin 3 → ℝ) :
    ContDiff ℝ 0 (affinePressure T c) := by
  unfold affinePressure stokesRectPMinusOnePressure stokesRectReferenceCoord
  fun_prop

private theorem affinePressure_pullback (T : PoissonRectangle) (c : Fin 3 → ℝ) (x : V) :
    T.pullback (affinePressure T c) x = c 0 + c 1 * x 0 + c 2 * x 1 := by
  have hx : T.width ≠ 0 := T.width_pos.ne'
  have hy : T.height ≠ 0 := T.height_pos.ne'
  simp only [PoissonRectangle.pullback, affinePressure, stokesRectPMinusOnePressure,
    stokesRectReferenceCoord, PiLp.add_apply, PoissonRectangle.linearPart_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, PoissonRectangle.coordLower]
  field_simp
  ring

private theorem referenceP1_eq_affine (f : V → ℝ) (x : V) :
    poissonReferenceP1 f x = f (referenceTriangleVertex 0) +
      (f (referenceTriangleVertex 1) - f (referenceTriangleVertex 0)) * x 0 +
      (f (referenceTriangleVertex 2) - f (referenceTriangleVertex 0)) * x 1 := by
  simp [poissonReferenceP1, nodalInterp_apply, Fin.sum_univ_three, baryCoord]
  ring

set_option maxHeartbeats 2600000 in
-- Apply the affine change of variables to the volume error and the weak Hessian.
private theorem exists_affinePressure_cell_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : PoissonRectangle) (p : H[2,T.cell]),
      ∃ c : Fin 3 → ℝ, poissonTriangleDerivativeSq T.cell 0 (fn p - affinePressure T c) ≤
        C * T.size ^ 4 * poissonHessianSq p := by
  obtain ⟨A, hA, href⟩ := referenceP1_L2_error
  obtain ⟨B, hB, hhess⟩ := poissonHessian_tensorSq_le
  refine ⟨A ^ 2 * B / 16, by positivity, fun T p => ?_⟩
  obtain ⟨f, hf, hfc⟩ := poissonRectangle_H2_exists_continuous_representative T p
  let r := T.pullback f
  let c : Fin 3 → ℝ := ![r (referenceTriangleVertex 0),
    r (referenceTriangleVertex 1) - r (referenceTriangleVertex 0),
    r (referenceTriangleVertex 2) - r (referenceTriangleVertex 0)]
  refine ⟨c, ?_⟩
  let J := T.width / 2 * (T.height / 2)
  have hJ : 0 < J := by dsimp [J]; have := T.width_pos; have := T.height_pos; positivity
  have hpre := affinePreimage_eq_of_image_eq T.linearPart T.center T.image_ref
  have hm : MemSobolev f 2 2 T.cell volume := (memSobolev_fn p).congr_ae hf
  have hr : MemSobolev r 2 2 R volume := hpre ▸ memSobolev_comp_affine T.linearPart T.center hm
  have hrc : ContinuousOn r (closure (R : Set V)) := hpre ▸
    hfc.comp_affine_closure T.linearPart T.center
  have hpr : fn (T.h2Pullback p) =ᵐ[μ[R]] r := by
    have he := IsDiffeoOnWithBoundedJacobian.ae_comp_restrict
      (Ω' := affinePreimage T.linearPart T.center T.cell)
      (isDiffeoOnWithBoundedJacobian_affine T.linearPart T.center T.cell) hf
    rw [hpre] at he
    exact (T.fn_h2Pullback p).trans he
  let e := f - affinePressure T c
  have he : MemSobolev e 0 2 T.cell volume := (hm.mono_order (by decide)).sub
    ((affinePressure_contDiff T c).memSobolev_of_isBounded
      (Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)) 2)
  have heRef : MemSobolev (T.pullback e) 0 2 R volume :=
    hpre ▸ memSobolev_comp_affine T.linearPart T.center he
  have hep : T.pullback e = r - poissonReferenceP1 r := by
    funext x
    change r x - T.pullback (affinePressure T c) x = r x - poissonReferenceP1 r x
    rw [affinePressure_pullback, referenceP1_eq_affine]
    rfl
  have hvol := sobolevSeminorm_le_comp_affine_of_image _ _ T.image_ref he
  rw [rectangle_linearPart_det, abs_of_pos hJ, ← Real.sqrt_eq_rpow, pow_zero, one_mul] at hvol
  have hvol' := derivativeSq_le_of_seminorm_le heRef (Real.sqrt_nonneg _) hvol
  rw [Real.sq_sqrt hJ.le, hep] at hvol'
  have hfit := derivativeSq_le_of_seminorm_le hr hA (href r hr hrc)
  have hscale := poissonRectangle_hessian_le T p (T.h2Pullback p) (T.fn_h2Pullback p)
  have hfactor : J * (T.size ^ 2 / 4 * T.aspect) = T.size ^ 4 / 16 := by
    rw [← (rectangle_aspect_factors T).2, ← mul_div_assoc, mul_comm J,
      mul_div_cancel_right₀ _ hJ.ne']
    ring
  rw [triangleDerivativeSq_ae_eq (hf.sub (Filter.EventuallyEq.refl _ _))]
  calc
    _ ≤ J * poissonTriangleDerivativeSq R 0 (r - poissonReferenceP1 r) := hvol'
    _ ≤ J * (A ^ 2 * poissonTriangleDerivativeSq R 2 r) :=
      mul_le_mul_of_nonneg_left hfit hJ.le
    _ ≤ J * (A ^ 2 * (B * poissonHessianSq (T.h2Pullback p))) := by
      rw [← triangleDerivativeSq_ae_eq hpr]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hhess (T.h2Pullback p)) (sq_nonneg _)) hJ.le
    _ ≤ J * (A ^ 2 * (B * ((T.size ^ 2 / 4 * T.aspect) * poissonHessianSq p))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hscale hB) (sq_nonneg _)) hJ.le
    _ = _ := by
      rw [show J * (A ^ 2 * (B * ((T.size ^ 2 / 4 * T.aspect) * poissonHessianSq p))) =
        A ^ 2 * B * (J * (T.size ^ 2 / 4 * T.aspect)) * poissonHessianSq p by ring, hfactor]
      ring

section Assembly

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)

local notation "P" => StokesPressure Ω

/-- The assembled discontinuous affine pressure space in the physical mean-zero gauge. -/
abbrev stokesRectPhysicalPMinusOneMeanZero [IsFiniteMeasure μ[Ω]] :
    Submodule ℝ P :=
  stokesRectPhysicalPMinusOne M ⊓ stokesMeanZeroPressure Ω

/-- The assembled affine pressure space is finite dimensional. -/
theorem finiteDimensional_stokesRectPhysicalPMinusOne [Finite I] :
    FiniteDimensional ℝ (stokesRectPhysicalPMinusOne M) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Imposing mean zero retains finite dimensionality of the pressure carrier. -/
theorem finiteDimensional_stokesRectPhysicalPMinusOneMeanZero
    [Finite I] [IsFiniteMeasure μ[Ω]] :
    FiniteDimensional ℝ (stokesRectPhysicalPMinusOneMeanZero M) := by
  let : FiniteDimensional ℝ (stokesRectPhysicalPMinusOne M) :=
    finiteDimensional_stokesRectPhysicalPMinusOne M
  exact Submodule.finiteDimensional_of_le
    (inf_le_left : stokesRectPhysicalPMinusOneMeanZero M ≤ stokesRectPhysicalPMinusOne M)

/-- Assemble coefficients in the three zero-extended physical pressure shapes on each cell. -/
def stokesRectPhysicalPMinusOneReconstruct [Fintype I] (c : I → Fin 3 → ℝ) : P :=
  ∑ i, ∑ j, c i j • stokesRectPhysicalPressureBasis M i j

/-- The assembled local coefficients give an actual broken affine pressure. -/
theorem stokesRectPhysicalPMinusOneReconstruct_mem [Fintype I] (c : I → Fin 3 → ℝ) :
    stokesRectPhysicalPMinusOneReconstruct M c ∈ stokesRectPhysicalPMinusOne M := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (stokesRectPhysicalPressureBasis_mem M i j)

private theorem reconstruct_ae [Fintype I] (c : I → Fin 3 → ℝ) (i : I) :
    (stokesRectPhysicalPMinusOneReconstruct M c : V → ℝ) =ᵐ[μ[(M.cells i).cell]]
      affinePressure (M.cells i) (c i) := by
  classical
  let μ := μ[(M.cells i).cell]
  have hμ : μ ≤ μ[Ω] := Measure.restrict_mono (M.cell_le i) le_rfl
  have hb (k : I) (j : Fin 3) := (stokesRectPhysicalPressureBasis_ae M k j).filter_mono
    (ae_mono hμ)
  have hs (k : I) (j : Fin 3) :=
    (Lp.coeFn_smul (c k j) (stokesRectPhysicalPressureBasis M k j)).filter_mono (ae_mono hμ)
  have hin (k : I) := (Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin 3 => c k j • stokesRectPhysicalPressureBasis M k j)).filter_mono (ae_mono hμ)
  have hout := (Lp.coeFn_fun_finsetSum Finset.univ
    (fun k => ∑ j : Fin 3, c k j • stokesRectPhysicalPressureBasis M k j)).filter_mono (ae_mono hμ)
  filter_upwards [ae_restrict_mem (M.cells i).cell.isOpen.measurableSet,
    ae_all_iff.2 (fun k => ae_all_iff.2 (hb k)),
    ae_all_iff.2 (fun k => ae_all_iff.2 (hs k)), ae_all_iff.2 hin, hout]
    with x hx hbx hsx hix hox
  change (∑ k, ∑ j : Fin 3, c k j • stokesRectPhysicalPressureBasis M k j : P) x = _
  rw [hox, Finset.sum_eq_single i]
  · rw [hix i]
    unfold affinePressure
    rw [stokesRectPMinusOnePressure_eq_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsx i j, Pi.smul_apply, hbx i j, indicator_of_mem hx, smul_eq_mul]
    rfl
  · intro k _ hki
    have hnot : x ∉ ((M.cells k).cell : Set V) :=
      fun h => Set.disjoint_left.mp (M.pairwise_disjoint hki) h hx
    rw [hix k]
    exact Finset.sum_eq_zero fun j _ => by
      rw [hsx k j, Pi.smul_apply, hbx k j, indicator_of_notMem hnot, smul_zero]
  · simp

private abbrev restrictPressure (i : I) : P →L[ℝ] StokesPressure (M.cells i).cell :=
  Lp.monoMeasureL
    (Measure.restrict_mono (M.cell_le i) (le_refl (volume : Measure V)))

private abbrev restrictH2 (p : H[2,Ω]) (i : I) : H[2,(M.cells i).cell] :=
  restrictL ℝ basis 2 2 volume (M.cell_le i) p

private theorem hessianSq_sum [Fintype I] (p : H[2,Ω]) :
    ∑ i, poissonHessianSq (restrictH2 M p i) = poissonHessianSq p := by
  unfold poissonHessianSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [poissonRectanglePartition_LpTwo_sq_sum M.toPoissonRectanglePartition (topDeriv p a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : topDeriv (restrictH2 M p i) a = restrictPressure M i (topDeriv p a) := by
    apply Lp.ext
    exact (weakDeriv_restrictL (M.cell_le i) p a.val).trans
      (Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) (topDeriv p a)).symm
  rw [hi]

private theorem restricted_error_sq [Fintype I] (p : H[2,Ω]) (c : I → Fin 3 → ℝ) (i : I) :
    ‖restrictPressure M i (weakDeriv p 0 - stokesRectPhysicalPMinusOneReconstruct M c)‖ ^ 2 =
      poissonTriangleDerivativeSq (M.cells i).cell 0
        (fn (restrictH2 M p i) - affinePressure (M.cells i) (c i)) := by
  let T := M.cells i
  let v := restrictPressure M i (weakDeriv p 0 - stokesRectPhysicalPMinusOneReconstruct M c)
  have hsub := (Lp.coeFn_sub (weakDeriv p 0)
    (stokesRectPhysicalPMinusOneReconstruct M c)).filter_mono
    (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl))
  have hrep : (v : V → ℝ) =ᵐ[μ[T.cell]] fn (restrictH2 M p i) - affinePressure T (c i) :=
    (Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) _).trans
      (hsub.trans ((fn_restrictL (M.cell_le i) p).symm.sub (reconstruct_ae M c i)))
  have hm : MemSobolev (fn (restrictH2 M p i) - affinePressure T (c i)) 0 2 T.cell volume :=
    ((memSobolev_fn (restrictH2 M p i)).mono_order (by decide)).sub
      ((affinePressure_contDiff T (c i)).memSobolev_of_isBounded
        (M.triangulation.isBounded.subset (M.cell_le i)) 2)
  rw [poissonTriangleDerivativeSq_zero hm, ← eLpNorm_congr_ae hrep, ← Lp.norm_def]

set_option maxHeartbeats 3500000 in
-- Sum the physical local errors over the finite rectangular partition.
/-- The actual broken affine pressure space approximates arbitrary physical
$H^2$ pressures with second-order $L^2$ error in the longest edge. -/
theorem exists_stokesRectPhysicalPMinusOne_secondOrder_error_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens V} {J : Type*} [Fintype J] [Nonempty J]
      (N : PoissonRectangleQ1Mesh D J) (p : H[2,D]),
      ∃ q : stokesRectPhysicalPMinusOne N,
        ‖weakDeriv p 0 - (q : StokesPressure D)‖ ≤
          C * N.meshSize ^ 2 * Real.sqrt (poissonHessianSq p) := by
  obtain ⟨A, hA, hloc⟩ := exists_affinePressure_cell_error
  refine ⟨Real.sqrt A, Real.sqrt_nonneg _, fun {D J} _ _ N p => ?_⟩
  choose c hc using fun i : J => hloc (N.cells i) (restrictH2 N p i)
  let q := stokesRectPhysicalPMinusOneReconstruct N c
  refine ⟨⟨q, stokesRectPhysicalPMinusOneReconstruct_mem N c⟩, ?_⟩
  change ‖weakDeriv p 0 - q‖ ≤ Real.sqrt A * N.meshSize ^ 2 * Real.sqrt (poissonHessianSq p)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  have hp : 0 ≤ poissonHessianSq p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [poissonRectanglePartition_LpTwo_sq_sum N.toPoissonRectanglePartition,
    mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hp, ← pow_mul,
    ← hessianSq_sum N p, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖restrictPressure N i (weakDeriv p 0 - q)‖ ^ 2 ≤ _
  rw [restricted_error_sq N p c i]
  refine (hc i).trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((N.cells i).width_pos.le.trans (le_max_left _ _))
      (N.size_le_meshSize i) 4) hA

variable [IsFiniteMeasure μ[Ω]]

/-- The orthogonal projection to the broken affine space retains the
mean-zero gauge and is best in physical $L^2$. -/
theorem exists_stokesRectPhysicalPMinusOneMeanZero_bestApproximation [Finite I]
    (p : stokesMeanZeroPressure Ω) :
    ∃ q : stokesRectPhysicalPMinusOneMeanZero M, ∀ v : stokesRectPhysicalPMinusOne M,
      ‖(p : P) - (q : P)‖ ≤ ‖(p : P) - (v : P)‖ := by
  let S := stokesRectPhysicalPMinusOne M
  let : FiniteDimensional ℝ S := finiteDimensional_stokesRectPhysicalPMinusOne M
  let q := S.starProjection (p : P)
  have horth := S.starProjection_inner_eq_zero (p : P) (stokesConstantPressure Ω)
    (stokesConstantPressure_mem_rectPhysicalPMinusOne M)
  have hq : q ∈ stokesMeanZeroPressure Ω := by
    change ⟪stokesConstantPressure Ω, q⟫_ℝ = 0
    rw [real_inner_comm, inner_sub_right] at horth
    have hp : ⟪stokesConstantPressure Ω, (p : P)⟫_ℝ = 0 := p.property
    change ⟪stokesConstantPressure Ω, (p : P)⟫_ℝ - ⟪stokesConstantPressure Ω, q⟫_ℝ = 0 at horth
    linarith only [horth, hp]
  refine ⟨⟨q, S.starProjection_apply_mem _, hq⟩, fun v => ?_⟩
  change ‖(p : P) - S.starProjection (p : P)‖ ≤ ‖(p : P) - (v : P)‖
  rw [S.starProjection_minimal]
  exact ciInf_le ⟨0, fun _ ⟨t, ht⟩ => ht ▸ norm_nonneg _⟩ v

/-- In the physical mean-zero gauge the discontinuous affine pressure
approximation is second order for every $H^2$ pressure. -/
theorem exists_stokesRectPhysicalPMinusOneMeanZero_secondOrder_error_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens V} [IsFiniteMeasure μ[D]]
      {J : Type*} [Fintype J] [Nonempty J] (N : PoissonRectangleQ1Mesh D J)
      (p : H[2,D]), weakDeriv p 0 ∈ stokesMeanZeroPressure D →
      ∃ q : stokesRectPhysicalPMinusOneMeanZero N,
        ‖weakDeriv p 0 - (q : StokesPressure D)‖ ≤
          C * N.meshSize ^ 2 * Real.sqrt (poissonHessianSq p) := by
  obtain ⟨C, hC, hraw⟩ := exists_stokesRectPhysicalPMinusOne_secondOrder_error_le
  refine ⟨C, hC, fun {D} _ {J} _ _ N p hp => ?_⟩
  obtain ⟨v, hv⟩ := hraw N p
  obtain ⟨q, hq⟩ := exists_stokesRectPhysicalPMinusOneMeanZero_bestApproximation N
    ⟨weakDeriv p 0, hp⟩
  exact ⟨q, (hq v).trans hv⟩

end Assembly
end
end ElmanSilvesterWathen.Chapter03
