/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.StrongToWeak
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementPressure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PoiseuilleSquareTrace

/-!
# Elman, Silvester and Wathen, Chapter 8: Exact Poiseuille solutions for the rectangular elements

This module accompanies Chapter 8 of [elman2014finite]. On every physical rectangular cell both
Poiseuille velocity components are reproduced by the nine-node tensor interpolant.
-/

open Approximation MeasureTheory Set SobolevMultiIndex TopologicalSpace MvPolynomial
open scoped ENNReal ContDiff

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03

noncomputable section

local notation "V" => FlowSpace 2

private theorem rectangle_tensorInterpolate_of_pullback {k : ℕ}
    (T : PoissonRectangle) {axis : Fin (k + 1) → ℝ} (ha : Function.Injective axis)
    (f : V → ℝ) (p : MvPolynomial (Fin 2) ℝ) (hd : p.totalDegree ≤ k)
    (hp : T.pullback f = fun x => MvPolynomial.eval (fun j => x j) p) :
    T.tensorInterpolate axis f = f := by
  funext z
  let x := T.linearPart.symm (z - T.center)
  change poissonReferenceTensor axis (T.pullback f) x = f z
  rw [hp, poissonReferenceTensor_reproduces ha p hd x, ← congrFun hp x]
  simp [x, PoissonRectangle.pullback]

private theorem totalDegree_affineCoord_le (a b : ℝ) (i : Fin 2) :
    (C a * X i + C b : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans (max_le _ _)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp

/-- On every physical rectangular cell both Poiseuille velocity
components are reproduced by the nine-node tensor interpolant. -/
theorem poiseuilleVelocity_q2 (T : PoissonRectangle) (i : Fin 2) :
    T.tensorInterpolate q2Axis (fun x => poiseuilleVelocity x i) =
      fun x => poiseuilleVelocity x i := by
  fin_cases i
  · let p : MvPolynomial (Fin 2) ℝ := C 1 - (C (T.height / 2) * X 1 + C (T.center 1)) ^ 2
    apply rectangle_tensorInterpolate_of_pullback T q2Axis_injective _ p
    · dsimp [p]
      apply (totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (totalDegree_pow _ _).trans (by
        have h := totalDegree_affineCoord_le (T.height / 2) (T.center 1) 1
        omega)
    · funext x
      simp [p, PoissonRectangle.pullback, poiseuilleVelocity,
        planeVector_zero_coord, PoissonRectangle.linearPart_apply]
  · apply rectangle_tensorInterpolate_of_pullback T q2Axis_injective _ 0 (by simp)
    funext x
    simp [PoissonRectangle.pullback, poiseuilleVelocity, planeVector_one_coord]

/-- The physical bilinear interpolant reproduces the Poiseuille pressure
with its constant determined by zero traction at the right outlet. -/
theorem poiseuillePressure_q1 (T : PoissonRectangle) (ν : ℝ) :
    T.interpolate (poiseuilleFlow ν (2 * ν)).2 = (poiseuilleFlow ν (2 * ν)).2 := by
  let p : MvPolynomial (Fin 2) ℝ :=
    C (-2 * ν * (T.width / 2)) * X 0 + C (-2 * ν * T.center 0 + 2 * ν)
  apply rectangle_tensorInterpolate_of_pullback T q1Axis_injective _ p
    (totalDegree_affineCoord_le _ _ _)
  funext x
  simp [p, PoissonRectangle.pullback, poiseuilleFlow, PoissonRectangle.linearPart_apply]
  ring

/-- The coefficient in slot zero is the value at the cell centre. The
horizontal reference slope is minus viscosity times the cell width. -/
def poiseuillePressure_pminusOneCoord (T : PoissonRectangle) (ν : ℝ) : Fin 3 → ℝ :=
  ![(poiseuilleFlow ν (2 * ν)).2 T.center, -ν * T.width, 0]

private def rectangleLowerCorner (T : PoissonRectangle) : ℝ × ℝ :=
  (T.center 0 - T.width / 2, T.center 1 - T.height / 2)

/-- The same pressure is reproduced by the actual discontinuous affine
cell basis of (3.59). -/
theorem poiseuillePressure_pminusOne (T : PoissonRectangle) (ν : ℝ) (x : V) :
    ∑ j : Fin 3, poiseuillePressure_pminusOneCoord T ν j *
      stokesRectPMinusOneShape (T.center 0 - T.width / 2, T.center 1 - T.height / 2)
        T.width T.height j x =
        (poiseuilleFlow ν (2 * ν)).2 x := by
  simp only [stokesRectPMinusOneShape]
  rw [← stokesRectPMinusOnePressure_eq_sum]
  change (-2 * ν * T.center 0 + 2 * ν) +
    (-ν * T.width) * (2 * (x 0 - (T.center 0 - T.width / 2)) / T.width - 1) +
    0 * (2 * (x 1 - (T.center 1 - T.height / 2)) / T.height - 1) = -2 * ν * x 0 + 2 * ν
  rw [zero_mul, add_zero]
  field_simp [T.width_pos.ne']
  ring

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)

local notation "P" => StokesPressure Ω
local notation "μΩ" => volume.restrict (Ω : Set V)
local notation "L₂" =>
  fnL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)) 1 2 Ω volume

/-- The homogeneous-trace constraints are imposed on this cellwise $Q_2$
carrier when forming the mixed Galerkin space. -/
def stokesRectangleQ2VelocitySpace : Submodule ℝ (StokesVelocity Ω) where
  carrier := {u | ∀ i : I, ∀ j : Fin 2, ∃ f : V → ℝ,
    fn (u j) =ᵐ[volume.restrict ((M.cells i).cell : Set V)]
      (M.cells i).tensorInterpolate q2Axis f}
  zero_mem' := by
    intro i j
    have hz : fn (0 : SobolevEuclidean 2 1 2 Ω) =ᵐ[μΩ] 0 := SobolevMultiIndex.fn_zero
    have h := ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hz
    refine ⟨0, Filter.EventuallyEq.trans h ?_⟩
    filter_upwards with x
    simp [PoissonRectangle.tensorInterpolate, Function.comp_apply, poissonReferenceTensor,
      nodalInterp_apply, PoissonRectangle.pullback]
  add_mem' := by
    intro u v hu hv i j
    obtain ⟨a, ha⟩ := hu i j
    obtain ⟨b, hb⟩ := hv i j
    have h := ae_restrict_of_ae_restrict_of_subset (M.cell_le i)
      (SobolevMultiIndex.fn_add (u j) (v j))
    refine ⟨a + b, Filter.EventuallyEq.trans h ((ha.add hb).trans ?_)⟩
    apply Filter.EventuallyEq.of_eq
    funext x
    simp [PoissonRectangle.tensorInterpolate, PoissonRectangle.pullback, poissonReferenceTensor,
      nodalInterp_apply, smul_eq_mul, Finset.sum_add_distrib, mul_add]
  smul_mem' := by
    intro r u hu i j
    obtain ⟨a, ha⟩ := hu i j
    have h := ae_restrict_of_ae_restrict_of_subset (M.cell_le i)
      (SobolevMultiIndex.fn_smul r (u j))
    refine ⟨r • a, Filter.EventuallyEq.trans h ((ha.const_smul r).trans ?_)⟩
    apply Filter.EventuallyEq.of_eq
    funext x
    simp [PoissonRectangle.tensorInterpolate, PoissonRectangle.pullback, poissonReferenceTensor,
      nodalInterp_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- The continuous Poiseuille velocity belongs to the cellwise $Q_2$
carrier, and the physical Poiseuille pressure belongs to the assembled
continuous $Q_1$ pressure space. -/
theorem poiseuille_representable_q2q1 (ν : ℝ) (u : StokesVelocity Ω) (p : P)
    (hu : ∀ j : Fin 2, fn (u j) =ᵐ[μΩ] fun x => poiseuilleVelocity x j)
    (hp : (p : V → ℝ) =ᵐ[μΩ] (poiseuilleFlow ν (2 * ν)).2) :
    u ∈ stokesRectangleQ2VelocitySpace M ∧
      p ∈ M.q1Space.map (ContinuousLinearMap.toLinearMap L₂) := by
  constructor
  · intro i j
    exact ⟨_, (poiseuilleVelocity_q2 (M.cells i) j).symm ▸
      ae_restrict_of_ae_restrict_of_subset (M.cell_le i) (hu j)⟩
  · let f := (poiseuilleFlow ν (2 * ν)).2
    refine ⟨M.q1Interp f, M.q1Interp_mem f, ?_⟩
    apply Lp.ext
    change fn (M.q1Interp f) =ᵐ[μΩ] p
    refine (M.fn_q1Interp f).trans ?_
    refine Filter.EventuallyEq.trans ?_ hp.symm
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (M.triangulation.subset_iUnion_closedK hx)
    rw [M.glued_on_cell f (M.owner t) (M.triangle_in_cell t ht),
      poiseuillePressure_q1]

private theorem rectangleCell_isBounded (T : PoissonRectangle) :
    Bornology.IsBounded (T.cell : Set V) :=
  Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)

/-- The physical discontinuous affine pressure space of a rectangular mesh. -/
def stokesRectanglePMinusOneSpace : Submodule ℝ P :=
  stokesRectCellwisePMinusOne (stokesRectangleElementPartition M)
    (fun i => rectangleCell_isBounded (M.cells i))
    (fun i => rectangleLowerCorner (M.cells i))
    (fun i => (M.cells i).width) (fun i => (M.cells i).height)

variable [Finite I]

/-- The pressure representative also lies in the assembled discontinuous
$P_{-1}$ space. The local coefficients use physical cell geometry. -/
theorem poiseuille_representable_pminusOne (ν : ℝ) (p : P)
    (hp : (p : V → ℝ) =ᵐ[μΩ] (poiseuilleFlow ν (2 * ν)).2) :
    p ∈ stokesRectanglePMinusOneSpace M := by
  classical
  let _ := Fintype.ofFinite I
  let S := stokesRectangleElementPartition M
  let B (ij : I × Fin 3) :=
    stokesRectPMinusOneCellPressure S ij.1 (rectangleCell_isBounded (M.cells ij.1))
      (rectangleLowerCorner (M.cells ij.1)) (M.cells ij.1).width (M.cells ij.1).height ij.2
  let coeff (ij : I × Fin 3) := poiseuillePressure_pminusOneCoord (M.cells ij.1) ν ij.2
  let p' : P := ∑ ij, coeff ij • B ij
  have hmem : p' ∈ stokesRectCellwisePMinusOne S
      (fun i => rectangleCell_isBounded (M.cells i)) (fun i => rectangleLowerCorner (M.cells i))
      (fun i => (M.cells i).width) (fun i => (M.cells i).height) :=
    Submodule.sum_mem _ fun ij _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ij, rfl⟩)
  suffices heq : p' = p by rwa [← heq]
  apply Lp.ext
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun ij => coeff ij • B ij)).trans ?_
  have hB (ij : I × Fin 3) : (B ij : V → ℝ) =ᵐ[μΩ]
      ((M.cells ij.1).cell : Set V).indicator
        (stokesRectPMinusOneShape (rectangleLowerCorner (M.cells ij.1))
          (M.cells ij.1).width (M.cells ij.1).height ij.2) := by
    unfold B stokesRectPMinusOneCellPressure
    apply stokesCellPressureExtension_ae
  have hμ : ∀ᵐ x ∂μΩ, x ∈ ⋃ i, ((M.cells i).cell : Set V) := by
    filter_upwards [ae_restrict_of_ae M.ae_union,
      ae_restrict_mem Ω.isOpen.measurableSet] with x h hx
    exact h.mpr hx
  have hsmul := ae_all_iff.mpr (fun ij : I × Fin 3 => Lp.coeFn_smul (coeff ij) (B ij))
  filter_upwards [ae_all_iff.mpr hB, hsmul, hμ, hp] with x hxB hxs hx hp'
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  rw [Fintype.sum_prod_type, hp']
  have hi' : ∀ j ≠ i, x ∉ ((M.cells j).cell : Set V) := by
    intro j hj hxj
    exact Set.disjoint_left.mp (M.pairwise_disjoint hj) hxj hi
  rw [Finset.sum_eq_single i]
  · calc
      _ = ∑ j : Fin 3, coeff (i, j) *
          stokesRectPMinusOneShape (rectangleLowerCorner (M.cells i))
            (M.cells i).width (M.cells i).height j x := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hxs (i, j), Pi.smul_apply, smul_eq_mul, hxB (i, j)]
        rw [Set.indicator_of_mem hi]
      _ = _ := poiseuillePressure_pminusOne (M.cells i) ν x
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k _
    rw [hxs (j, k), Pi.smul_apply, smul_eq_mul, hxB (j, k)]
    rw [Set.indicator_of_notMem (hi' j hj), mul_zero]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

end
end ElmanSilvesterWathen.Chapter08

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03

noncomputable section

local notation "S" => squareStokesDomain
local notation "V" => FlowSpace 2
local notation "U" => StokesVelocity S
local notation "P" => StokesPressure S
local notation "μΩ" => volume.restrict (S : Set V)
local notation "Γ" => poiseuilleOutletᶜ
local notation "tr" => stokesBoundaryTrace S squareStokesTraceFamily Γ

/-- The velocity convection embedding on the square from its Sobolev extension. -/
def poiseuilleL4Embedding : NavierStokesL4Embedding S :=
  NavierStokesL4Embedding.ofExtensionTwo
    (squareStokes_isSobolevExtensionDomainAll.isSobolevExtensionDomain 2)

set_option maxHeartbeats 1600000 in
-- The trace and the actual Sobolev representatives occur in different weak spaces.
/-- The exact Poiseuille fields solve the weak mixed problem on the
square, with the physical inlet and wall traces and zero outlet traction. -/
theorem poiseuille_weakOnSquare (ν : ℝ) (hν : 0 < ν) :
    ∃ u : U, ∃ p : P,
      (∀ j : Fin 2, fn (u j) =ᵐ[μΩ] fun x => poiseuilleVelocity x j) ∧
      (p : V → ℝ) =ᵐ[μΩ] (poiseuilleFlow ν (2 * ν)).2 ∧
      (∀ j : Fin 2, (tr u j : V → ℝ) =ᵐ[squareStokesArclength.restrict Γ]
        fun x => poiseuilleData.wallVelocity x j) ∧
      IsWeakNavierStokesForLoad S poiseuilleL4Embedding tr (tr u) ν 0 u p := by
  have hUreg : ∀ j : Fin 2, ContDiff ℝ ∞ (fun x : V => poiseuilleVelocity x j) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have h : ContDiff ℝ ∞ (fun x : V => 1 - (x 1) ^ 2) :=
        contDiff_const.sub ((EuclideanSpace.proj (1 : Fin 2) : V →L[ℝ] ℝ).contDiff.pow 2)
      simpa only [poiseuilleVelocity, planeVector_zero_coord] using h
    · simpa only [poiseuilleVelocity, planeVector_one_coord] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : V => (0 : ℝ)))
  have hPreg : ContDiff ℝ ∞ ((poiseuilleFlow ν (2 * ν)).2) := by
    unfold poiseuilleFlow
    fun_prop
  obtain ⟨p₁, hp₁⟩ := SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 1) (p := 2)
    squareStokesBoundaryData.isBounded hPreg
  have hu (j : Fin 2) := SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 2) (p := 2)
    squareStokesBoundaryData.isBounded (hUreg j)
  choose u₂ hu₂ using hu
  let u := stokesVelocityOfH2 S u₂
  let p := weakDeriv p₁ 0
  have hu₁ (j : Fin 2) : fn (u j) =ᵐ[μΩ] fun x => poiseuilleVelocity x j := by
    simpa only [u, stokesVelocityOfH2_fn] using hu₂ j
  have hsteady : IsSteadyNavierStokes (StokesSurface.ofBoundaryData squareStokesBoundaryData)
      poiseuilleOutlet ν poiseuilleData.wallVelocity poiseuilleVelocity
      (poiseuilleFlow ν (2 * ν)).2 0 := by
    rw [squareStokesBoundaryData_surface]
    exact (example_8_1_1 ν hν).1
  have ht (j : Fin 2) :
      (tr u j : V → ℝ) =ᵐ[squareStokesArclength.restrict Γ]
        fun x => poiseuilleData.wallVelocity x j := by
    rw [stokesBoundaryTrace_apply]
    apply (poissonBoundaryTrace_ae_eq squareStokesTraceFamily Γ (u j)).trans
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae
      (squareStokesTraceFamily.traceL_ae_eq 2 ENNReal.ofNat_ne_top
        (u j) _ (hu₁ j) (hUreg j).continuous.continuousOn)) ?_
    exact hsteady.essential.mono fun x hx => congrArg (fun v : V => v j) hx
  have hF (j : Fin 2) :
      ((0 : Fin 2 → P) j : V → ℝ) =ᵐ[μΩ] fun x => (0 : V → V) x j := by
    change ⇑(0 : P) =ᵐ[μΩ] (0 : V → ℝ)
    exact Lp.coeFn_zero ℝ 2 μΩ
  have hw := isWeakNavierStokes_of_strong S squareStokesTraceFamily poiseuilleL4Embedding
    hsteady u₂ p₁ 0 (tr u) hu₂ hp₁ hF ht
  refine ⟨u, p, hu₁, hp₁, ht, ?_⟩
  have hload : navierStokesLoad S (0 : Fin 2 → P) = 0 := by
    simp [navierStokesLoad, Elliptic.load]
  simpa only [IsWeakNavierStokes, hload, u, p] using hw

variable {I : Type*} [Finite I]

private theorem iteratedFDeriv_comp_proj_zero {k : ℕ} (i : Fin 2) (f : ℝ → ℝ)
    (hf : ContDiff ℝ k f) (hz : ∀ t, iteratedDeriv k f t = 0) (x : V) :
    iteratedFDeriv ℝ k (fun y : V => f (y i)) x = 0 := by
  change iteratedFDeriv ℝ k (f ∘ EuclideanSpace.proj i) x = 0
  rw [(EuclideanSpace.proj i : V →L[ℝ] ℝ).iteratedFDeriv_comp_right hf x le_rfl]
  ext z
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hz]

private theorem poissonDerivativeSq_eq_zero_of_classical
    (D : Opens V) (k : ℕ) (f : V → ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x, iteratedFDeriv ℝ k f x = 0) :
    poissonTriangleDerivativeSq D k f = 0 := by
  have he := (hf.contDiffOn (s := (D : Set V))).hasWeakIteratedFDerivOn
    (μ := volume) (m := k) (by simp)
  have hzero : weakIteratedFDeriv k f D volume =ᵐ[volume.restrict (D : Set V)] 0 := by
    filter_upwards [(ae_restrict_iff' D.isOpen.measurableSet).mpr he.weakIteratedFDeriv_ae_eq]
      with x hx
    simp only [hx, hz, Pi.zero_apply]
  unfold poissonTriangleDerivativeSq sobolevSeminorm
  simp [eLpNorm_congr_ae hzero]

set_option maxHeartbeats 800000 in
-- The scalar derivatives are lifted to the weak Euclidean tensor seminorm.
/-- The third-order velocity seminorm and the second-order pressure
seminorm in (8.56) vanish for the exact Poiseuille fields. -/
theorem poiseuille_highDerivatives_zero (D : Opens V) (ν : ℝ) :
    (∀ i : Fin 2, poissonTriangleDerivativeSq D 3 (fun x => poiseuilleVelocity x i) = 0) ∧
      poissonTriangleDerivativeSq D 2 (poiseuilleFlow ν (2 * ν)).2 = 0 := by
  constructor
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [poiseuilleVelocity, planeVector_zero_coord]
      have hf : ContDiff ℝ ∞ (fun t : ℝ => 1 - t ^ 2) :=
        contDiff_const.sub (contDiff_id.pow 2)
      apply poissonDerivativeSq_eq_zero_of_classical D 3 _
        (hf.comp (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).contDiff)
      apply iteratedFDeriv_comp_proj_zero 1 (fun t : ℝ => 1 - t ^ 2) (hf.of_le (by simp))
      intro t
      rw [iteratedDeriv_const_sub (by decide : 0 < 3) (1 : ℝ)]
      norm_num [iteratedDeriv_neg, iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr]
    · simp only [poiseuilleVelocity, planeVector_one_coord]
      exact poissonDerivativeSq_eq_zero_of_classical D 3 _ contDiff_const (by simp)
  · change poissonTriangleDerivativeSq D 2 (fun x : V => -2 * ν * x 0 + 2 * ν) = 0
    have hf : ContDiff ℝ ∞ (fun t : ℝ => -2 * ν * t + 2 * ν) :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    apply poissonDerivativeSq_eq_zero_of_classical D 2 _
      (hf.comp (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff)
    apply iteratedFDeriv_comp_proj_zero 0 (fun t : ℝ => -2 * ν * t + 2 * ν) (hf.of_le (by simp))
    intro t
    rw [show (fun z : ℝ => -2 * ν * z + 2 * ν) =
      (fun z : ℝ => 2 * ν + (-2 * ν) * z) by funext z; ring,
      iteratedDeriv_const_add (by decide : 0 < 2),
      iteratedDeriv_const_mul_field]
    simp [iteratedDeriv_fun_id]

/-- The conforming $Q_2$ tests use homogeneous inlet and wall data. -/
def poiseuilleVelocityTests (M : PoissonRectangleQ1Mesh S I) : Submodule ℝ U :=
  stokesRectangleQ2VelocitySpace M ⊓ (tr).ker

/-- **Remark 8.6** of [elman2014finite]. The Poiseuille solution is an
exact Galerkin solution for both rectangular pairs on every conforming
mesh. The exact velocity is a discrete lift, and the homogeneous velocity
correction vanishes. Pressure is fixed by the outlet traction. -/
theorem remark_8_6 (M : PoissonRectangleQ1Mesh S I) (ν : ℝ) (hν : 0 < ν) :
    let Q := M.q1Space.map (fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      1 2 S volume).toLinearMap
    let D := stokesRectanglePMinusOneSpace M
    let X := poiseuilleVelocityTests M
    ∃ u : U, ∃ p : P, ∃ hpQ : p ∈ Q, ∃ hpD : p ∈ D,
      (∀ j : Fin 2, fn (u j) =ᵐ[μΩ] fun x => poiseuilleVelocity x j) ∧
      (p : V → ℝ) =ᵐ[μΩ] (poiseuilleFlow ν (2 * ν)).2 ∧
      u ∈ stokesRectangleQ2VelocitySpace M ∧
      (∀ j : Fin 2, (tr u j : V → ℝ) =ᵐ[squareStokesArclength.restrict Γ]
        fun x => poiseuilleData.wallVelocity x j) ∧
      IsDiscreteNavierStokes S poiseuilleL4Embedding 0 ν u (0 : X) ⟨p, hpQ⟩ ∧
      IsDiscreteNavierStokes S poiseuilleL4Embedding 0 ν u (0 : X) ⟨p, hpD⟩ := by
  intro Q D X
  obtain ⟨u, p, hu, hp, ht, hw⟩ := poiseuille_weakOnSquare ν hν
  obtain ⟨hq2, hq1⟩ := poiseuille_representable_q2q1 M ν u p hu hp
  have hd := poiseuille_representable_pminusOne M ν p hp
  have hX : X ≤ (tr).ker := inf_le_right
  refine ⟨u, p, hq1, hd, hu, hp, hq2, ht, ?_, ?_⟩
  · apply IsDiscreteNavierStokes.of_weak S poiseuilleL4Embedding hX
    simpa only [Submodule.coe_zero, add_zero] using hw
  · apply IsDiscreteNavierStokes.of_weak S poiseuilleL4Embedding hX
    simpa only [Submodule.coe_zero, add_zero] using hw

end
end ElmanSilvesterWathen.Chapter08
