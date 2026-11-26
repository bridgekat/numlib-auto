/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodEdgeTests
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularQ2PatchEnergy

/-! # Shape-uniform energy bounds for triangle midpoint tests -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

variable {Ω : Opens V} (T : Triangulation Ω)

private def triangleRestrict (i : T.elems) :
    H[Ω] →L[ℝ] H[T.Kopens i] :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (T.Kopens_le i)

private def restrictComponent (i : T.elems) (a : Fin 2) :
    StokesVelocity Ω →L[ℝ] H[T.Kopens i] :=
  (triangleRestrict T i).comp (PiLp.proj 2 (fun _ : Fin 2 => H[Ω]) a)

private theorem gradNorm_sq_eq_sum (u : H[Ω]) :
    gradNorm u ^ 2 = ∑ i, gradNorm (triangleRestrict T i u) ^ 2 := by
  rw [← poissonTriangleDerivativeSq_one, triangleDerivativeSq_eq_sum T (memSobolev_fn u)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← poissonTriangleDerivativeSq_one]
  exact triangleDerivativeSq_ae_eq (fn_restrictL (T.Kopens_le i) u).symm

private theorem energy_eq_sum_gradNorm (u : StokesVelocity Ω) :
    stokesVelocityForm Ω u u = ∑ i, ∑ a, gradNorm (restrictComponent T i a u) ^ 2 := by
  simp only [stokesVelocityForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq,
    gradNorm_sq_eq_sum T]
  rw [Finset.sum_comm]
  rfl

private theorem gradNorm_sum_le {D : Opens V} {E : Type*} (s : Finset E) (v : E → H[D]) :
    gradNorm (∑ e ∈ s, v e) ≤ ∑ e ∈ s, gradNorm (v e) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      have hz : gradNorm (0 : H[D]) ^ 2 = 0 := by
        rw [← Elliptic.dirichletForm_self_eq_gradNorm_sq, map_zero]
      nlinarith only [hz, gradNorm_nonneg (0 : H[D])]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (gradNorm_add_le _ _).trans (add_le_add_right ih _)

private theorem gradNorm_sum_sq_le {D : Opens V} {E : Type*} [Fintype E]
    (s : Finset E) (N : ℕ) (hN : s.card ≤ N) (v : E → H[D])
    (hv : ∀ e ∉ s, v e = 0) (c : E → ℝ) :
    gradNorm (∑ e, c e • v e) ^ 2 ≤ (N : ℝ) * ∑ e, c e ^ 2 * gradNorm (v e) ^ 2 := by
  classical
  have hz : gradNorm (0 : H[D]) = 0 := by
    have hz' : gradNorm (0 : H[D]) ^ 2 = 0 := by
      rw [← Elliptic.dirichletForm_self_eq_gradNorm_sq, map_zero]
    nlinarith only [hz', gradNorm_nonneg (0 : H[D])]
  rw [← Finset.sum_subset s.subset_univ (fun e _ he => by simp only [hv e he, smul_zero])]
  have h := (sq_le_sq₀ (gradNorm_nonneg _) (Finset.sum_nonneg fun _ _ => gradNorm_nonneg _)).2
    (gradNorm_sum_le s fun e => c e • v e)
  refine h.trans ((sq_sum_le_card_mul_sum_sq (s := s)
    (f := fun e => gradNorm (c e • v e))).trans ?_)
  simp only [gradNorm_smul, mul_pow, sq_abs]
  rw [← Finset.sum_subset s.subset_univ (fun e _ he => by
    rw [hv e he, hz, zero_pow (by decide : 2 ≠ 0), mul_zero])]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Cellwise overlap bounds the viscous energy of a weighted sum of tests
using only their individual energies and the number meeting a given cell. -/
theorem stokesTriangle_patchEnergy_sum_le {E : Type*} [Fintype E]
    (s : T.elems → Finset E) (N : ℕ) (hN : ∀ i, (s i).card ≤ N)
    (u : E → StokesVelocity Ω)
    (hlocal : ∀ i e, e ∉ s i → ∀ a,
      fn (u e a) =ᵐ[volume.restrict (T.K i)] 0)
    (B : ℝ) (hB : ∀ e, stokesVelocityForm Ω (u e) (u e) ≤ B) (c : E → ℝ) :
    stokesVelocityForm Ω (∑ e, c e • u e) (∑ e, c e • u e) ≤
      ((N : ℝ) * B) * ∑ e, c e ^ 2 := by
  rw [energy_eq_sum_gradNorm T]
  have hl (i : T.elems) (a : Fin 2) :
      gradNorm (restrictComponent T i a (∑ e, c e • u e)) ^ 2 ≤
        (N : ℝ) * ∑ e, c e ^ 2 * gradNorm (restrictComponent T i a (u e)) ^ 2 := by
    rw [map_sum]
    simp only [map_smul]
    refine gradNorm_sum_sq_le (s i) N (hN i) _ (fun e he => ?_) c
    apply ext_of_fn_ae_eq
    exact ((fn_restrictL (T.Kopens_le i) (u e a)).trans (hlocal i e he a)).trans fn_zero.symm
  calc
    _ ≤ ∑ i, ∑ a : Fin 2, (N : ℝ) *
        ∑ e, c e ^ 2 * gradNorm (restrictComponent T i a (u e)) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => hl i a
    _ = ∑ i, ∑ a : Fin 2, ∑ e, (N : ℝ) *
        (c e ^ 2 * gradNorm (restrictComponent T i a (u e)) ^ 2) := by
      simp only [Finset.mul_sum]
    _ = ∑ e, (N : ℝ) * (c e ^ 2 * stokesVelocityForm Ω (u e) (u e)) := by
      simp only [energy_eq_sum_gradNorm T, Finset.mul_sum]
      calc
        _ = ∑ i, ∑ e, ∑ a : Fin 2, (N : ℝ) *
            (c e ^ 2 * gradNorm (restrictComponent T i a (u e)) ^ 2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ ((N : ℝ) * B) * ∑ e, c e ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      calc
        _ ≤ (N : ℝ) * (c e ^ 2 * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB e) (sq_nonneg _))
            (Nat.cast_nonneg _)
        _ = _ := by ring

namespace StokesTriangleInteriorEdge

variable {T} (e : StokesTriangleInteriorEdge T)

/-- The sum of the two physical determinant factors. -/
def weight : ℝ := stokesTriangleTwiceArea T e.left + stokesTriangleTwiceArea T e.right

/-- The normalizing weight is positive for every whole interior side. -/
theorem weight_pos : 0 < e.weight :=
  add_pos (stokesTriangleTwiceArea_pos T _) (stokesTriangleTwiceArea_pos T _)

/-- Scale the directed midpoint velocity by the inverse square root of the two-cell area factor. -/
def normalizedMidpointVelocity (hfront : T.FrontierSubsetEdges) (direction : V) :
    stokesTriangleP2Velocity T hfront :=
  (Real.sqrt e.weight)⁻¹ • e.midpointVelocity hfront direction

/-- The length-scaled midpoint test divided by the square root of the two-cell area factor. -/
def normalizedTest (hfront : T.FrontierSubsetEdges) : stokesTriangleP2Velocity T hfront :=
  e.normalizedMidpointVelocity hfront e.tangent

/-- The signed pressure moment for the normalized test. -/
theorem normalizedTest_row (hfront : T.FrontierSubsetEdges) (w : T.polySpace 2 1) :
    stokesPressureForm Ω (weakDeriv (w : H[Ω]) 0) (e.normalizedTest hfront) =
      Real.sqrt e.weight / 6 * (T.polySpaceRep 2 w (e.left.val e.leftStart) -
        T.polySpaceRep 2 w (e.left.val e.leftEnd)) := by
  change stokesPressureForm Ω (weakDeriv (w : H[Ω]) 0)
    ((Real.sqrt e.weight)⁻¹ • (e.test hfront).val) = _
  rw [map_smul, smul_eq_mul, e.test_row]
  change (Real.sqrt e.weight)⁻¹ * (e.weight / 6 * _) = _
  have hs : Real.sqrt e.weight ≠ 0 := (Real.sqrt_pos.2 e.weight_pos).ne'
  have hm := Real.sq_sqrt e.weight_pos.le
  field_simp [hs]
  rw [hm]

private theorem normalizedMidpointVelocity_component (hfront : T.FrontierSubsetEdges)
    (direction : V) (a : Fin 2) :
    (e.normalizedMidpointVelocity hfront direction).val a =
      ((Real.sqrt e.weight)⁻¹ * direction a) • (e.hat hfront).val := by
  change (Real.sqrt e.weight)⁻¹ • (direction a • (e.hat hfront).val) = _
  rw [smul_smul]

/-- The normalized directed midpoint velocity vanishes off its two incident cells. -/
theorem normalizedMidpointVelocity_ae_zero (hfront : T.FrontierSubsetEdges) (direction : V)
    (i : T.elems) (hi : i ≠ e.left) (hj : i ≠ e.right) (a : Fin 2) :
    fn ((e.normalizedMidpointVelocity hfront direction).val a)
      =ᵐ[volume.restrict (T.K i)] 0 := by
  rw [e.normalizedMidpointVelocity_component]
  refine ((fn_smul _ _).filter_mono
    (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))).trans ?_
  exact (e.hat_ae_zero hfront i hi hj).mono fun x hx => by simp [hx]

/-- Each normalized tangential test vanishes off the two physical incident cells. -/
theorem normalizedTest_ae_zero (hfront : T.FrontierSubsetEdges) (i : T.elems)
    (hi : i ≠ e.left) (hj : i ≠ e.right) (a : Fin 2) :
    fn ((e.normalizedTest hfront).val a) =ᵐ[volume.restrict (T.K i)] 0 :=
  e.normalizedMidpointVelocity_ae_zero hfront e.tangent i hi hj a

private theorem integral_derivative_bound (hfront : T.FrontierSubsetEdges) (direction : V)
    (i : T.elems) (a b : Fin 3)
    (hh : fn (e.hat hfront).val =ᵐ[volume.restrict (T.K i)]
      stokesTriangleMidpointShape T i a b)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hshape : ‖direction‖ * ‖(T.linearPart i).symm.toContinuousLinearMap‖ ≤ ρ)
    (j k : Fin 2) :
    ‖weakDeriv (restrictComponent T i j (e.normalizedMidpointVelocity hfront direction).val)
      (MultiIndexLE.single k)‖ ^ 2 ≤
      (16 * ρ / Real.sqrt e.weight) ^ 2 * volume.real (T.K i) := by
  let X := T.Kopens i
  let u := (e.normalizedMidpointVelocity hfront direction).val
  let v := restrictComponent T i j u
  let h := (Real.sqrt e.weight)⁻¹ * direction j
  let f := stokesTriangleMidpointShape T i a b
  have hs : ContDiff ℝ 1 f :=
    (contDiff_const (c := (4 : ℝ))).mul
      ((stokesTriangleLocalBarycentric_contDiff T i a).mul
        (stokesTriangleLocalBarycentric_contDiff T i b))
  have hu : fn v =ᵐ[volume.restrict (T.K i)] fun x => h * f x := by
    refine (fn_restrictL (T.Kopens_le i) (u j)).trans ?_
    dsimp only [u]
    rw [e.normalizedMidpointVelocity_component]
    exact ((fn_smul _ _).filter_mono
      (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))).trans
        (hh.mono fun _ hx => congrArg (h * ·) hx)
  have hd := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn X
    ((contDiff_const (c := h)).mul hs).contDiffOn hu k
  let g := weakDeriv v (MultiIndexLE.single k)
  have hder : ∀ᵐ x ∂volume.restrict (T.K i), g x ^ 2 ≤ (16 * ρ / Real.sqrt e.weight) ^ 2 := by
    filter_upwards [hd, ae_restrict_mem (T.isOpen_K i).measurableSet] with x hx hxK
    have hf := (hs.differentiable (by decide) x).hasFDerivAt
    rw [hx, (hf.const_mul h).fderiv, smul_apply, smul_eq_mul]
    have hr := Real.sqrt_pos.2 e.weight_pos
    have hφ : ‖fderiv ℝ f x (EuclideanSpace.single k 1)‖ ≤
        16 * ‖(T.linearPart i).symm.toContinuousLinearMap‖ := by
      refine ((fderiv ℝ f x).le_opNorm _).trans ?_
      rw [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
      exact stokesTriangleMidpointShape_fderiv_norm_le T i a b hxK
    rw [← sq_abs (h * _)]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).2
    rw [abs_mul]
    have hj : |h| ≤ (Real.sqrt e.weight)⁻¹ * ‖direction‖ := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le direction j) (inv_nonneg.mpr hr.le)
    calc
      _ ≤ ((Real.sqrt e.weight)⁻¹ * ‖direction‖) *
          (16 * ‖(T.linearPart i).symm.toContinuousLinearMap‖) :=
        mul_le_mul hj hφ (abs_nonneg _) (by positivity)
      _ = (16 / Real.sqrt e.weight) *
          (‖direction‖ * ‖(T.linearPart i).symm.toContinuousLinearMap‖) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hshape
        (by positivity : 0 ≤ 16 / Real.sqrt e.weight)).trans_eq (by ring)
  change ‖g‖ ^ 2 ≤ _
  rw [L2.norm_sq_eq_integral_sq]
  let : IsFiniteMeasure (volume.restrict (T.K i)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (T.K_subset_closedK i)).trans_lt (T.isCompact_closedK i).measure_lt_top
  have hIntegrable : Integrable (fun x => g x ^ 2) (volume.restrict (T.K i)) := by
    simp only [pow_two]
    change Integrable ((g : V → ℝ) * (g : V → ℝ)) _
    exact (Lp.memLp g).integrable_mul (Lp.memLp g)
  calc
    _ ≤ ∫ _ : V, (16 * ρ / Real.sqrt e.weight) ^ 2 ∂volume.restrict (T.K i) :=
      integral_mono_ae hIntegrable (integrable_const _) hder
    _ = _ := by rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, mul_comm]

private theorem localEnergy_le (hfront : T.FrontierSubsetEdges) (direction : V)
    (i : T.elems) (a b : Fin 3)
    (hh : fn (e.hat hfront).val =ᵐ[volume.restrict (T.K i)]
      stokesTriangleMidpointShape T i a b)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hshape : ‖direction‖ * ‖(T.linearPart i).symm.toContinuousLinearMap‖ ≤ ρ) :
    (∑ j, gradNorm (restrictComponent T i j
      (e.normalizedMidpointVelocity hfront direction).val) ^ 2) ≤
      512 * ρ ^ 2 * (stokesTriangleTwiceArea T i / e.weight) := by
  simp_rw [← Elliptic.dirichletForm_self_eq_gradNorm_sq, Elliptic.dirichletForm_self_eq]
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
    e.integral_derivative_bound hfront direction i a b hh hρ hshape j k).trans_eq ?_
  simp only [Fin.sum_univ_two, stokesTriangleTwiceArea_eq_measure, div_pow,
    Real.sq_sqrt e.weight_pos.le]
  ring

/-- A bound on the direction length times the inverse chart norm on each incident
cell bounds the viscous energy of the normalized directed midpoint velocity. -/
theorem normalizedMidpointVelocity_energy_le (hfront : T.FrontierSubsetEdges) (direction : V)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hleft : ‖direction‖ * ‖(T.linearPart e.left).symm.toContinuousLinearMap‖ ≤ ρ)
    (hright : ‖direction‖ * ‖(T.linearPart e.right).symm.toContinuousLinearMap‖ ≤ ρ) :
    stokesVelocityForm Ω (e.normalizedMidpointVelocity hfront direction).val
      (e.normalizedMidpointVelocity hfront direction).val ≤ 512 * ρ ^ 2 := by
  classical
  rw [energy_eq_sum_gradNorm T]
  rw [← Finset.sum_subset (Finset.subset_univ ({e.left, e.right} : Finset T.elems))]
  · rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using e.ne_cells),
      Finset.sum_singleton]
    refine (add_le_add
      (e.localEnergy_le hfront direction _ _ _ (e.hat_ae_left hfront) hρ hleft)
      (e.localEnergy_le hfront direction _ _ _ (e.hat_ae_right hfront) hρ hright)).trans_eq ?_
    rw [← mul_add, ← add_div]
    change 512 * ρ ^ 2 * (e.weight / e.weight) = _
    rw [div_self e.weight_pos.ne', mul_one]
  · intro i _ hi
    refine Finset.sum_eq_zero fun a _ => ?_
    have hz : restrictComponent T i a (e.normalizedMidpointVelocity hfront direction).val = 0 := by
      apply ext_of_fn_ae_eq
      refine (fn_restrictL (T.Kopens_le i) _).trans ?_
      exact (e.normalizedMidpointVelocity_ae_zero hfront direction i (fun h => hi (by simp [h]))
        (fun h => hi (by simp [h])) a).trans fn_zero.symm
    rw [hz, ← Elliptic.dirichletForm_self_eq_gradNorm_sq, map_zero]

/-- A bound on the edge length times the inverse chart norm on each incident
cell bounds the viscous energy of the normalized tangential test. -/
theorem normalizedTest_energy_le (hfront : T.FrontierSubsetEdges)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hleft : ‖e.tangent‖ * ‖(T.linearPart e.left).symm.toContinuousLinearMap‖ ≤ ρ)
    (hright : ‖e.tangent‖ * ‖(T.linearPart e.right).symm.toContinuousLinearMap‖ ≤ ρ) :
    stokesVelocityForm Ω (e.normalizedTest hfront).val (e.normalizedTest hfront).val ≤
      512 * ρ ^ 2 :=
  e.normalizedMidpointVelocity_energy_le hfront e.tangent hρ hleft hright

end StokesTriangleInteriorEdge

end

end ElmanSilvesterWathen.Chapter03
