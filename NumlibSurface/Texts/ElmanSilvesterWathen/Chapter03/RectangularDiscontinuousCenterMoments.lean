/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2PatchEnergy
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousPressureExpansion
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleBounds

/-!
# Elman, Silvester and Wathen, Chapter 3: Center tests for discontinuous affine pressures

This module accompanies Chapter 3 of [elman2014finite]. The assembled center shape restricts to its
cell bubble or to zero.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)

local notation "Xh" => stokesRectangleQ2VelocitySpace M

omit [Fintype I] in
open Classical in
/-- The assembled center shape restricts to its cell bubble or to zero. -/
theorem stokesRectCenterComponent_restriction (j i : I) :
    fn (poissonRectangleRestrictH1 M i
      (M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j)))) =ᵐ[
        volume.restrict ((M.cells i).cell : Set V)]
      (if i = j then poissonRectangleBubble (M.cells i) none else 0) := by
  classical
  let f := stokesRectCenterNodalData (M.cells j)
  have h : fn (M.tensorInterp G₂ f) =ᵐ[volume.restrict ((M.cells i).cell : Set V)]
      M.tensorGlued G₂ f :=
    ae_restrict_of_ae_restrict_of_subset (M.cell_le i) (M.fn_tensorInterp G₂ f)
  exact (fn_restrictL (M.cell_le i) _).trans (h.trans
    ((ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono fun _ hx =>
      stokesRectCenterNodalData_glued_on_cell M j i (subset_closure hx)))

omit [Fintype I] in
/-- The assembled center shape has energy bounded by its cell aspect ratio. -/
theorem stokesRectCenterComponent_gradNorm_sq_le [Finite I] (j : I) :
    gradNorm (M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j))) ^ 2 ≤
      (256 / 45) * (M.cells j).aspect := by
  classical
  let _ := Fintype.ofFinite I
  rw [← poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition,
    Finset.sum_eq_single j]
  · change gradNorm (poissonRectangleRestrictH1 M j
      (M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j)))) ^ 2 ≤ _
    apply poissonRectangleBubble_center_energy_le_aspect
    simpa only [ite_true] using stokesRectCenterComponent_restriction M j j
  · intro i _ hi
    have h := stokesRectCenterComponent_restriction M j i
    rw [ite_eq_right hi] at h
    have hz := ext_of_fn_ae_eq (h.trans fn_zero.symm)
    change gradNorm (poissonRectangleRestrictH1 M i
      (M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j)))) ^ 2 = 0
    rw [hz, ← Elliptic.dirichletForm_self_eq_gradNorm_sq, map_zero]
  · simp

private theorem slope_area_le (T : PoissonRectangle) {ρ : ℝ} (hρ : T.aspect ≤ ρ)
    (x y : ℝ) :
    2 * ((T.width * T.height) * (x ^ 2 + y ^ 2)) ≤
      (81 / 32) * ρ * (((8 / 9) * T.height * x) ^ 2 + ((8 / 9) * T.width * y) ^ 2) := by
  have hw : T.width ≤ ρ * T.height :=
    (div_le_iff₀ T.height_pos).mp ((le_max_left _ _).trans hρ)
  have hh : T.height ≤ ρ * T.width :=
    (div_le_iff₀ T.width_pos).mp ((le_max_right _ _).trans hρ)
  have hx := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw T.height_pos.le) (sq_nonneg x)
  have hy := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh T.width_pos.le) (sq_nonneg y)
  nlinarith only [hx, hy]

set_option maxHeartbeats 4500000 in
-- The assembled velocity and pressure expansions use both coordinate and cell indices.
/-- The actual homogeneous center-node tests bound the L² part of a
discontinuous affine pressure orthogonal to the cell constants, uniformly
in the number and sizes of the rectangles. -/
theorem stokesRectDiscontinuous_centerMoment_bound
    {ρ α : ℝ} (hρ : 1 ≤ ρ) (hα : 0 < α) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (hcoer : ∀ v ∈ stokesZeroBoundaryVelocity Ω,
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (p : StokesPressure Ω) (hp : p ∈ stokesRectPhysicalPMinusOne M) :
    ‖p - stokesRectanglePZeroProjection M p‖ ≤
      Real.sqrt (((81 / 32) * ρ) * (2 * ((256 / 45) * ρ) / α)) *
        ‖(stokesPressureForm Ω p).comp (stokesRectangleQ2VelocitySpace M).subtypeL‖ := by
  classical
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  rw [← stokesRectPhysicalPressureExpansion_range M] at hp
  obtain ⟨c, rfl⟩ := hp
  let p := stokesRectPhysicalPressureExpansion M c
  let v (e : I × Fin 2) := (stokesRectDiscontinuousAssembledCellRows M e.1 e.2).choose
  let w (j : I) := M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j))
  have hv (e : I × Fin 2) :
      (v e : StokesVelocity Ω) = PiLp.single 2 e.2 (w e.1) := by
    apply PiLp.ext
    intro a
    rw [(stokesRectDiscontinuousAssembledCellRows M e.1 e.2).choose_spec.1 a]
    by_cases h : a = e.2
    · subst a
      rw [ite_eq_left rfl, PiLp.single_eq_same]
    · rw [ite_eq_right h, PiLp.single_eq_of_ne 2 h]
  let u (e : I × Fin 2) : Xh := ⟨v e, fun a =>
    ⟨(stokesRectDiscontinuousAssembledCellRows M e.1 e.2).choose_spec.2.1 a, (v e).property a⟩⟩
  let b (e : I × Fin 2) := stokesPressureForm Ω p (u e)
  let s (i : I) : Finset (I × Fin 2) := Finset.univ.image (Prod.mk i)
  have hN (i : I) : (s i).card ≤ 2 := Finset.card_image_le.trans_eq (by simp)
  have hloc (i : I) (e : I × Fin 2) (he : e ∉ s i) (a : Fin 2) :
      poissonRectangleRestrictH1 M i ((u e : StokesVelocity Ω) a) = 0 := by
    change poissonRectangleRestrictH1 M i ((v e : StokesVelocity Ω) a) = 0
    rw [hv]
    by_cases h : a = e.2
    · subst a
      rw [PiLp.single_eq_same]
      apply ext_of_fn_ae_eq
      have hi : i ≠ e.1 := fun hi => he (Finset.mem_image.mpr
        ⟨e.2, Finset.mem_univ _, Prod.ext hi rfl⟩)
      have hw := stokesRectCenterComponent_restriction M e.1 i
      rw [ite_eq_right hi] at hw
      exact hw.trans fn_zero.symm
    · rw [PiLp.single_eq_of_ne 2 h]
      exact (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i)).map_zero
  have hB (e : I × Fin 2) : stokesVelocityForm Ω (u e) (u e) ≤ (256 / 45) * ρ := by
    change stokesVelocityForm Ω (v e) (v e) ≤ _
    rw [hv, stokesVelocityForm_single, ite_eq_left rfl, Elliptic.dirichletForm_self_eq_gradNorm_sq]
    exact (stokesRectCenterComponent_gradNorm_sq_le M e.1).trans
      (mul_le_mul_of_nonneg_left (ha e.1) (by norm_num))
  have hmoment :=
    stokesRectangle_pressureMoments_sq_le Xh u hα (by positivity : 0 ≤ 2 * ((256 / 45) * ρ))
      (fun v => hcoer v (fun a => (v.property a).2))
      (fun d => stokesRectangle_patchEnergy_sum_le M s 2 hN
        (fun e => (u e : StokesVelocity Ω)) hloc _ hB d) p
  have hrow (j : I) (a : Fin 2) :
      b (j, a) = -(∑ d, c j d *
        stokesRectPMinusOneDivergenceTranspose (M.cells j).width (M.cells j).height a d) := by
    change stokesPressureForm Ω (stokesRectPhysicalPressureExpansion M c) (v (j, a)) = _
    rw [stokesRectPhysicalPressureExpansion_pairing, ← Finset.sum_neg_distrib]
    have h (i : I) (d : Fin 3) :
        stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i d) (v (j, a)) =
          -(if i = j then
            stokesRectPMinusOneDivergenceTranspose (M.cells j).width (M.cells j).height a d
          else 0) :=
      neg_eq_iff_eq_neg.mp
        ((stokesRectDiscontinuousAssembledCellRows M j a).choose_spec.2.2.2 i d)
    simp only [h]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, mul_neg]
    · intro i _ hi
      simp only [ite_eq_right hi, neg_zero, mul_zero, Finset.sum_const_zero]
    · simp
  have hrow₀ (i : I) : b (i, 0) = -((8 / 9) * (M.cells i).height * c i 1) := by
    rw [hrow, stokesRectPMinusOneDivergenceTranspose_eq
      (M.cells i).width_pos (M.cells i).height_pos]
    simp only [Fin.sum_univ_three]
    change -(c i 0 * 0 + c i 1 * ((8 / 9) * (M.cells i).height) + c i 2 * 0) = _
    ring
  have hrow₁ (i : I) : b (i, 1) = -((8 / 9) * (M.cells i).width * c i 2) := by
    rw [hrow, stokesRectPMinusOneDivergenceTranspose_eq
      (M.cells i).width_pos (M.cells i).height_pos]
    simp only [Fin.sum_univ_three]
    change -(c i 0 * 0 + c i 1 * 0 + c i 2 * ((8 / 9) * (M.cells i).width)) = _
    ring
  have hsl := stokesRectPhysicalPressureExpansion_slopeNorm_sq_le M c
  rw [Finset.mul_sum] at hsl
  have hs : ‖p - stokesRectanglePZeroProjection M p‖ ^ 2 ≤
      (((81 / 32) * ρ) * (2 * ((256 / 45) * ρ) / α)) *
        ‖(stokesPressureForm Ω p).comp (stokesRectangleQ2VelocitySpace M).subtypeL‖ ^ 2 := by
    refine hsl.trans ?_
    calc
      _ ≤ ∑ i, ((81 / 32) * ρ) * (b (i, 0) ^ 2 + b (i, 1) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa only [hrow₀, hrow₁, neg_sq] using slope_area_le (M.cells i) (ha i) (c i 1) (c i 2)
      _ = ((81 / 32) * ρ) * ∑ e, b e ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        simp only [Fin.sum_univ_two]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hmoment (by positivity)).trans_eq (by ring)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hs

end

end ElmanSilvesterWathen.Chapter03
