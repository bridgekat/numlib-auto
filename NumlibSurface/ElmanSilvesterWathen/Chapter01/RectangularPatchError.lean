/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleSideTraceBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularAveragingL2

/-!
# Elman, Silvester and Wathen, Chapter 1: Local volume and side errors of rectangular averaging interpolation

A patch bound on the nodal discrepancies from the cell mean yields a first-order volume estimate and
the square-root side scaling in Lemma 1.26 of [elman2014finite]. Both bounds use the same conforming
interpolant.
-/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace MeasureTheory Set
open SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)

/-- The normal width controls the scaling of the volume and gradient
parts of the side trace estimate. -/
private theorem rectangle_side_scaling (T : PoissonRectangle) (a : Fin 4)
    {ρ : ℝ} (hρ : T.aspect ≤ ρ) :
    let w := (![T.height, T.width, T.height, T.width] : Fin 4 → ℝ) a
    let ℓ := poissonRectangleSideLength T a
    0 < w ∧ T.size ^ 2 ≤ ρ * (w * ℓ) ∧ w ≤ ρ * ℓ := by
  intro w ℓ
  have hw : 0 < w := by fin_cases a <;> first | exact T.width_pos | exact T.height_pos
  have hwSize : w ≤ T.size := by
    fin_cases a <;> first | exact le_max_left _ _ | exact le_max_right _ _
  have hA : w * ℓ = T.width * T.height := by
    fin_cases a <;> dsimp [w, ℓ, poissonRectangleSideLength, poissonRectangleSideTangent] <;> ring
  have hs : T.size ^ 2 ≤ ρ * (w * ℓ) := by
    rw [T.size_sq_eq_area_mul_aspect, hA, mul_comm ρ]
    exact mul_le_mul_of_nonneg_left hρ (mul_nonneg T.width_pos.le T.height_pos.le)
  refine ⟨hw, hs, ?_⟩
  apply le_of_mul_le_mul_left (a := w) _ hw
  calc
    w * w = w ^ 2 := (pow_two _).symm
    _ ≤ T.size ^ 2 := pow_le_pow_left₀ hw.le hwSize 2
    _ ≤ ρ * (w * ℓ) := hs
    _ = _ := by ring

private theorem rectangle_gradNorm_sub_le {D : Opens V} (u v : H[D]) :
    gradNorm (u - v) ≤ gradNorm u + gradNorm v := by
  have h := gradNorm_add_le u ((-1 : ℝ) • v)
  rw [gradNorm_smul] at h
  simpa [sub_eq_add_neg] using h

set_option maxHeartbeats 700000 in
-- The restricted pieces of the weak error have different local Sobolev types.
/-- One common rectangular interpolant satisfies local volume and side
error estimates once its nodal data are controlled by patch energies.
The constants depend on the aspect cap and the nodal discrepancy factor. -/
theorem exists_poissonRectangle_patchInterpolation_error_of_local_nodal_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (u : H[Ω]) (g : V → ℝ) (ρ η : I → ℝ),
      (∀ i, 0 ≤ ρ i) → (∀ i, 0 ≤ η i) →
      (∀ i, (M.cells i).aspect ≤ ρ i) →
      let K (i : I) := Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i,
        gradNorm (poissonRectangleRestrictH1 M j u) ^ 2)
      (∀ i a, ‖g ((M.cells i).vertex a) - poissonRectangleCellMean (M.cells i) (fn u)‖ ≤
        η i * K i) →
      let error := u - M.q1Interp g
      (∀ i, ‖weakDeriv (poissonRectangleRestrictH1 M i error) 0‖ ≤
        (C + η i) * (M.cells i).size * K i) ∧
      (∀ i a, ‖poissonRectangleSideTraceL M R (i, a) error‖ ≤
        Real.sqrt (ρ i * (2 * (C + η i) ^ 2 + (1 + 4 * Real.sqrt (ρ i) * η i) ^ 2)) *
          Real.sqrt (poissonRectangleSideLength (M.cells i) a) * K i) := by
  obtain ⟨C, hC, hP⟩ := poissonRectangle_poincare_centered
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M R u g ρ η hρ hη ha K hnodal error
  let G (i : I) := gradNorm (poissonRectangleRestrictH1 M i u)
  have hGK (i : I) : G i ≤ K i := by
    apply (sq_le_sq₀ (gradNorm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hi : i ∈ poissonRectangleVertexPatch M i := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (0 : Fin 4), 0, rfl⟩
    exact Finset.single_le_sum (f := fun j => G j ^ 2) (fun _ _ => sq_nonneg _) hi
  have hsub (i : I) : poissonRectangleRestrictH1 M i error =
      poissonRectangleRestrictH1 M i u - poissonRectangleRestrictH1 M i (M.q1Interp g) :=
    (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i)).map_sub _ _
  have hL (i : I) : ‖weakDeriv (poissonRectangleRestrictH1 M i error) 0‖ ≤
      (C + η i) * (M.cells i).size * K i := by
    let T := M.cells i
    let U := poissonRectangleRestrictH1 M i u
    let W := poissonRectangleRestrictH1 M i (M.q1Interp g)
    have hE : 0 ≤ η i * K i := mul_nonneg (hη i) (Real.sqrt_nonneg _)
    have hU : fn U =ᵐ[μ[T.cell]] fn u := fn_restrictL (M.cell_le i) u
    have hW : fn W =ᵐ[μ[T.cell]] T.interpolate g :=
      (fn_restrictL (M.cell_le i) (M.q1Interp g)).trans (M.fn_q1Interp_on_cell g i)
    rw [hsub i]
    refine (poissonRectangle_averaging_L2_error_le C hP T U W (fn u) g hU hW hE
      (hnodal i)).trans ?_
    calc
      _ ≤ T.size * (C * K i + η i * K i) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hGK i) hC.le) le_rfl)
          (T.width_pos.le.trans (le_max_left _ _))
      _ = _ := by ring
  have hG (i : I) : gradNorm (poissonRectangleRestrictH1 M i error) ≤
      (1 + 4 * Real.sqrt (ρ i) * η i) * K i := by
    let T := M.cells i
    let E := η i * K i
    have hE : 0 ≤ E := mul_nonneg (hη i) (Real.sqrt_nonneg _)
    obtain ⟨v, hv, hvg⟩ := exists_poissonRectangle_interpolate_sub_const_gradNorm_le T g
      (poissonRectangleCellMean T (fn u)) hE (hnodal i)
    rw [hsub i]
    refine (rectangle_gradNorm_sub_le _ _).trans ?_
    rw [poissonRectangle_restrict_q1_gradNorm_eq_of_centered M i g _ v hv]
    have hsqrt : Real.sqrt ((2 / 3) * T.aspect) ≤ Real.sqrt (ρ i) := by
      apply Real.sqrt_le_sqrt
      have h₀ := zero_le_one.trans T.one_le_aspect
      have h₁ := ha i
      linarith
    calc
      _ ≤ K i + 4 * Real.sqrt ((2 / 3) * T.aspect) * E := add_le_add (hGK i) hvg
      _ ≤ K i + 4 * Real.sqrt (ρ i) * E :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 4)) hE)
      _ = _ := by dsimp [E]; ring
  refine ⟨hL, ?_⟩
  intro i a
  let T := M.cells i
  let w := (![T.height, T.width, T.height, T.width] : Fin 4 → ℝ) a
  let ℓ := poissonRectangleSideLength T a
  let A := C + η i
  let B := 1 + 4 * Real.sqrt (ρ i) * η i
  have hρi := hρ i
  have hηi := hη i
  have hA : 0 ≤ A := add_nonneg hC.le hηi
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K i := Real.sqrt_nonneg _
  have hℓ : 0 < ℓ := poissonRectangleSideLength_pos T a
  have hh : 0 ≤ T.size := T.width_pos.le.trans (le_max_left _ _)
  obtain ⟨hw, hsize, hwidth⟩ := rectangle_side_scaling T a (ha i)
  have hw' : 0 < w := hw
  have hsize' : T.size ^ 2 / w ≤ ρ i * ℓ := by
    apply (div_le_iff₀ hw').2
    exact hsize.trans_eq (by ring)
  have hQ₁ := pow_le_pow_left₀ (norm_nonneg _) (hL i) 2
  have hQ₂ := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_weakDeriv_single_le_gradNorm (poissonRectangleRestrictH1 M i error)
      (![1, 0, 1, 0] a)).trans (hG i)) 2
  have hSq := poissonRectangleSideTraceL_sq_le M R (i, a) error
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
  calc
    _ ≤ 2 / w * (A * T.size * K i) ^ 2 + w * (B * K i) ^ 2 :=
      hSq.trans (add_le_add (mul_le_mul_of_nonneg_left hQ₁ (by positivity))
        (mul_le_mul_of_nonneg_left hQ₂ hw'.le))
    _ = (T.size ^ 2 / w) * (2 * A ^ 2 * K i ^ 2) + w * (B ^ 2 * K i ^ 2) := by ring
    _ ≤ (ρ i * ℓ) * (2 * A ^ 2 * K i ^ 2) + (ρ i * ℓ) * (B ^ 2 * K i ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hsize' (by positivity))
        (mul_le_mul_of_nonneg_right hwidth (by positivity))
    _ = _ := by
      change _ = (Real.sqrt (ρ i * (2 * A ^ 2 + B ^ 2)) * Real.sqrt ℓ * K i) ^ 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (show 0 ≤ ρ i * (2 * A ^ 2 + B ^ 2) by positivity),
        Real.sq_sqrt hℓ.le]
      ring


/-- The local weak patch estimates with a common aspect cap and nodal discrepancy factor. -/
theorem exists_poissonRectangle_patchInterpolation_error_of_nodal_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (u : H[Ω]) (g : V → ℝ) {ρ η : ℝ}, 0 ≤ ρ → 0 ≤ η →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      let K (i : I) := Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i,
        gradNorm (poissonRectangleRestrictH1 M j u) ^ 2)
      (∀ i a, ‖g ((M.cells i).vertex a) - poissonRectangleCellMean (M.cells i) (fn u)‖ ≤ η * K i) →
      let error := u - M.q1Interp g
      (∀ i, ‖weakDeriv (poissonRectangleRestrictH1 M i error) 0‖ ≤
        (C + η) * (M.cells i).size * K i) ∧
      (∀ i a, ‖poissonRectangleSideTraceL M R (i, a) error‖ ≤
        Real.sqrt (ρ * (2 * (C + η) ^ 2 + (1 + 4 * Real.sqrt ρ * η) ^ 2)) *
          Real.sqrt (poissonRectangleSideLength (M.cells i) a) * K i) := by
  obtain ⟨C, hC, h⟩ := exists_poissonRectangle_patchInterpolation_error_of_local_nodal_bound
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M R u g ρ η hρ hη ha
  exact h M R u g (fun _ => ρ) (fun _ => η) (fun _ => hρ) (fun _ => hη) ha

end

end ElmanSilvesterWathen.Chapter01
