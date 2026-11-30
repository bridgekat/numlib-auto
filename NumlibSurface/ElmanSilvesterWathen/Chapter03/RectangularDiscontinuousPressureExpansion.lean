/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousPairKernel
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PressureApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectanglePartitionNorm

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical coefficient expansion and slope norm for discontinuous affine pressure

This module accompanies Chapter 3 of [elman2014finite]. The volume pressure assembled from the
coefficients of the three zero-extended affine shapes of every rectangle.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" T "]" => volume.restrict (T : Set V)

variable {Ω : Opens V} {I : Type*} [Fintype I]

/-- The volume pressure assembled from the coefficients of the three
zero-extended affine shapes of every rectangle. -/
def stokesRectPhysicalPressureExpansion (M : PoissonRectangleQ1Mesh Ω I) :
    (I → Fin 3 → ℝ) →ₗ[ℝ] StokesPressure Ω where
  toFun c := ∑ i, ∑ b, c i b • stokesRectPhysicalPressureBasis M i b
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The coefficients parameterize the existing physical discontinuous pressure carrier. -/
theorem stokesRectPhysicalPressureExpansion_range (M : PoissonRectangleQ1Mesh Ω I) :
    LinearMap.range (stokesRectPhysicalPressureExpansion M) = stokesRectPhysicalPMinusOne M := by
  classical
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (stokesRectPhysicalPressureBasis_mem M i b)
  · change Submodule.span ℝ (range fun ib : I × Fin 3 =>
      stokesRectPhysicalPressureBasis M ib.1 ib.2) ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, b⟩, rfl⟩
    refine ⟨fun j a => if j = i ∧ a = b then 1 else 0, ?_⟩
    change (∑ j, ∑ a, (if j = i ∧ a = b then (1 : ℝ) else 0) •
      stokesRectPhysicalPressureBasis M j a) = _
    rw [Finset.sum_eq_single i]
    · simp only [true_and, eq_self, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · intro j _ hji
      simp [hji]
    · simp

/-- Evaluation of the actual pressure-divergence pairing on an affine expansion. -/
theorem stokesRectPhysicalPressureExpansion_pairing (M : PoissonRectangleQ1Mesh Ω I)
    (c : I → Fin 3 → ℝ) (u : StokesVelocity Ω) :
    stokesPressureForm Ω (stokesRectPhysicalPressureExpansion M c) u =
      ∑ i, ∑ b, c i b * stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i b) u := by
  change stokesPressureForm Ω (∑ i, ∑ b, c i b • stokesRectPhysicalPressureBasis M i b) u = _
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]

private abbrev pressureShape (T : PoissonRectangle) :=
  stokesRectPMinusOneShape (T.coordLower 0, T.coordLower 1) T.width T.height

private theorem pressureExpansion_ae_cell (M : PoissonRectangleQ1Mesh Ω I)
    (c : I → Fin 3 → ℝ) (i : I) :
    (stokesRectPhysicalPressureExpansion M c : V → ℝ) =ᵐ[μ[(M.cells i).cell]]
      fun x => ∑ b, c i b * pressureShape (M.cells i) b x := by
  classical
  let T := (M.cells i).cell
  have hμ : μ[T] ≤ μ[Ω] := Measure.restrict_mono (M.cell_le i) le_rfl
  have h (j : I) (b : Fin 3) :
      ((c j b • stokesRectPhysicalPressureBasis M j b : StokesPressure Ω) : V → ℝ) =ᵐ[μ[T]]
        fun x => c j b * ((M.cells j).cell : Set V).indicator (pressureShape (M.cells j) b) x :=
    ((Lp.coeFn_smul (c j b) (stokesRectPhysicalPressureBasis M j b)).filter_mono (ae_mono hμ)).trans
      (((stokesRectPhysicalPressureBasis_ae M j b).filter_mono (ae_mono hμ)).mono
        fun x hx => congrArg (c j b * ·) hx)
  have he (j : I) : (↑↑(∑ b, c j b • stokesRectPhysicalPressureBasis M j b) : V → ℝ) =ᵐ[μ[T]]
      fun x => ∑ b, c j b *
        ((M.cells j).cell : Set V).indicator (pressureShape (M.cells j) b) x := by
    refine ((Lp.coeFn_fun_finsetSum _ _).filter_mono (ae_mono hμ)).trans ?_
    filter_upwards [ae_all_iff.2 (h j)] with x hx
    exact Finset.sum_congr rfl fun b _ => hx b
  change (↑↑(∑ j, ∑ b, c j b • stokesRectPhysicalPressureBasis M j b) : V → ℝ) =ᵐ[μ[T]] _
  refine ((Lp.coeFn_fun_finsetSum _ _).filter_mono (ae_mono hμ)).trans ?_
  filter_upwards [ae_all_iff.2 he, ae_restrict_mem T.isOpen.measurableSet] with x hx hi
  simp only [hx]
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun b _ => by rw [indicator_of_mem hi]
  · intro j _ hj
    have hn : x ∉ ((M.cells j).cell : Set V) :=
      disjoint_left.mp (M.pairwise_disjoint hj.symm) hi
    simp only [indicator_of_notMem hn, mul_zero, Finset.sum_const_zero]
  · simp

/-- The constant affine coefficient is the physical fine-cell mean. -/
theorem stokesRectPhysicalPressureExpansion_mean (M : PoissonRectangleQ1Mesh Ω I)
    (c : I → Fin 3 → ℝ) (i : I) :
    stokesRectanglePressureMean M i (stokesRectPhysicalPressureExpansion M c) = c i 0 := by
  classical
  have hz (j : I) :
      stokesRectanglePressureMean M i (stokesRectPhysicalPressureBasis M j 0) =
        if i = j then 1 else 0 := by
    rw [stokesRectPhysicalPressureBasis_zero, stokesRectanglePressureMean_basis]
  have h₁ (j : I) :
      stokesRectanglePressureMean M i (stokesRectPhysicalPressureBasis M j 1) = 0 :=
    stokesRectPhysicalSlope_mean_zero M i j 0
  have h₂ (j : I) :
      stokesRectanglePressureMean M i (stokesRectPhysicalPressureBasis M j 2) = 0 :=
    stokesRectPhysicalSlope_mean_zero M i j 1
  change stokesRectanglePressureMean M i
    (∑ j, ∑ b, c j b • stokesRectPhysicalPressureBasis M j b) = _
  simp only [map_sum, Fin.sum_univ_three, map_add, map_smul, smul_eq_mul, hz, h₁, h₂, mul_zero,
    add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right hj.symm, mul_zero]
  · simp

/-- The fine constant projection of the assembled affine pressure is its
assembled vector of cell means. -/
theorem stokesRectPhysicalPressureExpansion_pzeroProjection (M : PoissonRectangleQ1Mesh Ω I)
    (c : I → Fin 3 → ℝ) :
    stokesRectanglePZeroProjection M (stokesRectPhysicalPressureExpansion M c) =
      stokesRectanglePZeroExpansion M (fun i => c i 0) := by
  apply Lp.ext
  have h : (stokesRectanglePZeroProjection M (stokesRectPhysicalPressureExpansion M c) : V → ℝ)
      =ᵐ[volume.restrict (⋃ i, ((M.cells i).cell : Set V))]
      (stokesRectanglePZeroExpansion M (fun i => c i 0) : V → ℝ) := by
    apply (ae_eq_restrict_iUnion_iff _ _ _).2
    intro i
    have hi := stokesRectanglePZeroProjection_ae_eq_cell M
      (stokesRectPhysicalPressureExpansion M c) i
    rw [stokesRectPhysicalPressureExpansion_mean] at hi
    exact hi.trans (stokesRectanglePZeroExpansion_ae_cell (M := M) (fun i => c i 0) i).symm
  exact h.filter_mono (ae_mono (Measure.restrict_congr_set M.ae_union).ge)

/-- Projection on the physical fine-cell constants preserves total mean. -/
theorem stokesRectanglePZeroProjection_mem_meanZero
    [IsFiniteMeasure μ[Ω]] (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    {p : StokesPressure Ω} (hp : p ∈ stokesMeanZeroPressure Ω) :
    stokesRectanglePZeroProjection M p ∈ stokesRectanglePZeroMeanZero M := by
  let Q := LinearMap.range (stokesRectanglePZeroExpansion M)
  refine ⟨Q.starProjection_apply_mem p, ?_⟩
  have hconst : stokesConstantPressure Ω ∈ Q :=
    stokesRectangleMacroelementPressureSpace_le (stokesRectangleSingletonMacroelement M R)
      (stokesRectangleMacroelementPressureSpace_one (stokesRectangleSingletonMacroelement M R))
  rw [mem_stokesMeanZeroPressure_iff_inner] at hp
  change ⟪stokesConstantPressure Ω, stokesRectanglePZeroProjection M p⟫_ℝ = 0
  have h := Q.starProjection_inner_eq_zero p (stokesConstantPressure Ω) hconst
  change ⟪p - stokesRectanglePZeroProjection M p, stokesConstantPressure Ω⟫_ℝ = 0 at h
  rwa [real_inner_comm, inner_sub_right, hp, zero_sub, neg_eq_zero] at h

private theorem abs_slopeShape_le_one (T : PoissonRectangle)
    {x : V} (hx : x ∈ T.cell) (a : Fin 2) : |pressureShape T a.succ x| ≤ 1 := by
  have h (s c w : ℝ) (hw : 0 < w) (hx' : c - w / 2 < s ∧ s < c + w / 2) :
      |2 * (s - (c - w / 2)) / w - 1| ≤ 1 := by
    have h₀ : 0 ≤ 2 * (s - (c - w / 2)) / w := by
      exact div_nonneg (by linarith only [hx'.1]) hw.le
    have h₂ : 2 * (s - (c - w / 2)) / w ≤ 2 :=
      (div_le_iff₀ hw).2 (by linarith only [hx'.2])
    exact abs_le.mpr ⟨by linarith only [h₀], by linarith only [h₂]⟩
  have hx' := EuclideanSpace.mem_rect.mp hx
  fin_cases a
  · exact h _ _ _ T.width_pos ⟨hx'.1, hx'.2.1⟩
  · exact h _ _ _ T.height_pos ⟨hx'.2.2.1, hx'.2.2.2⟩

/-- The squared norm of the difference from the fine constant projection
is bounded by the area-weighted sum of the two reference slope squares. -/
theorem stokesRectPhysicalPressureExpansion_slopeNorm_sq_le (M : PoissonRectangleQ1Mesh Ω I)
    (c : I → Fin 3 → ℝ) :
    ‖stokesRectPhysicalPressureExpansion M c -
      stokesRectanglePZeroProjection M (stokesRectPhysicalPressureExpansion M c)‖ ^ 2 ≤
      2 * ∑ i, ((M.cells i).width * (M.cells i).height) * ((c i 1) ^ 2 + (c i 2) ^ 2) := by
  let p := stokesRectPhysicalPressureExpansion M c
  let q := p - stokesRectanglePZeroProjection M p
  change ‖q‖ ^ 2 ≤ _
  rw [poissonRectanglePartition_LpTwo_sq_sum M.toPoissonRectanglePartition q, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let T := M.cells i
  let Q := Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) q
  have hq : (Q : V → ℝ) =ᵐ[μ[T.cell]]
      fun x => c i 1 * pressureShape T 1 x + c i 2 * pressureShape T 2 x := by
    refine (Lp.coeFn_monoMeasureL _ q).trans ?_
    have h := ((Lp.coeFn_sub p (stokesRectanglePZeroProjection M p)).filter_mono
      (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl))).trans
      ((pressureExpansion_ae_cell M c i).sub (stokesRectanglePZeroProjection_ae_eq_cell M p i))
    have hmean : stokesRectanglePressureMean M i p = c i 0 :=
      stokesRectPhysicalPressureExpansion_mean M c i
    filter_upwards [h] with x hx
    rw [hx]
    simp only [Pi.sub_apply, Fin.sum_univ_three, hmean]
    change c i 0 * 1 + c i 1 * _ + c i 2 * _ - c i 0 = _
    ring
  change ‖Q‖ ^ 2 ≤ 2 * ((T.width * T.height) * (c i 1 ^ 2 + c i 2 ^ 2))
  rw [L2.norm_sq_eq_integral_sq]
  let A := 2 * (c i 1 ^ 2 + c i 2 ^ 2)
  have hA : ∀ᵐ x ∂μ[T.cell], (Q x) ^ 2 ≤ A := by
    filter_upwards [hq, ae_restrict_mem T.cell.isOpen.measurableSet] with x hx hcell
    rw [hx]
    have h₁ : (c i 1 * pressureShape T 1 x) ^ 2 ≤ c i 1 ^ 2 := by
      rw [mul_pow]
      apply mul_le_of_le_one_right (sq_nonneg _)
      have hh : |pressureShape T 1 x| ≤ 1 := abs_slopeShape_le_one T hcell 0
      simpa only [one_pow, sq_abs] using
        ((sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).2 hh)
    have h₂ : (c i 2 * pressureShape T 2 x) ^ 2 ≤ c i 2 ^ 2 := by
      rw [mul_pow]
      apply mul_le_of_le_one_right (sq_nonneg _)
      have hh : |pressureShape T 2 x| ≤ 1 := abs_slopeShape_le_one T hcell 1
      simpa only [one_pow, sq_abs] using
        ((sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).2 hh)
    dsimp only [A]
    nlinarith only [h₁, h₂, sq_nonneg (c i 1 * pressureShape T 1 x -
      c i 2 * pressureShape T 2 x)]
  let := (stokesRectangleCellBoundaryData T).isFiniteMeasure_volume_restrict
  have hint : Integrable (fun x => (Q x) ^ 2) μ[T.cell] := by
    simp only [pow_two]
    exact (Lp.memLp Q).integrable_mul (Lp.memLp Q)
  calc
    _ ≤ ∫ _ : V, A ∂μ[T.cell] := integral_mono_ae hint (integrable_const _) hA
    _ = _ := by
      rw [integral_const, smul_eq_mul, poissonRectangle_measureReal_cell T]
      dsimp only [A]
      ring

end

end ElmanSilvesterWathen.Chapter03
