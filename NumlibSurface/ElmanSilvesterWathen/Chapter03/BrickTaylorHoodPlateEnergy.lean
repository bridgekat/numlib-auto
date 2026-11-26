/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateMass
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder

/-! # Gradient energy of the assembled physical plate hats -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Polynomial Set SobolevMultiIndex
  TopologicalSpace
open scoped ContDiff

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I}
local notation "K" e => (M.partition.cell e : Set V)
local notation "mΩ" => volume.restrict (Ω : Set V)

private theorem unitQ2_bound (b : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(stokesUnitP2Polynomial b).eval t| ≤ 1 := by
  have h₀ := ht.1
  have h₁ := ht.2
  have hsq := mul_nonneg h₀ (sub_nonneg.2 h₁)
  have hmid := sq_nonneg (2 * t - 1)
  rw [abs_le]
  fin_cases b <;> norm_num [stokesUnitP2Polynomial, Polynomial.eval_pow] <;>
    constructor <;> nlinarith only [h₀, h₁, hsq, hmid]

private theorem unitQ2_derivative_bound (b : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(stokesUnitP2Polynomial b).derivative.eval t| ≤ 4 := by
  have h₀ := ht.1
  have h₁ := ht.2
  rw [abs_le]
  fin_cases b <;> norm_num [stokesUnitP2Polynomial, derivative_mul, derivative_add,
    derivative_sub, derivative_pow, Polynomial.eval_pow] <;>
    constructor <;> linarith only [h₀, h₁]

/-- The absolute value of a tensor Q₂ shape is at most one on the closed unit brick. -/
theorem stokesUnitBrickQ2Shape_abs_le (b : Fin 3 → Fin 3) (x : V)
    (hx : ∀ k, x k ∈ Icc (0 : ℝ) 1) : |stokesUnitBrickQ2Shape b x| ≤ 1 := by
  rw [stokesUnitBrickQ2Shape, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun k _ => unitQ2_bound (b k) (hx k))

/-- Uniform absolute derivative bound for a scaled Cartesian Q₂ shape.
The only geometric scale is a common positive lower bound on the widths. -/
theorem stokesBrickScaledQ2Shape_partial_abs_le (lo w : Fin 3 → ℝ) {h : ℝ}
    (hh : 0 < h) (hw : ∀ k, h ≤ w k) (b : Fin 3 → Fin 3) (x : V)
    (hx : ∀ k, stokesBrickUnitCoordinates lo w x k ∈ Icc (0 : ℝ) 1) (k : Fin 3) :
    |fderiv ℝ (stokesUnitBrickQ2Shape b ∘ stokesBrickUnitCoordinates lo w) x (single k 1)| ≤
      4 / h := by
  let y := stokesBrickUnitCoordinates lo w x
  rw [stokesBrickScaledQ2Shape_partial, abs_mul, abs_div,
    abs_of_pos (hh.trans_le (hw k)), Finset.abs_prod]
  have hprod : (∏ j ∈ Finset.univ.erase k, |(stokesUnitP2Polynomial (b j)).eval (y j)|) ≤ 1 := by
    apply Finset.prod_le_one₀
    · exact fun j _ => abs_nonneg _
    · exact fun j _ => unitQ2_bound (b j) (hx j)
  have hd := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 4)
    (unitQ2_derivative_bound (b k) (hx k)) hh (hw k)
  change |(stokesUnitP2Polynomial (b k)).derivative.eval (y k)| / w k *
    (∏ j ∈ Finset.univ.erase k, |(stokesUnitP2Polynomial (b j)).eval (y j)|) ≤ _
  calc
    _ ≤ (4 / h) * 1 :=
      mul_le_mul hd hprod (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = _ := mul_one _

variable (P : StokesBrickTaylorHoodPlatePatch M)

variable [Finite I]

private def elements : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.partition.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ h => (M.partition.cell_disjoint h).aedisjoint

/-- Every weak partial derivative of the actual plate hat vanishes
almost everywhere on every other open cell. -/
theorem stokesBrickTaylorHoodPlateHat_weakDeriv_off (i j k : Fin 3)
    (e : I) (he : e ∉ range P.cell) :
    (weakDeriv (stokesBrickTaylorHoodScalarHat M (P.test i j)).val
      (MultiIndexLE.single k) : V → ℝ) =ᵐ[volume.restrict (K e)] 0 := by
  have hhat := stokesBrickTaylorHoodScalarHat_ae_cell M (P.test i j) e
  apply (elements (M := M)).weakDeriv_eq_zero _ _ _ k
  refine hhat.trans ?_
  filter_upwards [ae_restrict_mem (M.partition.cell e).isOpen.measurableSet] with x hx
  exact P.test_off i j e he hx

set_option maxHeartbeats 2300000 in
-- Bound the global weak derivative by a constant supported on the open plate cells.
private theorem partial_norm_sq_le {h : ℝ} (hh : 0 < h) (hw : ∀ c k, h ≤ P.cellWidths c k)
    (i j k : Fin 3) :
    ‖weakDeriv (stokesBrickTaylorHoodScalarHat M (P.test i j)).val (MultiIndexLE.single k)‖ ^ 2 ≤
      P.volumeReal * (4 / h) ^ 2 := by
  classical
  let _ := Fintype.ofFinite I
  let _ : IsFiniteMeasure (mΩ) := isFiniteMeasure_restrict.2 M.bounded.measure_lt_top.ne
  let w := (stokesBrickTaylorHoodScalarHat M (P.test i j)).val
  let G := weakDeriv w (MultiIndexLE.single k)
  let f : V → ℝ := fun x => G x ^ 2
  let g : V → ℝ := (P.domain : Set V).indicator (fun _ => (4 / h) ^ 2)
  have hgmeas : MeasurableSet (P.domain : Set V) := P.domain.isOpen.measurableSet
  have hrestrict : (mΩ).restrict (P.domain : Set V) = volume.restrict (P.domain : Set V) := by
    rw [Measure.restrict_restrict hgmeas, inter_eq_left.2 P.domain_le]
  have hfg : ∀ᵐ x ∂mΩ, f x ≤ g x := by
    rw [M.partition.volume_restrict_eq_sum, ← Measure.sum_fintype]
    refine Measure.ae_sum_iff.2 (fun e => ?_)
    have hhat := stokesBrickTaylorHoodScalarHat_ae_cell M (P.test i j) e
    by_cases he : e ∈ range P.cell
    · obtain ⟨c, rfl⟩ := he
      let t := (stokesBrickPlateLocalNode i j c).elim 0 (fun b =>
        stokesUnitBrickQ2Shape b ∘ stokesBrickUnitCoordinates (P.lower c) (P.cellWidths c))
      have ht : ContDiff ℝ 1 t := by
        dsimp only [t]
        cases stokesBrickPlateLocalNode i j c with
        | none => exact contDiff_const
        | some b => exact stokesBrickScaledQ2Shape_contDiff _ _ b
      have hshape : fn w =ᵐ[volume.restrict (K (P.cell c))] t := hhat.trans (by
        filter_upwards [ae_restrict_mem (M.partition.cell (P.cell c)).isOpen.measurableSet]
          with x hx
        exact P.test_on i j c hx)
      have hd := (elements (M := M)).weakDeriv_eq_fderiv (P.cell c) w ht.contDiffOn hshape k
      filter_upwards [hd, ae_restrict_mem (M.partition.cell (P.cell c)).isOpen.measurableSet]
        with x hx hxc
      have hb : |fderiv ℝ t x (single k 1)| ≤ 4 / h := by
        dsimp only [t]
        cases stokesBrickPlateLocalNode i j c with
        | none =>
          change |fderiv ℝ (fun _ : V => (0 : ℝ)) x (single k 1)| ≤ 4 / h
          simpa using (show 0 ≤ 4 / h by positivity)
        | some b =>
          exact stokesBrickScaledQ2Shape_partial_abs_le _ _ hh (hw c) b x
            (P.unitCoord_mem c hxc) k
      change G x = _ at hx
      change G x ^ 2 ≤ _
      rw [hx, show g x = (4 / h) ^ 2 from indicator_of_mem (P.cell_le_domain c hxc) _,
        ← sq_abs (fderiv ℝ t x (single k 1))]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hb
    · have hd := stokesBrickTaylorHoodPlateHat_weakDeriv_off P i j k e he
      filter_upwards [hd] with x hx
      change G x = _ at hx
      change G x ^ 2 ≤ _
      rw [hx, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [L2.norm_sq_eq_integral_sq]
  change ∫ x, f x ∂mΩ ≤ _
  calc
    _ ≤ ∫ x, g x ∂mΩ := integral_mono_ae (Lp.memLp G).integrable_sq
      ((integrable_const _).indicator hgmeas) hfg
    _ = _ := by
      dsimp only [g]
      rw [integral_indicator hgmeas, hrestrict, integral_const]
      rfl

/-- The energy of an actual one-component plate hat is bounded by the
plate volume and a common positive lower bound on its cell widths. -/
theorem stokesBrickTaylorHoodPlateHat_grad_le {h : ℝ} (hh : 0 < h)
    (hw : ∀ c k, h ≤ P.cellWidths c k) (a i j : Fin 3) :
    stokesVelocityGradientNorm
      (PiLp.single 2 a (stokesBrickTaylorHoodScalarHat M (P.test i j)).val) ≤
        8 * Real.sqrt P.volumeReal / h := by
  rw [stokesVelocityGradientNorm, Finset.sum_eq_single a]
  · rw [PiLp.single_eq_same, Real.sqrt_sq (gradNorm_nonneg _), gradNorm, PiLp.norm_eq_of_L2]
    simp only [grad_apply]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) =>
      partial_norm_sq_le P hh hw i j k
    norm_num [Finset.sum_const] at hsum
    have hvol := Real.sq_sqrt P.volumeReal_pos.le
    refine hsum.trans ?_
    rw [div_pow, div_pow, mul_pow, hvol]
    simp only [← mul_div_assoc]
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith only [P.volumeReal_pos]
  · intro b _ hb
    rw [PiLp.single_eq_of_ne 2 hb]
    have hz : grad (0 : SobolevEuclidean 3 1 2 Ω) = 0 := by
      apply PiLp.ext
      intro k
      exact (weakDerivL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 Ω volume
        (MultiIndexLE.single k)).map_zero
    rw [gradNorm, hz, norm_zero, zero_pow (by decide)]
  · simp

end
end ElmanSilvesterWathen.Chapter03
