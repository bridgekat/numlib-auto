/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowSquareReflection
import NumlibSurface.ElmanSilvesterWathen.Chapter07.RectangularOutflow

/-! # Mixed Poisson regularity on the half-square outflow rectangle

Even reflection of the source reduces the mixed problem to the Dirichlet
sine series on the unit square. Each contributing mode has zero physical
normal derivative at the midpoint outlet. The zero normal derivative and the
three essential faces persist through the Sobolev convergence of the series.
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "D" => rectangularCavity (1 / 2) 1
local notation "G" => rectangularCavity 1 1
local notation "μD" => volume.restrict (D : Set V)
local notation "hL" => (by norm_num : (0 : ℝ) < 1 / 2)
local notation "K" => rectangularOutflowSpace hL zero_lt_one
local notation "T" => rectangularCavity_traceFamily hL zero_lt_one
local notation "Γ" => rectangularOutflowEssential (1 / 2) 1
local notation "N" => CavityWall.right.face (1 / 2) 1
local notation "normal" => rectangularOutletDerivative hL zero_lt_one
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "B" => rectangularCavityBoundaryData hL zero_lt_one
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω

private def restrictHalfH2 : H₂[G] →L[ℝ] H₂[D] :=
  restrictL ℝ b 2 2 volume outflowHalfSquare_le

private theorem restrictHalfH2_laplacian (u : H₂[G]) :
    sobolevLaplacianL D (restrictHalfH2 u) =
      outflowHalfSquareVolumeRestriction (sobolevLaplacianL G u) := by
  simp only [sobolevLaplacianL_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply Lp.ext
  exact (weakDeriv_restrictL outflowHalfSquare_le u _).trans (Lp.coeFn_monoMeasureL _ _).symm

private theorem restrictHalfSine_rep (j : ℕ × ℕ) :
    fn (restrictHalfH2 (poissonSquareSineH2 j)) =ᵐ[μD] poissonSquareMode false false j :=
  (fn_restrictL outflowHalfSquare_le _).trans
    (ae_mono (Measure.restrict_mono outflowHalfSquare_le le_rfl) (poissonSquareSineH2_ae_eq j))

private theorem halfSine_trace (j : ℕ × ℕ) :
    poissonBoundaryTrace T Γ (poissonH2ToH1 (restrictHalfH2 (poissonSquareSineH2 j))) = 0 := by
  let u := restrictHalfH2 (poissonSquareSineH2 j)
  apply Lp.eq_zero_iff_ae_eq_zero.2
  refine (poissonBoundaryTrace_ae_eq T Γ _).trans ?_
  have ht : ((T).traceL 2 ENNReal.ofNat_ne_top (poissonH2ToH1 u) : V → ℝ)
      =ᵐ[(B).σ.restrict Γ] poissonSquareMode false false j :=
    ae_mono Measure.restrict_le_self
      ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top (poissonH2ToH1 u) _ (restrictHalfSine_rep j)
        ((poissonSquareMode_contDiff (q := 1) false false j).continuous.continuousOn))
  refine ht.trans ?_
  filter_upwards [ae_restrict_mem (measurableSet_rectangularOutflowEssential (1 / 2) 1)] with x hx
  change poissonSquareMode false false j x = 0
  have hz : x 0 = 0 ∨ x 1 = 0 ∨ x 1 = 1 := by
    rcases hx with (hl | hb) | ht
    · exact Or.inl hl.1
    · exact Or.inr (Or.inl hb.1)
    · exact Or.inr (Or.inr ht.1)
  rcases hz with h | h | h
  · simp [poissonSquareMode, poissonSquareAxisMode, sinUnitFun, h]
  · simp [poissonSquareMode, poissonSquareAxisMode, sinUnitFun, h]
  · have hsin : Real.sin (((j.2 : ℝ) + 1) * Real.pi) = 0 := by
      rw [show ((j.2 : ℝ) + 1) * Real.pi = ((j.2 + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    simp [poissonSquareMode, poissonSquareAxisMode, sinUnitFun, h, hsin]

private theorem halfSine_fderiv (j : ℕ × ℕ) (x : V) :
    fderiv ℝ (poissonSquareMode false false j) x (EuclideanSpace.single 0 1) =
      (Real.sqrt 2 * (poissonSquareFrequency j.1 *
        Real.cos (poissonSquareFrequency j.1 * x 0))) * sinUnitFun j.2 (x 1) := by
  let a := poissonSquareFrequency j.1
  let c := poissonSquareFrequency j.2
  let p₀ : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have ha := ((p₀.hasFDerivAt (x := x)).const_mul a).sin.const_mul (Real.sqrt 2)
  have hc := ((p₁.hasFDerivAt (x := x)).const_mul c).sin.const_mul (Real.sqrt 2)
  have hd := (ha.mul hc).fderiv
  change fderiv ℝ ((fun y => Real.sqrt 2 * Real.sin (a * p₀ y)) *
    (fun y => Real.sqrt 2 * Real.sin (c * p₁ y))) x _ = _
  rw [hd]
  have hp₀ : p₀ (EuclideanSpace.single 0 1) = 1 := by simp [p₀, EuclideanSpace.single]
  have hp₁ : p₁ (EuclideanSpace.single 0 1) = 0 := by simp [p₁, EuclideanSpace.single]
  simp only [add_apply, smul_apply, smul_eq_mul,
    hp₀, hp₁, mul_one, mul_zero, zero_add]
  change (Real.sqrt 2 * Real.sin (c * x 1)) *
      (Real.sqrt 2 * (Real.cos (a * x 0) * a)) =
    (Real.sqrt 2 * (a * Real.cos (a * x 0))) * (Real.sqrt 2 * Real.sin (c * x 1))
  ring

private theorem halfSine_outlet_normal (j : ℕ × ℕ) (hj : Even j.1) :
    normal (restrictHalfH2 (poissonSquareSineH2 j)) = 0 := by
  let u := restrictHalfH2 (poissonSquareSineH2 j)
  let Du := partialDerivL ℝ b 2 D volume 0 u
  let d (x : V) := fderiv ℝ (poissonSquareMode false false j) x (EuclideanSpace.single 0 1)
  have hc : ContDiff ℝ 1 (poissonSquareMode false false j) :=
    poissonSquareMode_contDiff false false j
  have hd : fn Du =ᵐ[μD] d := by
    have h := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn D hc.contDiffOn
      (U := poissonH2ToH1 u) (restrictHalfSine_rep j) 0
    change fn (partialDerivL ℝ b 2 D volume 0 u) =ᵐ[μD] d
    rw [partialDerivL_apply, fn_partialDeriv]
    exact h
  have hdc : Continuous d := (hc.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply Lp.eq_zero_iff_ae_eq_zero.2
  refine (poissonBoundaryTrace_ae_eq T N Du).trans ?_
  have ht : ((T).traceL 2 ENNReal.ofNat_ne_top Du : V → ℝ) =ᵐ[(B).σ.restrict N] d :=
    ae_mono Measure.restrict_le_self
      ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top Du d hd hdc.continuousOn)
  refine ht.trans ?_
  filter_upwards [ae_restrict_mem (CavityWall.right.measurableSet_face (1 / 2) 1)] with x hx
  change d x = 0
  have hx₀ : x 0 = (1 : ℝ) / 2 := hx.1
  have hcos : Real.cos (poissonSquareFrequency j.1 * x 0) = 0 := by
    obtain ⟨k, hk⟩ := hj
    rw [hx₀, poissonSquareFrequency, hk]
    push_cast
    rw [show ((k + k : ℝ) + 1) * Real.pi * (1 / 2) =
      (k : ℝ) * Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  simp only [d, halfSine_fderiv, hcos, mul_zero, zero_mul]

set_option maxHeartbeats 1100000 in
-- Both trace maps and the physical Laplacian act continuously on the restricted series.
/-- For every physical L² load, the mixed Poisson problem on the left half of the unit square
has a second-order Sobolev solution with zero trace on the inlet and walls
and zero normal derivative at the right outlet. -/
theorem outflowHalfSquare_poissonH2 (f : poissonL2 D) :
    ∃ u : H₂[D], poissonH2ToH1 u ∈ K ∧ normal u = 0 ∧ -sobolevLaplacianL D u = f ∧
      ‖u‖ ≤ 2 * Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2)) * ‖f‖ := by
  obtain ⟨g, hg, hnormg, heven⟩ := outflowHalfSquare_even_volume_extension f
  obtain ⟨U, hU, hnorm⟩ := poissonSquareSineSeries_hasSum g
  let u := restrictHalfH2 U
  have hn : normal u = 0 := by
    apply HasSum.unique ((hU.mapL restrictHalfH2).mapL normal)
    have hz (j : ℕ × ℕ) :
        normal (restrictHalfH2 ((poissonSquareSineBasis.repr g j /
          poissonSquareModeEigenvalue j) • poissonSquareSineH2 j)) = 0 := by
      rw [map_smul, map_smul]
      rcases Nat.even_or_odd j.1 with hj | hj
      · rw [halfSine_outlet_normal j hj, smul_zero]
      · rw [heven _ hj, zero_div, zero_smul]
    simp only [hz]
    exact hasSum_zero
  let tr := (poissonBoundaryTrace T Γ).comp
    (toLowerOrderL ℝ b 2 D volume (by decide : 1 ≤ 2))
  have ht : tr u = 0 := by
    apply HasSum.unique ((hU.mapL restrictHalfH2).mapL tr)
    have hz (j : ℕ × ℕ) :
        tr (restrictHalfH2 ((poissonSquareSineBasis.repr g j /
          poissonSquareModeEigenvalue j) • poissonSquareSineH2 j)) = 0 := by
      rw [map_smul, map_smul]
      change _ • poissonBoundaryTrace T Γ
        (poissonH2ToH1 (restrictHalfH2 (poissonSquareSineH2 j))) = 0
      rw [halfSine_trace, smul_zero]
    simp only [hz]
    exact hasSum_zero
  have hΔ : (-sobolevLaplacianL G) U = g := by
    apply HasSum.unique (hU.mapL (-sobolevLaplacianL G))
    have hm (j : ℕ × ℕ) :
        (-sobolevLaplacianL G) ((poissonSquareSineBasis.repr g j /
          poissonSquareModeEigenvalue j) • poissonSquareSineH2 j) =
          poissonSquareSineBasis.repr g j • poissonSquareSineBasis j := by
      rw [map_smul]
      change _ • (-sobolevLaplacianL G (poissonSquareSineH2 j)) = _
      rw [poissonSquareSineH2_neg_laplacian, smul_smul, div_mul_cancel₀]
      have hpos : 0 < poissonSquareModeEigenvalue j := by
        unfold poissonSquareModeEigenvalue poissonSquareFrequency
        positivity
      exact hpos.ne'
    simpa only [hm] using poissonSquareSineBasis.hasSum_repr g
  refine ⟨u, ht, hn, ?_, ?_⟩
  · rw [show sobolevLaplacianL D u = _ from restrictHalfH2_laplacian U, ← map_neg]
    exact (congrArg outflowHalfSquareVolumeRestriction hΔ).trans hg
  · calc
      ‖u‖ ≤ ‖U‖ := norm_restrictL_apply_le _ _
      _ ≤ Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2)) * ‖g‖ := hnorm
      _ ≤ 2 * Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2)) * ‖f‖ := by
        refine (mul_le_mul_of_nonneg_left hnormg (Real.sqrt_nonneg _)).trans_eq ?_
        ring

end

end ElmanSilvesterWathen.Chapter07
