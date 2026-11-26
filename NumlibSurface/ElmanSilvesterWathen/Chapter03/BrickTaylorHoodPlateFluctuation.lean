/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateEnergy

/-! # A shape-uniform physical fluctuation test on the four-brick plate -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3

section LocalPairing

variable {Ω : Opens V} {I : Type*} [Finite I] {M : PoissonBrickMesh Ω I}
variable (P : StokesBrickTaylorHoodPlatePatch M)

local notation "E₁" => M.nodalAssembly poissonQ1BrickFamily
local notation "K" e => (M.partition.cell e : Set V)
local notation "μΩ" => volume.restrict (Ω : Set V)
local notation "μP" => volume.restrict (P.domain : Set V)

private theorem platePairing_eq_integral (q : (E₁).nodes → ℝ) (a i j : Fin 3) :
    let w : StokesVelocity Ω := PiLp.single 2 a (stokesBrickTaylorHoodScalarHat M (P.test i j)).val
    stokesPressureForm Ω (stokesBrickTaylorHoodPressure M q) w =
      ∫ x, P.pressure q x * stokesDivergence Ω w x ∂μP := by
  classical
  let _ := Fintype.ofFinite I
  intro w
  let p := stokesBrickTaylorHoodPressure M q
  let d := stokesDivergence Ω w
  let f : V → ℝ := fun x => p x * d x
  have hf : Integrable f μΩ := by
    simpa [RCLike.inner_apply, f] using L2.integrable_inner (𝕜 := ℝ) d p
  have hμ : μP ≤ μΩ := Measure.restrict_mono P.domain_le le_rfl
  have he (e : I) : Integrable f (volume.restrict (K e)) :=
    hf.mono_measure (Measure.restrict_mono (M.partition.cell_le e) le_rfl)
  change ⟪p, d⟫_ℝ = _
  rw [L2.inner_eq_integral_mul]
  change ∫ x, f x ∂μΩ = _
  calc
    _ = ∑ e : I, ∫ x in K e, f x := by
      rw [M.partition.volume_restrict_eq_sum]
      exact integral_finsetSum_measure fun e _ => he e
    _ = ∑ c : Fin 2 × Fin 2, ∫ x in K (P.cell c), f x := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map P.cell)), Finset.sum_map]
      intro e _ he'
      have hr : e ∉ range P.cell := by simpa using he'
      have hz := stokesBrickTaylorHoodPlateHat_weakDeriv_off P i j a e hr
      rw [← integral_zero (α := V) (μ := volume.restrict (K e)) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      have hdx : d x = 0 := by
        dsimp only [d, w]
        rw [stokesDivergence_single, hx, Pi.zero_apply]
      change p x * d x = _
      rw [hdx, mul_zero]
    _ = ∫ x, f x ∂μP := by
      rw [P.volume_restrict_eq_sum]
      exact (integral_finsetSum_measure fun c _ => he (P.cell c)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_monoMeasureL hμ p] with x hx
      change p x * d x = P.pressure q x * d x
      exact congrArg (fun y : ℝ => y * d x) hx.symm

set_option maxHeartbeats 1900000 in
-- The local pressure projection is the nodal expansion with one physical constant removed.
/-- Pairing with an actual assembled plate hat integrates the physical
mean-zero pressure fluctuation on the four cells of the plate. -/
theorem stokesBrickTaylorHoodPlateHat_pressureForm_eq_fluctuation
    (q : (E₁).nodes → ℝ) (a i j : Fin 3) :
    let w : StokesVelocity Ω := PiLp.single 2 a (stokesBrickTaylorHoodScalarHat M (P.test i j)).val
    stokesPressureForm Ω (stokesBrickTaylorHoodPressure M q) w =
      ∫ x, P.fluctuation q x * stokesDivergence Ω w x ∂μP := by
  intro w
  let m := (∫ x in (P.domain : Set V), P.pressure q x) / P.volumeReal
  have hz : stokesPressureForm Ω (stokesBrickTaylorHoodPressure M (fun _ => m)) w = 0 := by
    have hr : 216 * stokesPressureForm Ω (stokesBrickTaylorHoodPressure M (fun _ => m)) w = 0 :=
      (stokesBrickTaylorHoodPlatePatch_row M P (fun _ => m) a i j).trans
        ((stokesBrickTaylorHoodScaledPlateRows_kernel _ _).2 ⟨m, fun _ _ _ => rfl⟩ a i j)
    exact (mul_eq_zero.mp hr).resolve_left (by norm_num)
  have hs : stokesPressureForm Ω (stokesBrickTaylorHoodPressure M (q - fun _ => m)) w =
      stokesPressureForm Ω (stokesBrickTaylorHoodPressure M q) w := by
    rw [map_sub, map_sub, sub_apply, hz, sub_zero]
  rw [← hs, platePairing_eq_integral P _ a i j, P.fluctuation_eq_shift q]

/-- A scaled plate hat pairs with the actual volume mean-zero
fluctuation on the plate. -/
theorem stokesBrickTaylorHoodPlateHat_smul_pressureForm_eq_fluctuation
    (q : (E₁).nodes → ℝ) (a i j : Fin 3) (t : ℝ) :
    let w : StokesVelocity Ω := PiLp.single 2 a (stokesBrickTaylorHoodScalarHat M (P.test i j)).val
    stokesPressureForm Ω (stokesBrickTaylorHoodPressure M q) (t • w) =
      ∫ x, P.fluctuation q x * stokesDivergence Ω (t • w) x ∂μP := by
  intro w
  have he : stokesPressureForm Ω (stokesBrickTaylorHoodPressure M q) w =
      ∫ x, P.fluctuation q x * stokesDivergence Ω w x ∂μP :=
    stokesBrickTaylorHoodPlateHat_pressureForm_eq_fluctuation P q a i j
  rw [map_smul, smul_eq_mul, he, ← integral_const_mul, (stokesDivergence Ω).map_smul]
  apply integral_congr_ae
  have hμ : μP ≤ μΩ := Measure.restrict_mono P.domain_le le_rfl
  filter_upwards [(Lp.coeFn_smul t (stokesDivergence Ω w)).filter_mono (ae_mono hμ)] with x hx
  change t * (P.fluctuation q x * stokesDivergence Ω w x) =
    P.fluctuation q x * (t • stokesDivergence Ω w) x
  rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- A scaled physical plate hat has zero total weak divergence over its
own plate. This follows from the constant row of the exact plate operator. -/
theorem stokesBrickTaylorHoodPlateHat_integral_divergence_eq_zero (a i j : Fin 3) (t : ℝ) :
    let w : StokesVelocity Ω := PiLp.single 2 a (stokesBrickTaylorHoodScalarHat M (P.test i j)).val
    (∫ x in (P.domain : Set V), stokesDivergence Ω (t • w) x) = 0 := by
  intro w
  have hrow : stokesPressureForm Ω (stokesBrickTaylorHoodPressure M (fun _ => 1)) w = 0 := by
    have hr : 216 * stokesPressureForm Ω (stokesBrickTaylorHoodPressure M (fun _ => 1)) w = 0 :=
      (stokesBrickTaylorHoodPlatePatch_row M P (fun _ => 1) a i j).trans
        ((stokesBrickTaylorHoodScaledPlateRows_kernel _ _).2 ⟨1, fun _ _ _ => rfl⟩ a i j)
    exact (mul_eq_zero.mp hr).resolve_left (by norm_num)
  have he := platePairing_eq_integral P (fun _ => 1) a i j
  change stokesPressureForm Ω (stokesBrickTaylorHoodPressure M (fun _ => 1)) w = _ at he
  rw [hrow, P.pressure_const, one_smul] at he
  have h1 : (stokesConstantPressure P.domain : V → ℝ) =ᵐ[μP] fun _ => 1 :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hz : (∫ x in (P.domain : Set V), stokesDivergence Ω w x) = 0 := by
    refine (integral_congr_ae ?_).trans he.symm
    exact h1.mono fun x hx => by
      change stokesDivergence Ω w x = stokesConstantPressure P.domain x * stokesDivergence Ω w x
      rw [hx, one_mul]
  rw [(stokesDivergence Ω).map_smul]
  have hm : μP ≤ μΩ := Measure.restrict_mono P.domain_le le_rfl
  calc
    _ = ∫ x in (P.domain : Set V), t * stokesDivergence Ω w x := by
      apply integral_congr_ae
      filter_upwards [(Lp.coeFn_smul t (stokesDivergence Ω w)).filter_mono (ae_mono hm)]
        with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    _ = 0 := by rw [integral_const_mul, hz, mul_zero]

end LocalPairing

private theorem gradient_smul {Ω : Opens V} (s : ℝ) (v : StokesVelocity Ω) :
    stokesVelocityGradientNorm (s • v) = |s| * stokesVelocityGradientNorm v := by
  simp only [stokesVelocityGradientNorm, PiLp.smul_apply, gradNorm_smul, mul_pow,
    ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

private theorem scale_comparison {δ ρ h S A R B : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hh : 0 < h) (hS : 0 < S) (hR : 0 ≤ R)
    (hm : R ≤ S * A) (hrow : δ * h ^ 2 * A ≤ 216 * |B|)
    (hvol : S ^ 2 ≤ 4 * (ρ * h) ^ 3) :
    (δ / (6912 * ρ ^ 3)) * R * (8 * S / h) ≤ |B| := by
  have hmul : 0 < 216 * S * h := by positivity
  apply le_of_mul_le_mul_right ?_ hmul
  have hv : S ^ 2 / (4 * ρ ^ 3) ≤ h ^ 3 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hvol]
  have hprod : δ * h ^ 2 * R ≤ 216 * |B| * S := calc
    _ ≤ (δ * h ^ 2) * (S * A) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (δ * h ^ 2 * A) * S := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hrow hS.le
  calc
    _ = (δ * R) * (S ^ 2 / (4 * ρ ^ 3)) := by
      field_simp [hh.ne', hρ.ne']
      ring
    _ ≤ δ * R * h ^ 3 := mul_le_mul_of_nonneg_left hv (mul_nonneg hδ.le hR)
    _ = (δ * h ^ 2 * R) * h := by ring
    _ ≤ (216 * |B| * S) * h := mul_le_mul_of_nonneg_right hprod hh.le
    _ = _ := by ring

set_option maxHeartbeats 3300000 in
-- The physical row, local mass projection and velocity norm involve distinct Sobolev carriers.
/-- **Lemma 3.7** of [elman2014finite] for a physical one-by-two-by-two
Taylor–Hood brick plate. If each width is between $h$ and $ρh$, one constant
works for all positive scales and all fitted plates. The test is a signed
multiple of an actual free quadratic velocity hat. Its pairing is
unchanged by subtracting a constant pressure from the plate. -/
theorem stokesBrickTaylorHood_uniformPlateFluctuation {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ β > 0, ∀ {Ω : Opens V} {I : Type*} [Finite I] {M : PoissonBrickMesh Ω I}
      (P : StokesBrickTaylorHoodPlatePatch M) {h : ℝ}, 0 < h →
      (∀ c k, h ≤ P.cellWidths c k ∧ P.cellWidths c k ≤ ρ * h) →
      ∀ q : (M.nodalAssembly poissonQ1BrickFamily).nodes → ℝ, ∃ a i j : Fin 3, ∃ t : ℝ,
        let v := t • PiLp.single 2 a (stokesBrickTaylorHoodScalarHat M (P.test i j)).val
        v ∈ stokesBrickTaylorHoodVelocity M ∧
          stokesVelocityGradientNorm v ≤ ‖P.fluctuation q‖ ∧
          β * ‖P.fluctuation q‖ ^ 2 ≤
            (∫ x in (P.domain : Set V), P.fluctuation q x * stokesDivergence Ω v x) ∧
          ∀ c : ℝ, stokesPressureForm Ω (stokesBrickTaylorHoodPressure M (fun _ => c)) v = 0 := by
  obtain ⟨δ, hδ, hd⟩ := exists_stokesBrickTaylorHoodPlateRow_control
  let β := δ / (6912 * ρ ^ 3)
  refine ⟨β, by dsimp only [β]; positivity, ?_⟩
  intro Ω I _ M P h hh hw q
  let p (b : Fin 2) (i j : Fin 3) := q (P.vertex b i j)
  obtain ⟨a, i, j, hrow⟩ := hd p
  let w : StokesVelocity Ω := PiLp.single 2 a (stokesBrickTaylorHoodScalarHat M (P.test i j)).val
  let B := stokesPressureForm Ω (stokesBrickTaylorHoodPressure M q) w
  let S := Real.sqrt P.volumeReal
  let R := ‖P.fluctuation q‖
  let K := 8 * S / h
  have hS : 0 < S := Real.sqrt_pos.2 P.volumeReal_pos
  have hK : 0 < K := by dsimp only [K]; positivity
  have hg : stokesVelocityGradientNorm w ≤ K :=
    stokesBrickTaylorHoodPlateHat_grad_le P hh (fun c k => (hw c k).1) a i j
  have hscale : h ^ 2 ≤ stokesBrickTaylorHoodPlateRowScale P.width a i j :=
    stokesBrickTaylorHoodPlateRowScale_ge P.width hh (hw (0, 0) 0).1
      (fun c => (hw (c, 0) 1).1) (fun c => (hw (0, c) 2).1) a i j
  have hB : 216 * B =
      stokesBrickTaylorHoodPlateRowScale P.width a i j *
        stokesBrickTaylorHoodPlateAssembledRow p a i j :=
    (stokesBrickTaylorHoodPlatePatch_row M P q a i j).trans
      (stokesBrickTaylorHoodScaledPlateRow_eq_unit P.width p a i j)
  have hBabs := congrArg abs hB
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 216),
    abs_of_nonneg ((sq_nonneg h).trans hscale)] at hBabs
  have hrow' : δ * h ^ 2 * ‖stokesBrickPlateCoefficientFluctuation p‖ ≤ 216 * |B| := by
    rw [hBabs, mul_comm δ, mul_assoc]
    exact mul_le_mul hscale hrow (by positivity) ((sq_nonneg h).trans hscale)
  have hVol : S ^ 2 ≤ 4 * (ρ * h) ^ 3 := by
    dsimp only [S]
    rw [Real.sq_sqrt P.volumeReal_pos.le]
    exact P.volumeReal_le (fun c k => (hw c k).2)
  have hl : β * R * K ≤ |B| :=
    scale_comparison hδ hρ hh hS (norm_nonneg _) (P.fluctuation_norm_le q) hrow' hVol
  let t := if 0 ≤ B then R / K else -(R / K)
  have htn : |t| = R / K := by
    dsimp only [t]
    have hnon : 0 ≤ R / K := div_nonneg (norm_nonneg _) hK.le
    split
    · exact abs_of_nonneg hnon
    · rw [abs_neg, abs_of_nonneg hnon]
  have hpair : t * B = (R / K) * |B| := by
    dsimp only [t]
    split
    · rename_i hB
      rw [abs_of_nonneg hB]
    · rename_i hB
      rw [abs_of_neg (lt_of_not_ge hB), neg_mul, mul_neg]
  refine ⟨a, i, j, t, ?_, ?_, ?_, ?_⟩
  · exact (stokesBrickTaylorHoodVelocity M).smul_mem _
      (stokesBrickTaylorHoodScalarHat_single_mem M _ _)
  · change stokesVelocityGradientNorm (t • w) ≤ R
    rw [gradient_smul, htn]
    exact (mul_le_mul_of_nonneg_left hg (div_nonneg (norm_nonneg _) hK.le)).trans_eq
      (div_mul_cancel₀ _ hK.ne')
  · rw [← stokesBrickTaylorHoodPlateHat_smul_pressureForm_eq_fluctuation P q a i j t]
    change β * R ^ 2 ≤ stokesPressureForm Ω (stokesBrickTaylorHoodPressure M q) (t • w)
    rw [map_smul, smul_eq_mul, hpair]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (div_nonneg (norm_nonneg _) hK.le))
    rw [show (R / K) * (β * R * K) = R ^ 2 * β by
      field_simp [hK.ne'], mul_comm]
  · intro c
    change stokesPressureForm Ω (stokesBrickTaylorHoodPressure M (fun _ => c)) (t • w) = 0
    have hc : 216 * stokesPressureForm Ω (stokesBrickTaylorHoodPressure M (fun _ => c)) w = 0 :=
      (stokesBrickTaylorHoodPlatePatch_row M P (fun _ => c) a i j).trans
        ((stokesBrickTaylorHoodScaledPlateRows_kernel _ _).2 ⟨c, fun _ _ _ => rfl⟩ a i j)
    rw [map_smul, (mul_eq_zero.mp hc).resolve_left (by norm_num), smul_zero]

end
end ElmanSilvesterWathen.Chapter03
