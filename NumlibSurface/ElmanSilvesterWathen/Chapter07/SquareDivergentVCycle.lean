/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareSolenoidalVCycle

/-! # A fitted square V-cycle for bounded drift with weak divergence

The Green identity controls the adjoint load and supplies the energy margin.
The V-cycle uses the exact physical Galerkin matrices and the diffusion diagonal
for its pre- and postsmoothing responses.
-/

open Matrix MeasureTheory Multigrid Set SobolevMultiIndex
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter03 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "B" => rectangularCavityBoundaryData zero_lt_one zero_lt_one
local notation "T" => rectangularCavity_traceFamily zero_lt_one zero_lt_one
local notation "Vol" => volume.restrict (G : Set V)
local notation "Wind" => Lp V ⊤ Vol
local notation "Div" => Lp ℝ ⊤ Vol
local notation "Σ" => BoundaryData.σ B
local notation "Flux" => Lp ℝ ⊤ Σ
local notation "H" => SobolevEuclidean 2 1 2 G
local notation "L" => Matrix.toEuclideanLin
local notation "A[" m "," l "]" => poissonSquareLevelMatrix m l
local notation "N[" m "," l "]" => poissonSquareLevel m l
local notation "X[" m "," l "]" => EuclideanSpace ℝ N[m,l]
local notation "h[" m "," l "]" => poissonSquareLevelWidth m l 1

private theorem squareDivergent_trace_zero {u : H}
    (hu : u ∈ SobolevEuclideanZero 2 1 2 G) :
    (T).traceL 2 ENNReal.ofNat_ne_top u = 0 :=
  (T).traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top hu

private theorem squareDivergent_poincare :
    ∃ p > (0 : ℝ), ∀ u : H, u ∈ SobolevEuclideanZero 2 1 2 G →
      ‖poissonVolumeValue u‖ ≤ p * gradNorm u := by
  obtain ⟨p, hp, _, hbound⟩ := rectangularCavity_H1Poincare zero_lt_one zero_lt_one .lateral
  refine ⟨p, hp, fun u hu => ?_⟩
  have htrace : poissonBoundaryTrace T (cavityThermalDirichlet 1 1 .lateral) u = 0 := by
    change Lp.monoMeasureL Measure.restrict_le_self ((T).traceL 2 ENNReal.ofNat_ne_top u) = 0
    rw [squareDivergent_trace_zero hu, map_zero]
  have h := hbound u htrace
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq, Real.sqrt_sq (gradNorm_nonneg _)] at h
  exact (norm_fnL_apply_le _).trans h

private theorem squareDivergent_green {w : Wind} {d : Div} {g : Flux}
    (hw : HasWeakWindNormalTrace B w d g) (u v : H)
    (hv : v ∈ SobolevEuclideanZero 2 1 2 G) :
    convectionForm G w u v + convectionForm G w v u +
      (∫ x, d x * poissonVolumeValue u x * poissonVolumeValue v x ∂Vol) = 0 := by
  have hf := convectionForm_green_weakWind B T
    (rectangularCavity_hasSmoothDensity zero_lt_one zero_lt_one) hw u v
  have hz : ∀ᵐ x ∂Σ, (T).traceL 2 ENNReal.ofNat_ne_top v x = 0 := by
    rw [squareDivergent_trace_zero hv]
    exact Lp.coeFn_zero _ _ _
  have he : (∫ x, g x * (T).traceL 2 ENNReal.ofNat_ne_top u x *
      (T).traceL 2 ENNReal.ofNat_ne_top v x ∂Σ) = 0 := by
    have h0 : (∫ _ : V, (0 : ℝ) ∂Σ) = 0 := integral_zero V ℝ
    exact (integral_congr_ae (hz.mono fun x hx => by simp [hx])).trans h0
  exact hf.trans he

private theorem squareDivergent_volume_abs_le (d : Div) (u v : H) :
    |∫ x, d x * poissonVolumeValue u x * poissonVolumeValue v x ∂Vol| ≤
      (‖d‖ * ‖poissonVolumeValue u‖) * ‖poissonVolumeValue v‖ := by
  let U := poissonVolumeValue u
  let Vv := poissonVolumeValue v
  let M := (ContinuousLinearMap.mul ℝ ℝ).holderL Vol ⊤ 2 2 d
  have he : (∫ x, d x * U x * Vv x ∂Vol) = ⟪M U, Vv⟫_ℝ := by
    rw [L2.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) d U] with x hx
    simp [M, hx]
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine ((ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le d U).trans ?_
  calc
    _ ≤ (1 * ‖d‖) * ‖U‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    _ = _ := by rw [one_mul]

private theorem squareDivergent_adjoint_pairing {w : Wind} {d : Div} {g : Flux}
    (hw : HasWeakWindNormalTrace B w d g) {p : ℝ}
    (hp : ∀ u : H, u ∈ SobolevEuclideanZero 2 1 2 G →
      ‖poissonVolumeValue u‖ ≤ p * gradNorm u)
    (u v : H) (hu : u ∈ SobolevEuclideanZero 2 1 2 G) :
    |convectionForm G w v u| ≤ (‖w‖ + p * ‖d‖) * gradNorm u * ‖poissonVolumeValue v‖ := by
  have hg := squareDivergent_green hw v u hu
  have he : convectionForm G w v u = -(convectionForm G w u v +
      ∫ x, d x * poissonVolumeValue v x * poissonVolumeValue u x ∂Vol) := by linarith
  have hvol :
      (∫ x, d x * poissonVolumeValue v x * poissonVolumeValue u x ∂Vol) =
        ∫ x, d x * poissonVolumeValue u x * poissonVolumeValue v x ∂Vol :=
    integral_congr_ae (.of_forall fun _ => by ring)
  rw [he, hvol, abs_neg]
  calc
    _ ≤ |convectionForm G w u v| +
        |∫ x, d x * poissonVolumeValue u x * poissonVolumeValue v x ∂Vol| := abs_add_le _ _
    _ ≤ ‖w‖ * gradNorm u * ‖poissonVolumeValue v‖ +
        (‖d‖ * ‖poissonVolumeValue u‖) * ‖poissonVolumeValue v‖ :=
      add_le_add (abs_convectionForm_le G w u v) (squareDivergent_volume_abs_le d u v)
    _ ≤ ‖w‖ * gradNorm u * ‖poissonVolumeValue v‖ +
        (‖d‖ * (p * gradNorm u)) * ‖poissonVolumeValue v‖ := by
      gcongr
      exact hp u hu
    _ = _ := by ring

/-- The algebraic adjoint of the physical convection matrix has an
order-width coefficient load bound, with the volume divergence retained. -/
theorem squareDivergentWindMatrix_transpose_l2_le (m l : ℕ) {w : Wind} {d : Div} {g : Flux}
    (hw : HasWeakWindNormalTrace B w d g) {p : ℝ} (hp₀ : 0 ≤ p)
    (hp : ∀ u : H, u ∈ SobolevEuclideanZero 2 1 2 G →
      ‖poissonVolumeValue u‖ ≤ p * gradNorm u)
    (x : X[m,l]) :
    ‖L (squareVariationalWindMatrix m l w)ᵀ x‖ ≤
      ((‖w‖ + p * ‖d‖) * h[m,l]) * energyNorm (L A[m,l]) x := by
  let K := squareVariationalWindMatrix m l w
  let y := L Kᵀ x
  let u := squareCoefficientFunction m l x
  let v := squareCoefficientFunction m l y
  have hu := poissonSquareLevelSpace_le_zero m l (squareCoefficientFunction_mem m l x)
  have hbil : ‖y‖ ^ 2 = convectionForm G w v u := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪L Kᵀ x, y⟫_ℝ = _
    rw [toEuclideanLin_transpose_inner_left, real_inner_comm (L K y) x]
    exact squareVariationalWindMatrix_pairing m l w y x
  have hgrad : gradNorm u = energyNorm (L A[m,l]) x :=
    (squarePerturbation_energy_eq_gradient m l x).symm
  have he := (le_abs_self _).trans (squareDivergent_adjoint_pairing hw hp u v hu)
  rw [← hbil, hgrad] at he
  have hb := he.trans (mul_le_mul_of_nonneg_left (squareCoefficientFunction_volume m l y)
    (mul_nonneg (by positivity : 0 ≤ ‖w‖ + p * ‖d‖) (energyNorm_nonneg _ _)))
  change ‖y‖ ≤ _
  by_cases hy : y = 0
  · rw [hy, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (poissonSquareLevelWidth_pos m l).le)
      (energyNorm_nonneg _ _)
  · apply le_of_mul_le_mul_right (_ : ‖y‖ * ‖y‖ ≤ _ * ‖y‖) (norm_pos_iff.mpr hy)
    convert hb using 1 <;> ring

private theorem squareDivergent_volume_self_le {d : Div} {δ : ℝ} (hδ : ∀ᵐ x ∂Vol, d x ≤ δ) (u : H) :
    (∫ x, d x * poissonVolumeValue u x * poissonVolumeValue u x ∂Vol) ≤
      δ * ‖poissonVolumeValue u‖ ^ 2 := by
  let U := poissonVolumeValue u
  have hI := (convectionForm_green_weakWind_integrable B T 0 d 0 u u).2.2.1
  have hU : Integrable (fun x => U x * U x) Vol := (Lp.memLp U).integrable_mul (Lp.memLp U)
  have h := integral_mono_ae hI (hU.const_mul δ) (hδ.mono fun x hx => by
    change d x * U x * U x ≤ δ * (U x * U x)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (mul_self_nonneg _))
  rw [integral_const_mul, ← L2.inner_eq_integral_mul, real_inner_self_eq_norm_sq] at h
  exact h

/-- A one-sided upper bound on the weak divergence controls the symmetric
part of the physical matrix. Nonpositive divergence costs no coercivity. -/
theorem squareDivergentLevelMatrix_quadratic (m l : ℕ) {w : Wind} {d : Div} {g : Flux}
    (hw : HasWeakWindNormalTrace B w d g) {p : ℝ}
    (hp : ∀ u : H, u ∈ SobolevEuclideanZero 2 1 2 G →
      ‖poissonVolumeValue u‖ ≤ p * gradNorm u)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : ∀ᵐ x ∂Vol, d x ≤ δ) (ε : ℝ) (x : X[m,l]) :
    (ε - δ * p ^ 2 / 2) * energyNorm (L A[m,l]) x ^ 2 ≤
      ⟪L (squareVariationalLevelMatrix m l ε w) x, x⟫_ℝ := by
  let u := squareCoefficientFunction m l x
  have hu := poissonSquareLevelSpace_le_zero m l (squareCoefficientFunction_mem m l x)
  have hnorm := pow_le_pow_left₀ (norm_nonneg _) (hp u hu) 2
  rw [mul_pow] at hnorm
  have hvol := (squareDivergent_volume_self_le hδ u).trans
    (mul_le_mul_of_nonneg_left hnorm hδ₀)
  have hG := squareDivergent_green hw u u hu
  have hc : -(δ * p ^ 2 * gradNorm u ^ 2) / 2 ≤ convectionForm G w u u := by linarith
  have hgrad : gradNorm u = energyNorm (L A[m,l]) x :=
    (squarePerturbation_energy_eq_gradient m l x).symm
  rw [hgrad] at hc
  have hA := (squarePerturbation_stiffness_posDef m l).isSymmetricCoercive_toEuclideanLin
  have hAsq : energyNorm (L A[m,l]) x ^ 2 = ⟪L A[m,l] x, x⟫_ℝ := hA.energyNorm_sq x
  rw [squareVariationalLevelMatrix, map_add, LinearMap.add_apply, toEuclideanLin_smul_apply,
    inner_add_left, real_inner_smul_left, ← hAsq, squareVariationalWindMatrix_pairing]
  change _ ≤ _ + convectionForm G w u u
  linarith

/-- The physical coercivity margin gives an inverse on every level. -/
theorem squareDivergentLevelMatrix_isUnit (m l : ℕ) {w : Wind} {d : Div} {g : Flux}
    (hw : HasWeakWindNormalTrace B w d g) {p : ℝ}
    (hp : ∀ u : H, u ∈ SobolevEuclideanZero 2 1 2 G →
      ‖poissonVolumeValue u‖ ≤ p * gradNorm u)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : ∀ᵐ x ∂Vol, d x ≤ δ) {ε : ℝ}
    (hκ : 0 < ε - δ * p ^ 2 / 2) : IsUnit (squareVariationalLevelMatrix m l ε w) :=
  squareCoercivePerturbation_isUnit m l hκ _
    (squareDivergentLevelMatrix_quadratic m l hw hp hδ₀ hδ ε)

/-- For a fixed bounded drift and a positive coercivity margin, the
coarse condition is attained by a square grid. -/
theorem squareDivergent_exists_coarsest (w : Wind) (d : Div) {C p κ : ℝ}
    (hp : 0 ≤ p) (hκ : 0 < κ) :
    ∃ m : ℕ, 40 * (C + 1) * (3 * C ^ 2 + 1) * (‖w‖ + p * ‖d‖) * h[m,0] ≤ κ := by
  simpa only [abs_of_nonneg (by positivity : 0 ≤ ‖w‖ + p * ‖d‖)] using
    squarePerturbation_exists_coarsest (C := C) hκ (‖w‖ + p * ‖d‖)

set_option maxHeartbeats 900000 in
-- Match the finite-element matrices and the two physical load bounds to the cycle theorem.
/-- With positive coercivity margin and a common coarse-width condition, bounded
weak drift with bounded divergence gives depth-uniform physical energy reduction. -/
theorem convectionDiffusionDivergent_vCycle_bound :
    ∃ C p : ℝ, 0 ≤ C ∧ 0 < p ∧ ∀ (w : Wind) (d : Div) (g : Flux),
      HasWeakWindNormalTrace B w d g →
      ∀ δ : ℝ, 0 ≤ δ → (∀ᵐ x ∂Vol, d x ≤ δ) → ∀ ε : ℝ,
        let κ := ε - δ * p ^ 2 / 2
        let β := ‖w‖ + p * ‖d‖
        0 < κ → ∀ m,
          40 * (C + 1) * (3 * C ^ 2 + 1) * β * h[m,0] ≤ κ →
          ∀ l k : ℕ, ∀ b u x : X[m,l],
            let F := L (squareVariationalLevelMatrix m l ε w)
            let S := squareVariationalVCycle m ε w l
            let ρ := (1 + 3 * C ^ 2 / (3 * C ^ 2 + 1)) / 2
            F u = b →
            energyNorm (L A[m,l]) (u - ((residualCorrection F S b)^[k]) x) ≤
              ρ ^ k * energyNorm (L A[m,l]) (u - x) ∧ ρ < 1 := by
  obtain ⟨C, hC, ha⟩ := poissonSquareQ1Approximation_uniform
  obtain ⟨p, hp₀, hp⟩ := squareDivergent_poincare
  refine ⟨C, p, hC, hp₀, ?_⟩
  intro w d g hw δ hδ₀ hδ ε κ β hκ m hmesh
  have hκε : κ ≤ ε := sub_le_self _ (by positivity)
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  refine squareCoercivePerturbation_vCycle_bound m hC (ha m) hκ hκε hβ
    (fun j => squareVariationalWindMatrix m j w)
    (fun j => squareDivergentLevelMatrix_quadratic m j hw hp hδ₀ hδ ε)
    (fun j => squareDivergentWindMatrix_transpose_l2_le m j hw hp₀.le hp)
    (fun j x => ?_) (fun j => squareVariationalLevelMatrix_galerkin m j ε w) hmesh
  refine (squareVariationalWindMatrix_l2_le m j w x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (poissonSquareLevelWidth_pos m j).le) (energyNorm_nonneg _ _)

end

end ElmanSilvesterWathen.Chapter07
