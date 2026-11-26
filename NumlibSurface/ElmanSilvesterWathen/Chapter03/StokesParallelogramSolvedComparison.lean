/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesParallelogramAssembledPatchEfficiency
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesParallelogramExplicitReliability

/-! # Solved and explicit Stokes indicators on affine parallelograms

The physical center and midpoint rows bound the constant parts of the
cell and arclength residuals. The unresolved parts enter as oscillation.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

local notation "V" => FlowSpace 2
local notation "H[" j "," Ω "]" => SobolevEuclidean 2 j 2 Ω

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)

local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)
local notation "λ[" i "," a "]" => poissonParallelogramSideMeasure M (i, a)
local notation "ℓ[" i "," a "]" => poissonParallelogramSideLength M i a
local notation "Hmax[" i "]" => max ‖M.vertex i 1 - M.vertex i 0‖ ‖M.vertex i 3 - M.vertex i 0‖
local notation "J[" i "]" => poissonParallelogramJacobianRoot M i

private theorem side_measureReal (i : I) (a : Fin 4) : (λ[i,a]).real univ = ℓ[i,a] := by
  rw [measureReal_def, poissonParallelogramSideMeasure, edgeMeasure_apply _ _ MeasurableSet.univ]
  simp [poissonParallelogramSideLength, Real.volume_Icc]

/-- The constant traction on the physical side with the same quadratic midpoint moment. -/
def stokesParallelogramSideProjection (i : I) (a : Fin 4) (s : Lp ℝ 2 λ[i,a]) :
    Lp ℝ 2 λ[i,a] :=
  letI : IsFiniteMeasure λ[i,a] := isFiniteMeasure_edgeMeasure _ _
  Lp.const 2 λ[i,a] (3 / (2 * ℓ[i,a]) * stokesParallelogramMidpointMoment (M.strictConvex i) a s)

/-- The constant side projection preserves the exact arclength midpoint moment. -/
theorem stokesParallelogramSideProjection_preserves_moment (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (a : Fin 4) (s : Lp ℝ 2 λ[i,a]) :
    stokesParallelogramMidpointMoment (M.strictConvex i) a
      (stokesParallelogramSideProjection M i a s : V → ℝ) =
    stokesParallelogramMidpointMoment (M.strictConvex i) a s := by
  let : IsFiniteMeasure λ[i,a] := isFiniteMeasure_edgeMeasure _ _
  let m := stokesParallelogramMidpointMoment (M.strictConvex i) a s
  let c := 3 / (2 * ℓ[i,a]) * m
  have hc : (stokesParallelogramSideProjection M i a s : V → ℝ) =ᵐ[λ[i,a]]
      (fun _ => c) := Lp.coeFn_const 2 λ[i,a] c
  calc
    _ = ∫ x, c * poissonParallelogramBubble (M.strictConvex i) (some a) x ∂λ[i,a] :=
      integral_congr_ae (hc.mul EventuallyEq.rfl)
    _ = ℓ[i,a] * ((2 / 3) * c) := by
      exact poissonParallelogramBubble_sideMoment_of_affine (M.strictConvex i) hp a
        (fun _ => c) c 0 continuousOn_const (fun _ => by rw [zero_mul, add_zero])
    _ = m := by
      dsimp only [c]
      field_simp [(poissonParallelogramSideLength_pos M i hp a).ne']

private theorem sideProjection_weighted_norm (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (a : Fin 4) (s : Lp ℝ 2 λ[i,a]) :
    Real.sqrt ℓ[i,a] * ‖stokesParallelogramSideProjection M i a s‖ =
      (3 / 2) * |stokesParallelogramMidpointMoment (M.strictConvex i) a s| := by
  let : IsFiniteMeasure λ[i,a] := isFiniteMeasure_edgeMeasure _ _
  have hℓ := poissonParallelogramSideLength_pos M i hp a
  let m := 3 / (2 * ℓ[i,a]) * stokesParallelogramMidpointMoment (M.strictConvex i) a s
  have hm : ‖stokesParallelogramSideProjection M i a s‖ = |m| * Real.sqrt ℓ[i,a] := by
    unfold stokesParallelogramSideProjection
    rw [Lp.norm_const' (2 : ℝ≥0∞) _ _ (by norm_num) (by norm_num),
      side_measureReal M i a, Real.norm_eq_abs]
    norm_num [Real.sqrt_eq_rpow, m]
  rw [hm, mul_left_comm, ← sq, Real.sq_sqrt hℓ.le]
  dsimp only [m]
  rw [abs_mul, abs_of_pos (show 0 < 3 / (2 * ℓ[i,a]) by positivity)]
  field_simp [hℓ.ne']

/-- The weighted physical side norm is controlled by its sampled moment
and its defect from the corresponding constant traction. -/
theorem stokesParallelogramSideResidual_le_moment_oscillation (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (a : Fin 4) (s : Lp ℝ 2 λ[i,a]) :
    Real.sqrt ℓ[i,a] * ‖s‖ ≤
      (3 / 2) * |stokesParallelogramMidpointMoment (M.strictConvex i) a s| +
        Real.sqrt ℓ[i,a] * ‖s - stokesParallelogramSideProjection M i a s‖ := by
  let p := stokesParallelogramSideProjection M i a s
  have h : ‖s‖ ≤ ‖p‖ + ‖s - p‖ := by
    simpa only [add_sub_cancel] using norm_add_le p (s - p)
  calc
    _ ≤ Real.sqrt ℓ[i,a] * (‖p‖ + ‖s - p‖) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_add, sideProjection_weighted_norm M i hp]

private theorem volume_bound (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (A : Finset (Fin 4)) {B : BoundaryData K[i]} (t : B.TraceFamily)
    (hσ : B.σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))
    (r : StokesPressure K[i]) (s₀ : Lp ℝ 2 B.σ) {ρ : ℝ}
    (hshape : let T := parallelogramLinearPart (M.strictConvex i)
      ‖(T.symm : V →L[ℝ] V)‖ * ‖(T : V →L[ℝ] V)‖ ≤ ρ) :
    Hmax[i] * ‖r‖ ≤ (27 / 4) * ρ *
      gradNorm (stokesParallelogramMomentumCorrection (M.strictConvex i) A hp t r s₀ : H[1,K[i]]) +
      Hmax[i] * ‖r - poissonParallelogramCenterProjection (M.strictConvex i) r‖ := by
  let u : H[1,K[i]] := stokesParallelogramMomentumCorrection (M.strictConvex i) A hp t r s₀
  let b := poissonParallelogramBubbleH1 (M.strictConvex i) none
  have he := stokesParallelogramMomentumCorrection_generator_row (M.strictConvex i) A hp t hσ
    r s₀ none
  change Elliptic.dirichletForm K[i] u b = Elliptic.load K[i] r b - 0 at he
  rw [sub_zero, Elliptic.load_apply] at he
  have hload : Elliptic.dirichletForm K[i] u b =
      ∫ x in (K[i] : Set V), r x * poissonParallelogramBubble (M.strictConvex i) none x := by
    rw [he]
    apply integral_congr_ae
    exact EventuallyEq.rfl.mul (fn_poissonParallelogramBubbleH1 (M.strictConvex i) none)
  have hmoment := Elliptic.abs_dirichletForm_le K[i] u b
  rw [hload] at hmoment
  refine (poissonParallelogram_centerResidual_le_of_moment_bound (M.strictConvex i) hp
    r (gradNorm_nonneg u) hmoment).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshape (by norm_num))
      (gradNorm_nonneg u)) le_rfl

private theorem midpoint_bound (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (A : Finset (Fin 4)) {B : BoundaryData K[i]} (t : B.TraceFamily)
    (hσ : B.σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))
    (r : StokesPressure K[i]) (s₀ : Lp ℝ 2 B.σ) (a : A) :
    |stokesParallelogramMidpointMoment (M.strictConvex i) a.val (s₀ : V → ℝ)| ≤
      (2 * J[i]) * ‖r‖ +
        (3 * (‖((parallelogramLinearPart (M.strictConvex i)).symm : V →L[ℝ] V)‖ * J[i])) *
          gradNorm (stokesParallelogramMomentumCorrection (M.strictConvex i) A hp t r s₀ :
            H[1,K[i]]) := by
  let u : H[1,K[i]] := stokesParallelogramMomentumCorrection (M.strictConvex i) A hp t r s₀
  let b := poissonParallelogramBubbleH1 (M.strictConvex i) (some a.val)
  let m := stokesParallelogramMidpointMoment (M.strictConvex i) a.val (s₀ : V → ℝ)
  have he := stokesParallelogramMomentumCorrection_generator_row (M.strictConvex i) A hp t hσ
    r s₀ (some a)
  change Elliptic.dirichletForm K[i] u b = Elliptic.load K[i] r b - m at he
  have hm : m = Elliptic.load K[i] r b - Elliptic.dirichletForm K[i] u b := by
    linarith only [he]
  change |m| ≤ (2 * J[i]) * ‖r‖ + _
  rw [hm]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (Elliptic.abs_load_le K[i] r b).trans
      ((mul_le_mul_of_nonneg_left
        (poissonParallelogramBubble_volumeNorm_le (M.strictConvex i) hp (some a.val))
        (norm_nonneg _)).trans_eq (mul_comm _ _))
  · exact (Elliptic.abs_dirichletForm_le K[i] u b).trans
      ((mul_le_mul_of_nonneg_left
        (poissonParallelogramBubble_gradNorm_le_three (M.strictConvex i) hp (some a.val))
        (gradNorm_nonneg u)).trans_eq (mul_comm _ _))

private theorem square_cell_bound (H g o v : ℝ) (d τ : Fin 4 → ℝ)
    (hH : 0 ≤ H) (hg : 0 ≤ g) (ho : 0 ≤ o) (hτ : ∀ a, 0 ≤ τ a)
    (hv₀ : 0 ≤ v) (hd₀ : ∀ a, 0 ≤ d a)
    (hv : v ≤ H * (g + o)) (hd : ∀ a, d a ≤ H * (g + o + τ a)) :
    v ^ 2 + ∑ a, d a ^ 2 ≤ 40 * H ^ 2 * (g ^ 2 + o ^ 2 + ∑ a, τ a ^ 2) := by
  let D := g ^ 2 + o ^ 2 + ∑ a, τ a ^ 2
  let R := Real.sqrt D
  have hs : 0 ≤ ∑ a, τ a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ D := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hs
  have hgd : g ≤ R := by
    rw [← Real.sqrt_sq hg]
    exact Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_add_of_nonneg_right hs))
  have hod : o ≤ R := by
    rw [← Real.sqrt_sq ho]
    exact Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg _)).trans
      (le_add_of_nonneg_right hs))
  have hτd (a : Fin 4) : τ a ≤ R := by
    rw [← Real.sqrt_sq (hτ a)]
    exact Real.sqrt_le_sqrt
      ((Finset.single_le_sum (f := fun a => τ a ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ a)).trans (le_add_of_nonneg_left (by positivity)))
  have hv' : v ≤ 2 * H * R :=
    hv.trans ((mul_le_mul_of_nonneg_left (add_le_add hgd hod) hH).trans_eq (by ring))
  have hd' (a : Fin 4) : d a ≤ 3 * H * R :=
    (hd a).trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hgd hod) (hτd a)) hH).trans_eq
      (by ring))
  calc
    _ ≤ (2 * H * R) ^ 2 + ∑ _ : Fin 4, (3 * H * R) ^ 2 :=
      add_le_add (pow_le_pow_left₀ hv₀ hv' 2)
        (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (hd₀ a) (hd' a) 2)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, mul_pow, R, Real.sq_sqrt hD]
      ring

private def comparisonFactor (c ρ : ℝ) : ℝ :=
  1 + (27 / 4) * ρ + (3 / 2) * (2 * c * ((27 / 4) * ρ) + 3 * (c * ρ)) + 3 * c

set_option maxHeartbeats 2400000 in
-- Rescale both generator bounds by the same physical chart and arclength weights.
private theorem weightedCell_le_of_chartBounds (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (A : Finset (Fin 4)) {B : BoundaryData K[i]} (t : B.TraceFamily)
    (hσ : B.σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))
    (r : StokesPressure K[i]) (s₀ : Lp ℝ 2 B.σ) (s : ∀ a, Lp ℝ 2 λ[i,a])
    (hm : ∀ a ∈ A, stokesParallelogramMidpointMoment (M.strictConvex i) a (s₀ : V → ℝ) =
      stokesParallelogramMidpointMoment (M.strictConvex i) a (s a : V → ℝ))
    (hz : ∀ a ∉ A, s a = 0)
    {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (hshape : let T := parallelogramLinearPart (M.strictConvex i)
      ‖(T.symm : V →L[ℝ] V)‖ * ‖(T : V →L[ℝ] V)‖ ≤ ρ)
    (hl : J[i] ≤ c * poissonParallelogramCellScale M i)
    (hi : ‖((parallelogramLinearPart (M.strictConvex i)).symm : V →L[ℝ] V)‖ * J[i] ≤ c * ρ) :
    poissonParallelogramCellScale M i ^ 2 * ‖r‖ ^ 2 +
        (∑ a, ℓ[i,a] * ‖s a‖ ^ 2) ≤ 40 * comparisonFactor c ρ ^ 2 *
      (gradNorm (stokesParallelogramMomentumCorrection (M.strictConvex i) A hp t r s₀ :
        H[1,K[i]]) ^ 2 +
        (Hmax[i] * ‖r - poissonParallelogramCenterProjection (M.strictConvex i) r‖) ^ 2 +
        ∑ a, (Real.sqrt ℓ[i,a] * ‖s a - stokesParallelogramSideProjection M i a (s a)‖) ^ 2) := by
  let g := gradNorm (stokesParallelogramMomentumCorrection (M.strictConvex i) A hp t r s₀ :
    H[1,K[i]])
  let o := Hmax[i] * ‖r - poissonParallelogramCenterProjection (M.strictConvex i) r‖
  let v := poissonParallelogramCellScale M i * ‖r‖
  let d (a : Fin 4) := Real.sqrt ℓ[i,a] * ‖s a‖
  let τ (a : Fin 4) := Real.sqrt ℓ[i,a] * ‖s a - stokesParallelogramSideProjection M i a (s a)‖
  let cv := (27 / 4 : ℝ) * ρ
  let cg := (3 / 2 : ℝ) * (2 * c * cv + 3 * (c * ρ))
  let H := comparisonFactor c ρ
  have hmax : 0 ≤ Hmax[i] := (norm_nonneg _).trans (le_max_left _ _)
  have hg : 0 ≤ g := gradNorm_nonneg _
  have ho : 0 ≤ o := mul_nonneg hmax (norm_nonneg _)
  have hτ (a : Fin 4) : 0 ≤ τ a := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hcv : 0 ≤ cv := by dsimp only [cv]; positivity
  have hcg : 0 ≤ cg := by dsimp only [cg]; positivity
  have hco : 0 ≤ 3 * c := mul_nonneg (by norm_num) hc
  have hH₁ : 1 ≤ H := by
    change 1 ≤ 1 + cv + cg + 3 * c
    linarith only [hcv, hcg, hco]
  have hH : 0 ≤ H := zero_le_one.trans hH₁
  have hcvH : cv ≤ H := by
    change cv ≤ 1 + cv + cg + 3 * c
    linarith only [hcg, hco]
  have hcgH : cg ≤ H := by
    change cg ≤ 1 + cv + cg + 3 * c
    linarith only [hcv, hco]
  have hcoH : 3 * c ≤ H := by
    change 3 * c ≤ 1 + cv + cg + 3 * c
    linarith only [hcv, hcg]
  have hh : poissonParallelogramCellScale M i ≤ Hmax[i] :=
    parallelogramLinearPart_norm_le_max_edge (M.strictConvex i) hp
  have hvol : Hmax[i] * ‖r‖ ≤ cv * g + o := volume_bound M i hp A t hσ r s₀ hshape
  have hv : v ≤ H * (g + o) := by
    calc
      _ ≤ Hmax[i] * ‖r‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
      _ ≤ cv * g + o := hvol
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hcvH hg)
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hH₁ ho)
  have hl' : J[i] ≤ c * Hmax[i] := hl.trans (mul_le_mul_of_nonneg_left hh hc)
  have hd (a : Fin 4) : d a ≤ H * (g + o + τ a) := by
    by_cases ha : a ∈ A
    · have hm' : |stokesParallelogramMidpointMoment (M.strictConvex i) a (s a : V → ℝ)| ≤
          2 * c * (cv * g + o) + 3 * (c * ρ) * g := by
        rw [← hm a ha]
        refine (midpoint_bound M i hp A t hσ r s₀ ⟨a, ha⟩).trans ?_
        calc
          _ ≤ (2 * (c * Hmax[i])) * ‖r‖ + (3 * (c * ρ)) * g :=
            add_le_add (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hl' (by norm_num)) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) hg)
          _ = (2 * c) * (Hmax[i] * ‖r‖) + (3 * (c * ρ)) * g := by ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hvol (by positivity)) le_rfl
      calc
        _ ≤ (3 / 2) * |stokesParallelogramMidpointMoment (M.strictConvex i) a (s a : V → ℝ)|
            + τ a := stokesParallelogramSideResidual_le_moment_oscillation M i hp a (s a)
        _ ≤ (3 / 2) * (2 * c * (cv * g + o) + 3 * (c * ρ) * g) + τ a :=
          add_le_add (mul_le_mul_of_nonneg_left hm' (by norm_num)) le_rfl
        _ = cg * g + (3 * c) * o + τ a := by dsimp only [cg]; ring
        _ ≤ _ := by
          rw [mul_add, mul_add]
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hcgH hg)
            (mul_le_mul_of_nonneg_right hcoH ho))
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hH₁ (hτ a))
    · change Real.sqrt ℓ[i,a] * ‖s a‖ ≤ _
      rw [hz a ha, norm_zero, mul_zero]
      exact mul_nonneg hH (add_nonneg (add_nonneg hg ho) (hτ a))
  simpa only [v, d, mul_pow, Real.sq_sqrt (poissonParallelogramSideLength_pos M i hp _).le,
    H, g, o, τ] using square_cell_bound H g o v d τ hH hg ho hτ
      (mul_nonneg (poissonParallelogramCellScale_pos M i).le (norm_nonneg _))
      (fun a => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hv hd

set_option maxHeartbeats 2000000 in
-- Quantify the chart comparison constant before the mesh and local data.
/-- The physical weighted residual of a cell is bounded by the energy of
its solved scalar correction and its center and midpoint oscillations.
Inactive sides have zero residual, and the actual trace moments determine
the side rows of the correction. -/
theorem stokesParallelogramLocalWeightedSq_le_correction_oscillation {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ C ≥ 1, ∀ {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I) (i : I)
      (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
      (A : Finset (Fin 4)) {B : BoundaryData (quadrilateralOpenCell (M.vertex i))}
      (t : B.TraceFamily)
      (_hσ : B.σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))
      (r : StokesPressure (quadrilateralOpenCell (M.vertex i))) (s₀ : Lp ℝ 2 B.σ)
      (s : ∀ a : Fin 4, Lp ℝ 2 (poissonParallelogramSideMeasure M (i, a))),
      (∀ a ∈ A, stokesParallelogramMidpointMoment (M.strictConvex i) a (s₀ : V → ℝ) =
        stokesParallelogramMidpointMoment (M.strictConvex i) a (s a : V → ℝ)) →
      (∀ a ∉ A, s a = 0) →
      (let T := parallelogramLinearPart (M.strictConvex i)
       ‖(T.symm : V →L[ℝ] V)‖ * ‖(T : V →L[ℝ] V)‖ ≤ ρ) →
      poissonParallelogramCellScale M i ^ 2 * ‖r‖ ^ 2 +
        (∑ a, poissonParallelogramSideLength M i a * ‖s a‖ ^ 2) ≤ C *
        (gradNorm (stokesParallelogramMomentumCorrection (M.strictConvex i) A hp t r s₀ :
          H[1,quadrilateralOpenCell (M.vertex i)]) ^ 2 +
          (max ‖M.vertex i 1 - M.vertex i 0‖ ‖M.vertex i 3 - M.vertex i 0‖ *
            ‖r - poissonParallelogramCenterProjection (M.strictConvex i) r‖) ^ 2 +
          ∑ a, (Real.sqrt (poissonParallelogramSideLength M i a) *
            ‖s a - stokesParallelogramSideProjection M i a (s a)‖) ^ 2) := by
  obtain ⟨c, hc, href⟩ := exists_parallelogram_normalized_chart_norms_le
  have hH : 1 ≤ comparisonFactor c ρ := by
    unfold comparisonFactor
    have h₁ := mul_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 4) hρ
    have h₂ := mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc.le) h₁)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg hc.le hρ)))
    have h₃ := mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hc.le
    linarith only [h₁, h₂, h₃]
  have hC : 1 ≤ 40 * comparisonFactor c ρ ^ 2 := by
    nlinarith only [hH, sq_nonneg (comparisonFactor c ρ - 1)]
  refine ⟨_, hC, ?_⟩
  intro Ω' I' M' i hp A B t hσ r s₀ s hm hz hshape
  have h := href (M'.strictConvex i)
  exact weightedCell_le_of_chartBounds M' i hp A t hσ r s₀ s hm hz hc.le hρ hshape h.2.2
    (h.2.1.trans (mul_le_mul_of_nonneg_left hshape hc.le))

section Mesh

variable [Fintype I] (F : NavierStokesParallelogramSidePairing M)
  (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
  {B : BoundaryData Ω} {BT : ∀ i, BoundaryData (quadrilateralOpenCell (M.vertex i))}
  (t : ∀ i, (BT i).TraceFamily)
  (hσ : B.σ = ∑ e ∈ F.exterior, poissonParallelogramSideMeasure M e)
  (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))
  (D : M.EssentialBoundarySides)

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω

/-- The solved physical indicator uses the center and active midpoint
space on every cell. Its side data have the midpoint moments of the
given physical arclength residuals. -/
def stokesParallelogramSolvedEstimatorSq
    (r : Fin 2 → ∀ i, StokesPressure K[i]) (s : Fin 2 → ∀ i a, Lp ℝ 2 λ[i,a])
    (uh : U) : ℝ :=
  (∑ k : Fin 2, ∑ i, gradNorm (stokesParallelogramMomentumCorrection (M.strictConvex i)
    (poissonParallelogramActiveSides M D i) (hpar i) (t i) (r k i)
    (stokesParallelogramStressFromMoments M i (t i) (fun a =>
      stokesParallelogramMidpointMoment (M.strictConvex i) a (s k i a : V → ℝ))) :
    H[1,K[i]]) ^ 2) + ‖stokesDivergence Ω uh‖ ^ 2

/-- The physical cell-force and traction oscillations left by the center
and midpoint moments. -/
def stokesParallelogramResidualOscillationSq
    (r : Fin 2 → ∀ i, StokesPressure K[i]) (s : Fin 2 → ∀ i a, Lp ℝ 2 λ[i,a]) : ℝ :=
  ∑ k : Fin 2, ∑ i,
    ((Hmax[i] * ‖r k i - poissonParallelogramCenterProjection (M.strictConvex i) (r k i)‖) ^ 2 +
      ∑ a, (Real.sqrt ℓ[i,a] * ‖s k i a - stokesParallelogramSideProjection M i a (s k i a)‖) ^ 2)

omit [Fintype I] in
private theorem tractionResidual_eq_zero_of_essential
    (n : Fin 2 → Lp ℝ 2 B.σ) (wT : ∀ i, Fin 2 → H[2,K[i]]) (pT : ∀ i, H[1,K[i]])
    (k : Fin 2) (i : I) (a : Fin 4) (he : (i, a) ∈ D.sides) :
    navierStokesParallelogramTractionResidual M F hpar t hσ hσT D 1 n wT pT k i a = 0 := by
  classical
  have hExt := (F.exterior_iff (i, a)).2 (D.subset_frontier (i, a) he)
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hs := (@navierStokesParallelogramSideResidual_memLp Ω I M F hpar B BT t hσ hσT D
    1 n wT pT k (i, a)).coeFn_toLp
  refine hs.trans (Eventually.of_forall fun x => ?_)
  simp only [navierStokesParallelogramSideResidual, hExt, he, ite_true, Pi.zero_apply]

end Mesh

set_option maxHeartbeats 3800000 in
-- The cell rows and the global sums carry the same dependent arclength spaces.
/-- The explicit physical Stokes residual is bounded by the solved local
correction energies plus the center and midpoint oscillations. The
condition on essential incidences identifies the inactive midpoint
tests with the zero side residuals. The constant depends only on the
affine chart condition bound. -/
theorem theorem_3_18_parallelogram_explicit_le_solved_oscillation {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ C ≥ 1, ∀ {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonConvexQuadrilateralMesh Ω I)
      (F : NavierStokesParallelogramSidePairing M)
      (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
      {B : BoundaryData Ω} {BT : ∀ i, BoundaryData (quadrilateralOpenCell (M.vertex i))}
      (t : ∀ i, (BT i).TraceFamily)
      (hσ : B.σ = ∑ e ∈ F.exterior, poissonParallelogramSideMeasure M e)
      (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))
      (D : M.EssentialBoundarySides),
      (∀ (e g : I × Fin 4), g ∈ D.sides →
        poissonParallelogramSideMidpoint M g = poissonParallelogramSideMidpoint M e → e = g) →
      (∀ i, let T := parallelogramLinearPart (M.strictConvex i)
        ‖(T.symm : V →L[ℝ] V)‖ * ‖(T : V →L[ℝ] V)‖ ≤ ρ) →
      ∀ (f : Fin 2 → StokesPressure Ω) (n : Fin 2 → Lp ℝ 2 B.σ) (uh : StokesVelocity Ω)
        (wT : ∀ i, Fin 2 → H[2,quadrilateralOpenCell (M.vertex i)])
        (pT : ∀ i, H[1,quadrilateralOpenCell (M.vertex i)]),
      let r := stokesParallelogramForcedMomentum M f wT pT
      let s := navierStokesParallelogramTractionResidual M F hpar t hσ hσT D 1 n wT pT
      stokesParallelogramExplicitEstimatorSq M F hpar t hσ hσT D f n uh wT pT ≤
        C * (stokesParallelogramSolvedEstimatorSq M hpar t D r s uh +
          stokesParallelogramResidualOscillationSq M r s) := by
  obtain ⟨C, hC, hloc⟩ := stokesParallelogramLocalWeightedSq_le_correction_oscillation hρ
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M F hpar B BT t hσ hσT D hfit hshape f n uh wT pT r s
  classical
  let A (i : I) := poissonParallelogramActiveSides M D i
  let d (k : Fin 2) (i : I) (a : Fin 4) :=
    stokesParallelogramMidpointMoment (M.strictConvex i) a (s k i a : V → ℝ)
  let S (k : Fin 2) (i : I) := stokesParallelogramStressFromMoments M i (t i) (d k i)
  let G (k : Fin 2) (i : I) := gradNorm (stokesParallelogramMomentumCorrection (M.strictConvex i)
    (A i) (hpar i) (t i) (r k i) (S k i) : H[1,quadrilateralOpenCell (M.vertex i)]) ^ 2
  let O (k : Fin 2) (i : I) :=
    (max ‖M.vertex i 1 - M.vertex i 0‖ ‖M.vertex i 3 - M.vertex i 0‖ *
      ‖r k i - poissonParallelogramCenterProjection (M.strictConvex i) (r k i)‖) ^ 2 +
      ∑ a, (Real.sqrt (poissonParallelogramSideLength M i a) *
        ‖s k i a - stokesParallelogramSideProjection M i a (s k i a)‖) ^ 2
  have hz (k : Fin 2) (i : I) (a : Fin 4) (ha : a ∉ A i) : s k i a = 0 := by
    apply tractionResidual_eq_zero_of_essential M F hpar t hσ hσT D n wT pT k i a
    by_contra he
    apply ha
    refine (mem_poissonParallelogramActiveSides M D i a).2 fun g hg hm => ?_
    exact he (hfit (i, a) g hg hm ▸ hg)
  have hcell (k : Fin 2) (i : I) :
      poissonParallelogramCellScale M i ^ 2 * ‖r k i‖ ^ 2 +
        (∑ a, poissonParallelogramSideLength M i a * ‖s k i a‖ ^ 2) ≤ C * (G k i + O k i) := by
    have h := hloc M i (hpar i) (A i) (t i) (hσT i) (r k i) (S k i) (s k i)
      (fun a _ => stokesParallelogramStressFromMoments_spec M i (hpar i) (t i) (hσT i) (d k i) a)
      (hz k i) (hshape i)
    simpa only [G, O, add_assoc] using h
  have hvol : (∑ k, poissonParallelogramWeightedResidualSq M (r k) (s k)) ≤
      C * ((∑ k, ∑ i, G k i) + ∑ k, ∑ i, O k i) := by
    unfold poissonParallelogramWeightedResidualSq
    calc
      _ ≤ ∑ k, ∑ i, C * (G k i + O k i) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => hcell k i
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  change (∑ k, poissonParallelogramWeightedResidualSq M (r k) (s k)) + ‖stokesDivergence Ω uh‖ ^ 2 ≤
    C * (((∑ k, ∑ i, G k i) + ‖stokesDivergence Ω uh‖ ^ 2) + ∑ k, ∑ i, O k i)
  calc
    _ ≤ C * ((∑ k, ∑ i, G k i) + ∑ k, ∑ i, O k i) + ‖stokesDivergence Ω uh‖ ^ 2 :=
      add_le_add hvol le_rfl
    _ ≤ C * ((∑ k, ∑ i, G k i) + ∑ k, ∑ i, O k i) + C * ‖stokesDivergence Ω uh‖ ^ 2 :=
      add_le_add le_rfl (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (sq_nonneg _))
    _ = _ := by ring

end
end ElmanSilvesterWathen.Chapter03
