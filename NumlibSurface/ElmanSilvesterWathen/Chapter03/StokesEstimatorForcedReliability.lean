/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorForcedCorrection
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesResidualOrthogonality
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesResidualVolumes
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleClementDual

/-! # Oscillation-corrected reliability of solved rectangular Stokes estimators -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T

section Comparison

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))

local notation "T[" i "]" => M.cells i
local notation "λ[" e "]" => poissonRectangleSideMeasure M e

private abbrev volumeOsc (r : ∀ i, StokesPressure T[i].cell) (i : I) : ℝ :=
  T[i].size * ‖r i - rectangleCenterWeightedProjection T[i] (r i)‖

private abbrev sideOsc (s : ∀ e, Lp ℝ 2 λ[e]) (i : I) (a : Fin 4) : ℝ :=
  let projected : Lp ℝ 2 λ[(i, a)] := rectangleMidpointWeightedProjection T[i] a (s (i, a))
  Real.sqrt (poissonRectangleSideLength T[i] a) * ‖s (i, a) - projected‖

/-- The scaled volume and side defects left by the center and midpoint moments. -/
def stokesRectangleResidualOscillationSq
    (r : Fin 2 → ∀ i, StokesPressure T[i].cell) (s : Fin 2 → ∀ e, Lp ℝ 2 λ[e]) : ℝ :=
  ∑ k, ∑ i, ((volumeOsc M (r k) i) ^ 2 + ∑ a, (sideOsc M (s k) i a) ^ 2)

/-- The sum of the actual Poisson correction energies and cellwise divergence energies. -/
def stokesRectangleForcedEstimatorSq
    (r : Fin 2 → ∀ i, StokesPressure T[i].cell) (s : Fin 2 → ∀ e, Lp ℝ 2 λ[e])
    (w : StokesVelocity Ω) : ℝ :=
  (∑ k, ∑ i, gradNorm (stokesRectangleMomentumCorrection M R D (r k) (s k) i :
    H[T[i].cell]) ^ 2) +
    ∑ i, ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖ ^ 2

end Comparison

private theorem square_bounds (K g o v : ℝ) (d t : Fin 4 → ℝ)
    (hv₀ : 0 ≤ v) (hd₀ : ∀ a, 0 ≤ d a)
    (hv : v ≤ K * (g + o)) (hd : ∀ a, d a ≤ K * (g + o + t a)) :
    v ^ 2 + ∑ a, (d a) ^ 2 ≤ 14 * K ^ 2 * (g ^ 2 + o ^ 2 + ∑ a, (t a) ^ 2) := by
  have hvol : v ^ 2 ≤ K ^ 2 * (2 * (g ^ 2 + o ^ 2)) := by
    calc
      _ ≤ (K * (g + o)) ^ 2 := pow_le_pow_left₀ hv₀ hv 2
      _ = K ^ 2 * (g + o) ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (g - o)]) (sq_nonneg _)
  have hside (a : Fin 4) : (d a) ^ 2 ≤ K ^ 2 * (3 * (g ^ 2 + o ^ 2 + (t a) ^ 2)) := by
    calc
      _ ≤ (K * (g + o + t a)) ^ 2 := pow_le_pow_left₀ (hd₀ a) (hd a) 2
      _ = K ^ 2 * (g + o + t a) ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        nlinarith only [sq_nonneg (g - o), sq_nonneg (g - t a), sq_nonneg (o - t a)])
        (sq_nonneg _)
  calc
    _ ≤ K ^ 2 * (2 * (g ^ 2 + o ^ 2)) + ∑ a, K ^ 2 * (3 * (g ^ 2 + o ^ 2 + (t a) ^ 2)) :=
      add_le_add hvol (Finset.sum_le_sum fun a _ => hside a)
    _ = 14 * K ^ 2 * (g ^ 2 + o ^ 2) + 3 * K ^ 2 * ∑ a, (t a) ^ 2 := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      have h : 0 ≤ K ^ 2 * ∑ a, (t a) ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      nlinarith only [h]

set_option maxHeartbeats 5500000 in
-- The physical side norms and the cell momentum norms use distinct measures.
/-- The solved corrections and the unresolved moments control the weighted
explicit indicator on every fitted shape-regular mesh. The stress is zero on
selected essential sides, where the local bubble space has no midpoint test. -/
theorem stokesRectangleWeightedSq_le_correction_oscillation (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ K ≥ 1, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (D : Finset (I × Fin 4)), (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (r : ∀ i, StokesPressure (M.cells i).cell)
        (s : ∀ e, Lp ℝ 2 (poissonRectangleSideMeasure M e)),
        (∀ e ∈ D, s e = 0) →
        poissonRectangleVolumeSideWeightedSq M r s ≤ K *
          ∑ i, (gradNorm (stokesRectangleMomentumCorrection M R D r s i :
            H[(M.cells i).cell]) ^ 2 +
            (volumeOsc M r i) ^ 2 + ∑ a, (sideOsc M s i a) ^ 2) := by
  obtain ⟨C, hC, hP⟩ := poissonRectangle_poincare_mean_zero
  let c₀ := 9 / 4 * Real.sqrt (256 / 45) * ρ
  let c₁ := 9 / 2 * Real.sqrt ρ
  let H := 1 + c₀ + c₁ * (C + 1)
  have h₀ : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  have h₁ : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hH : 1 ≤ H := by dsimp only [H]; nlinarith only [h₀, h₁, mul_nonneg h₁ hC.le]
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hH₂ : 1 ≤ 14 * H ^ 2 := by nlinarith only [hH, sq_nonneg (H - 1)]
  have hHc₀ : c₀ ≤ H := by dsimp only [H]; nlinarith only [h₁, mul_nonneg h₁ hC.le]
  have hHc₁ : c₁ ≤ H := by
    dsimp only [H]
    nlinarith only [h₀, mul_nonneg h₁ hC.le]
  have hHc₁C : c₁ * C ≤ H := by dsimp only [H]; nlinarith only [h₀, h₁]
  refine ⟨14 * H ^ 2, hH₂, ?_⟩
  intro Ω I _ M R D ha r s hs
  let g (i : I) := gradNorm (stokesRectangleMomentumCorrection M R D r s i : H[(M.cells i).cell])
  let o := volumeOsc M r
  let t := sideOsc M s
  let v (i : I) := (M.cells i).size * ‖r i‖
  let d (i : I) (a : Fin 4) := Real.sqrt (poissonRectangleSideLength (M.cells i) a) * ‖s (i, a)‖
  have hsize (i : I) : 0 ≤ (M.cells i).size := (M.cells i).width_pos.le.trans (le_max_left _ _)
  have hg (i : I) : 0 ≤ g i := gradNorm_nonneg _
  have ho (i : I) : 0 ≤ o i := mul_nonneg (hsize i) (norm_nonneg _)
  have ht (i : I) (a : Fin 4) : 0 ≤ t i a := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hv (i : I) : v i ≤ H * (g i + o i) := by
    refine (stokesRectangleMomentumCorrection_controls_volume M R D r s i).trans ?_
    change _ * _ * _ * g i + o i ≤ _
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (ha i) (by positivity)).trans hHc₀)
        (hg i))
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hH (ho i))
  have hd (i : I) (a : Fin 4) : d i a ≤ H * (g i + o i + t i a) := by
    by_cases hD : (i, a) ∈ D
    · change Real.sqrt _ * ‖s (i, a)‖ ≤ _
      rw [hs _ hD, norm_zero, mul_zero]
      exact mul_nonneg hH₀ (add_nonneg (add_nonneg (hg i) (ho i)) (ht i a))
    · have hA : a ∈ poissonRectangleActiveBubbleSides D i := by
        classical
        simpa only [poissonRectangleActiveBubbleSides, Finset.mem_filter, Finset.mem_univ,
          true_and] using hD
      have hm := stokesRectangleMomentumCorrection_controls_midpoint M R D r s hC.le hP i a hA
      refine (rectangle_sideResidual_le_of_midpoint_moment (M.cells i) a (s (i, a))).trans ?_
      change (3 / 2) * |rectangleMidpointResidualMoment (M.cells i) a (s (i, a))| + t i a ≤ _
      refine (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num)) le_rfl).trans ?_
      rw [show (3 / 2 : ℝ) * (3 * Real.sqrt (M.cells i).aspect * (g i + C * o i)) =
        ((9 / 2) * Real.sqrt (M.cells i).aspect) * (g i + C * o i) by ring]
      have hshape : (9 / 2) * Real.sqrt (M.cells i).aspect ≤ c₁ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ha i)) (by norm_num)
      refine (add_le_add (mul_le_mul_of_nonneg_right hshape
        (add_nonneg (hg i) (mul_nonneg hC.le (ho i)))) le_rfl).trans ?_
      calc
        _ = c₁ * g i + (c₁ * C) * o i + t i a := by ring
        _ ≤ H * g i + H * o i + H * t i a :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hHc₁ (hg i))
            (mul_le_mul_of_nonneg_right hHc₁C (ho i)))
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hH (ht i a))
        _ = _ := by ring
  unfold poissonRectangleVolumeSideWeightedSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change _ ≤ 14 * H ^ 2 * (g i ^ 2 + o i ^ 2 + ∑ a, (t i a) ^ 2)
  simpa only [v, d, mul_pow, Real.sq_sqrt (poissonRectangleSideLength_pos _ _).le] using
    square_bounds H (g i) (o i) (v i) (d i) (t i) (mul_nonneg (hsize i) (norm_nonneg _))
      (fun a => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (hv i) (hd i)

/-- The physical velocity-gradient norm of the two momentum components. -/
def stokesVelocityGradientNorm {Ω : Opens V} (v : StokesVelocity Ω) : ℝ :=
  Real.sqrt (∑ k : Fin 2, gradNorm (v k) ^ 2)

/-- The gradient-pressure energy used in the continuous stability condition in
[elman2014finite], §3.4.2. -/
def stokesMixedGradientEnergy {Ω : Opens V} {X : Submodule ℝ (StokesVelocity Ω)}
    {Q : Submodule ℝ (StokesPressure Ω)} (z : StokesDiscretePair Ω X Q) : ℝ :=
  Real.sqrt (stokesVelocityGradientNorm (z.fst : StokesVelocity Ω) ^ 2 + ‖z.snd‖ ^ 2)

/-- Continuous B-stability in the gradient-pressure energy of
[elman2014finite], §3.4.2, with the signed test supremum used there. -/
def stokesGradientBStability (Ω : Opens V) (X : Submodule ℝ (StokesVelocity Ω))
    (Q : Submodule ℝ (StokesPressure Ω)) (γ : ℝ) : Prop :=
  ∀ y : StokesDiscretePair Ω X Q, γ * stokesMixedGradientEnergy y ≤
    ⨆ z : {z : StokesDiscretePair Ω X Q // 0 < stokesMixedGradientEnergy z},
      stokesDiscreteMixedForm Ω X Q y z.1 / stokesMixedGradientEnergy z.1

private theorem gradNorm_component_le_velocityGradientNorm {Ω : Opens V}
    (v : StokesVelocity Ω) (k : Fin 2) : gradNorm (v k) ≤ stokesVelocityGradientNorm v := by
  unfold stokesVelocityGradientNorm
  apply (sq_le_sq₀ (gradNorm_nonneg _) (Real.sqrt_nonneg _)).mp
  have hsum : 0 ≤ ∑ j : Fin 2, gradNorm (v j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt hsum]
  exact Finset.single_le_sum (f := fun j : Fin 2 => gradNorm (v j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

private theorem velocityGradientNorm_le_norm {Ω : Opens V} (v : StokesVelocity Ω) :
    stokesVelocityGradientNorm v ≤ ‖v‖ := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ =>
    pow_le_pow_left₀ (gradNorm_nonneg _) (gradNorm_le_norm _) 2)

set_option maxHeartbeats 7000000 in
-- The vector velocity trace kernel and its two scalar component traces interact.
/-- Mesh-uniform reliability from a physical momentum residual identity.
The discrete hypothesis is the stabilized mixed equation on the assembled
homogeneous Q₁ tests with the same load as the exact momentum equation. -/
theorem stokesRectangleReliability_of_momentumDual_of_stability (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      (∀ i a, PoissonRectangleAveragingSideChain M R D i a) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (r : Fin 2 → ∀ i, StokesPressure (M.cells i).cell)
        (s : Fin 2 → ∀ e, Lp ℝ 2 (poissonRectangleSideMeasure M e)),
      (∀ k e, e ∈ D → s k e = 0) →
      ∀ (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
        (Q Qh : Submodule ℝ (StokesPressure Ω))
        (c : StokesPressure Ω →L[ℝ] StokesPressure Ω →L[ℝ] ℝ)
        (ℓ : StokesVelocity Ω →L[ℝ] ℝ) {γ : ℝ}, 0 < γ →
      let tr := M.triangulation.traceFamily hI
      let X := (stokesBoundaryTrace Ω tr (M.essentialSides D)).ker
      (stokesBStability Ω X Q γ ∨ stokesGradientBStability Ω X Q γ) →
      (u - w) ∈ X → (p - ph) ∈ Q →
      (∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v) →
      stokesDivergence Ω u = 0 →
      (∀ (v : StokesVelocity Ω), (∀ k, v k ∈ M.q1TestSpace tr D) → ∀ q : Qh,
        stabilizedStokesMixedForm Ω c (w, ph) (v, q) = stokesMixedLoad Ω ℓ (v, q)) →
      (∀ v : X, ℓ v - stokesVelocityForm Ω w v + stokesPressureForm Ω ph v =
        ∑ k, poissonRectangleVolumeSideDual M R (r k) (s k) ((v : StokesVelocity Ω) k)) →
      Real.sqrt (∑ k : Fin 2, gradNorm ((u - w) k) ^ 2) + ‖p - ph‖ ≤
        (C / γ) * Real.sqrt (stokesRectangleForcedEstimatorSq M R D r s w +
          stokesRectangleResidualOscillationSq M r s) := by
  obtain ⟨L, hL, hdualBound⟩ := poissonRectangleVolumeSideDual_bound_of_sideChains ρ hρ
  obtain ⟨K, hK, hWeighted⟩ := stokesRectangleWeightedSq_le_correction_oscillation ρ hρ
  let C := max (2 * L) 1 * Real.sqrt K
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hC : 0 < C := mul_pos (zero_lt_one.trans_le (le_max_right _ _))
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hK))
  refine ⟨4 * C, by positivity, ?_⟩
  intro Ω I _ M R hI D hD hchains ha r s hs u w p ph Q Qh c ℓ γ hγ tr X hstab he hp
    hMom hDiv hdisc hdual
  classical
  let E := stokesRectangleForcedEstimatorSq M R D r s w + stokesRectangleResidualOscillationSq M r s
  let η := Real.sqrt E
  let d (k : Fin 2) := poissonRectangleVolumeSideWeightedSq M (r k) (s k)
  let F (k : Fin 2) := poissonRectangleVolumeSideDual M R (r k) (s k)
  let g (k : Fin 2) (i : I) :=
    gradNorm (stokesRectangleMomentumCorrection M R D (r k) (s k) i : H[(M.cells i).cell]) ^ 2
  let o (k : Fin 2) (i : I) := (volumeOsc M (r k) i) ^ 2 + ∑ a, (sideOsc M (s k) i a) ^ 2
  let Dsq := ∑ i, ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖ ^ 2
  have hDsq : 0 ≤ Dsq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg (k : Fin 2) : 0 ≤ ∑ i, g k i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ho (k : Fin 2) : 0 ≤ ∑ i, o k i :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hη (k : Fin 2) : Real.sqrt (d k) ≤ Real.sqrt K * η := by
    rw [← Real.sqrt_mul hK₀]
    apply Real.sqrt_le_sqrt
    have h := hWeighted M R D ha (r k) (s k) (hs k)
    change d k ≤ K * ∑ i, (g k i + (volumeOsc M (r k) i) ^ 2 +
      ∑ a, (sideOsc M (s k) i a) ^ 2) at h
    simp_rw [add_assoc] at h
    rw [Finset.sum_add_distrib] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK₀)
    change (∑ i, g k i) + (∑ i, o k i) ≤ ((∑ j, ∑ i, g j i) + Dsq) + (∑ j, ∑ i, o j i)
    exact add_le_add ((Finset.single_le_sum (fun j _ => hg j) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_right hDsq)) (Finset.single_le_sum (fun j _ => ho j) (Finset.mem_univ k))
  have hηdiv : ‖stokesDivergence Ω w‖ ≤ η := by
    rw [← Real.sqrt_sq (norm_nonneg (stokesDivergence Ω w))]
    apply Real.sqrt_le_sqrt
    have hh : Dsq = ‖stokesDivergence Ω w‖ ^ 2 :=
      (poissonRectanglePartition_LpTwo_sq_sum M.toPoissonRectanglePartition _).symm
    rw [← hh]
    change Dsq ≤ ((∑ k, ∑ i, g k i) + Dsq) + (∑ k, ∑ i, o k i)
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => hg k)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => ho k))
  have htrace (v : X) (k : Fin 2) : poissonBoundaryTrace tr (M.essentialSides D)
      ((v : StokesVelocity Ω) k) = 0 :=
    congrArg (fun z : StokesBoundaryValues
      (M.triangulation.boundaryData.σ.restrict (M.essentialSides D)) => z k) v.property
  have horth (k : Fin 2) (v : H[Ω]) (hv : v ∈ M.q1TestSpace tr D) : F k v = 0 := by
    let a : StokesVelocity Ω := PiLp.single 2 k v
    have ha (j : Fin 2) : a j ∈ M.q1TestSpace tr D := by
      by_cases hj : j = k
      · subst j
        simpa only [a, PiLp.single_eq_same] using hv
      · simp only [a, PiLp.single_eq_of_ne 2 hj]
        exact Submodule.zero_mem _
    have haX : a ∈ X := by
      change stokesBoundaryTrace Ω tr (M.essentialSides D) a = 0
      apply PiLp.ext
      intro j
      rw [stokesBoundaryTrace_apply]
      change poissonBoundaryTrace tr (M.essentialSides D) (a j) = 0
      exact (inf_le_right : M.q1TestSpace tr D ≤
        (poissonBoundaryTrace tr (M.essentialSides D)).ker) (ha j)
    have hm := hdisc a ha 0
    simp only [stabilizedStokesMixedForm_apply, stokesMixedForms_apply, stokesMixedLoad_apply,
      Submodule.coe_zero, sub_zero, map_zero, zero_apply] at hm
    have h := hdual ⟨a, haX⟩
    change ℓ a - stokesVelocityForm Ω w a + stokesPressureForm Ω ph a =
      ∑ j, F j (a j) at h
    rw [show ℓ a - stokesVelocityForm Ω w a + stokesPressureForm Ω ph a = 0 by
      linarith only [hm], Finset.sum_eq_single k] at h
    · simpa only [a, PiLp.single_eq_same] using h.symm
    · intro j _ hj
      simp only [a, PiLp.single_eq_of_ne 2 hj, map_zero]
    · simp
  have hM (v : X) : |stokesVelocityForm Ω (u - w) v - stokesPressureForm Ω (p - ph) v| ≤
      (2 * L) * (Real.sqrt K * η) * stokesVelocityGradientNorm (v : StokesVelocity Ω) := by
    have hm :
        stokesVelocityForm Ω (u - w) v - stokesPressureForm Ω (p - ph) v =
          ∑ k, F k ((v : StokesVelocity Ω) k) := by
      rw [map_sub, sub_apply, map_sub, sub_apply]
      linarith only [hMom v, hdual v]
    rw [hm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k : Fin 2,
          L * stokesVelocityGradientNorm (v : StokesVelocity Ω) * (Real.sqrt K * η) := by
        refine Finset.sum_le_sum fun k _ => ?_
        let z := (v : StokesVelocity Ω) k
        have hz := hdualBound M R hI D hD hchains ha (r k) (s k) (horth k) z (htrace v k)
        exact hz.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left
            (gradNorm_component_le_velocityGradientNorm (v : StokesVelocity Ω) k) hL.le)
          (hη k) (Real.sqrt_nonneg _) (mul_nonneg hL.le (Real.sqrt_nonneg _)))
      _ = _ := by rw [Fin.sum_univ_two]; ring
  let y : StokesDiscretePair Ω X Q := WithLp.toLp 1 (⟨u - w, he⟩, ⟨p - ph, hp⟩)
  let N (z : StokesDiscretePair Ω X Q) :=
    stokesVelocityGradientNorm (z.fst : StokesVelocity Ω) + ‖z.snd‖
  have hres (z : StokesDiscretePair Ω X Q) :
      |stokesDiscreteMixedForm Ω X Q y z| ≤ C * η * N z := by
    rw [stokesDiscreteMixedForm_apply, stokesMixedForms_apply]
    change |stokesVelocityForm Ω (u - w) z.fst - stokesPressureForm Ω z.snd (u - w) -
      stokesPressureForm Ω (p - ph) z.fst| ≤ C * η * N z
    have hpress : -stokesPressureForm Ω z.snd (u - w) =
        ⟪(z.snd : StokesPressure Ω), stokesDivergence Ω w⟫_ℝ := by
      change -⟪(z.snd : StokesPressure Ω), stokesDivergence Ω (u - w)⟫_ℝ = _
      rw [map_sub, hDiv, zero_sub, inner_neg_right, neg_neg]
    rw [sub_right_comm, sub_eq_add_neg, hpress]
    refine (abs_add_le _ _).trans ?_
    dsimp only [N]
    rw [mul_add]
    refine add_le_add ((hM z.fst).trans ?_) ((abs_real_inner_le_norm _ _).trans ?_)
    · dsimp only [C]
      rw [mul_assoc (max (2 * L) 1)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.sqrt_nonneg _)
    · have hCK : 1 ≤ C := by
        simpa only [one_mul] using mul_le_mul (le_max_right (2 * L) 1)
          (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hK) zero_le_one
          ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_right _ _))
      calc
        _ ≤ ‖z.snd‖ * η := mul_le_mul_of_nonneg_left hηdiv (norm_nonneg _)
        _ = 1 * η * ‖z.snd‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg _)) (norm_nonneg _)
  change N y ≤ (4 * C / γ) * η
  rw [div_mul_eq_mul_div, le_div_iff₀' hγ]
  have hNnorm (z : StokesDiscretePair Ω X Q) : N z ≤ ‖z‖ := by
    rw [WithLp.prod_norm_eq_of_L1]
    exact add_le_add (velocityGradientNorm_le_norm _) le_rfl
  rcases hstab with hfull | henergy
  · have hnorm : ‖stokesDiscreteMixedForm Ω X Q y‖ ≤ C * η := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro z
      rw [Real.norm_eq_abs]
      exact (hres z).trans (mul_le_mul_of_nonneg_left (hNnorm z) (by positivity))
    calc
      γ * N y ≤ γ * ‖y‖ := mul_le_mul_of_nonneg_left (hNnorm y) hγ.le
      _ ≤ C * η := (hfull y).trans hnorm
      _ ≤ (4 * C) * η := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · have hNenergy (z : StokesDiscretePair Ω X Q) :
        N z ≤ 2 * stokesMixedGradientEnergy z := by
      let a := stokesVelocityGradientNorm (z.fst : StokesVelocity Ω)
      let b := ‖z.snd‖
      have ha : 0 ≤ a := Real.sqrt_nonneg _
      have hb : 0 ≤ b := norm_nonneg _
      change a + b ≤ 2 * Real.sqrt (a ^ 2 + b ^ 2)
      have ha' : a ≤ Real.sqrt (a ^ 2 + b ^ 2) :=
        (Real.sqrt_sq ha).symm.le.trans (Real.sqrt_le_sqrt
          (le_add_of_nonneg_right (sq_nonneg _)))
      have hb' : b ≤ Real.sqrt (a ^ 2 + b ^ 2) :=
        (Real.sqrt_sq hb).symm.le.trans (Real.sqrt_le_sqrt
          (le_add_of_nonneg_left (sq_nonneg _)))
      rw [two_mul]
      exact add_le_add ha' hb'
    let E := stokesMixedGradientEnergy (Ω := Ω) (X := X) (Q := Q)
    have hEN (z : StokesDiscretePair Ω X Q) : 0 ≤ E z := Real.sqrt_nonneg _
    by_cases hy : E y = 0
    · have hy' := hNenergy y
      change N y ≤ 2 * E y at hy'
      rw [hy, mul_zero] at hy'
      exact (mul_nonpos_of_nonneg_of_nonpos hγ.le hy').trans (by positivity)
    · let : Nonempty {z : StokesDiscretePair Ω X Q // 0 < E z} :=
        ⟨y, lt_of_le_of_ne (hEN y) (Ne.symm hy)⟩
      have hb : (⨆ z : {z : StokesDiscretePair Ω X Q // 0 < E z},
          stokesDiscreteMixedForm Ω X Q y z.1 / E z.1) ≤ 2 * (C * η) := by
        apply ciSup_le
        intro z
        apply (div_le_iff₀ z.2).2
        calc
          _ ≤ |stokesDiscreteMixedForm Ω X Q y z.1| := le_abs_self _
          _ ≤ C * η * N z.1 := hres z.1
          _ ≤ C * η * (2 * E z.1) :=
            mul_le_mul_of_nonneg_left (hNenergy z.1) (by positivity)
          _ = _ := by ring
      have hs : γ * E y ≤ 2 * (C * η) := (henergy y).trans hb
      calc
        γ * N y ≤ γ * (2 * E y) := mul_le_mul_of_nonneg_left (hNenergy y) hγ.le
        _ = 2 * (γ * E y) := by ring
        _ ≤ 2 * (2 * (C * η)) := mul_le_mul_of_nonneg_left hs zero_le_two
        _ = _ := by ring

set_option maxHeartbeats 4000000 in
-- The stability wrapper elaborates the full dependent fitted mesh data.
/-- The same bound in the full Sobolev sum norm. -/
theorem stokesRectangleReliability_of_momentumDual (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      (∀ i a, PoissonRectangleAveragingSideChain M R D i a) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (r : Fin 2 → ∀ i, StokesPressure (M.cells i).cell)
        (s : Fin 2 → ∀ e, Lp ℝ 2 (poissonRectangleSideMeasure M e)),
      (∀ k e, e ∈ D → s k e = 0) →
      ∀ (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
        (Q Qh : Submodule ℝ (StokesPressure Ω))
        (c : StokesPressure Ω →L[ℝ] StokesPressure Ω →L[ℝ] ℝ)
        (ℓ : StokesVelocity Ω →L[ℝ] ℝ) {γ : ℝ}, 0 < γ →
      let tr := M.triangulation.traceFamily hI
      let X := (stokesBoundaryTrace Ω tr (M.essentialSides D)).ker
      stokesBStability Ω X Q γ →
      (u - w) ∈ X → (p - ph) ∈ Q →
      (∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v) →
      stokesDivergence Ω u = 0 →
      (∀ (v : StokesVelocity Ω), (∀ k, v k ∈ M.q1TestSpace tr D) → ∀ q : Qh,
        stabilizedStokesMixedForm Ω c (w, ph) (v, q) = stokesMixedLoad Ω ℓ (v, q)) →
      (∀ v : X, ℓ v - stokesVelocityForm Ω w v + stokesPressureForm Ω ph v =
        ∑ k, poissonRectangleVolumeSideDual M R (r k) (s k) ((v : StokesVelocity Ω) k)) →
      Real.sqrt (∑ k : Fin 2, gradNorm ((u - w) k) ^ 2) + ‖p - ph‖ ≤
        (C / γ) * Real.sqrt (stokesRectangleForcedEstimatorSq M R D r s w +
          stokesRectangleResidualOscillationSq M r s) := by
  obtain ⟨C, hC, h⟩ := stokesRectangleReliability_of_momentumDual_of_stability ρ hρ
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M R hI D hD hchains ha r s hs u w p ph Q Qh c ℓ γ hγ tr X hstab
  exact h M R hI D hD hchains ha r s hs u w p ph Q Qh c ℓ hγ (.inl hstab)

end

end ElmanSilvesterWathen.Chapter03
