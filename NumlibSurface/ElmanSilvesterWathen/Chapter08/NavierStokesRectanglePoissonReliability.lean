/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesRectanglePoissonRecovery
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesRectangularReliability

/-! # Reliability of the physical rectangular Navier–Stokes Poisson estimator -/

namespace ElmanSilvesterWathen.Chapter08

section EstimatorComparison

open Chapter01 Chapter03 MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," Ω "]" => SobolevEuclidean 2 k 2 Ω

section Oscillations

variable {D : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh D I)
  (R : PoissonRectangleSideRefinement M) (B : Finset (I × Fin 4))

local notation "P" => StokesPressure D
local notation "C°[" i "]" => PoissonRectangle.cell (M.cells i)
local notation "ΓN" => frontier (D : Set V) \ M.essentialSides B

private abbrev volumeOsc (ν : ℝ) (f : Fin 2 → P)
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]) (i : I) (j : Fin 2) : ℝ :=
  let T := M.cells i
  let p := (navierStokesRectangleCellResiduals M ν f w r i).1 j
  T.size * ‖p - rectangleCenterWeightedProjection T p‖

private abbrev sideOsc (ν : ℝ)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]) (i : I) (j : Fin 2) (a : Fin 4) : ℝ :=
  let T := M.cells i
  let s := navierStokesRectangleSideResidual M R ν (M.measurableSet_essentialSides B)
    gN w r j (i, a)
  let projected : Lp ℝ 2 (poissonRectangleSideMeasure M (i, a)) :=
    rectangleMidpointWeightedProjection T a s
  Real.sqrt (poissonRectangleSideLength T a) * ‖s - projected‖

/-- The oscillation left after recovering the center and side midpoint moments. -/
def navierStokesRectangularOscillationSq (ν : ℝ) (f : Fin 2 → P)
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]) : ℝ :=
  ∑ i, ∑ j, ((volumeOsc M ν f w r i j) ^ 2 + ∑ a, (sideOsc M R B ν gN w r i j a) ^ 2)

end Oscillations

private theorem square_volume_sides_le (K x o V₀ : ℝ) (E s : Fin 4 → ℝ)
    (hV₀ : 0 ≤ V₀) (hE : ∀ a, 0 ≤ E a)
    (hV : V₀ ≤ K * (x + o)) (hS : ∀ a, E a ≤ K * (x + o + s a)) :
    V₀ ^ 2 + ∑ a, E a ^ 2 ≤ 14 * K ^ 2 * (x ^ 2 + o ^ 2 + ∑ a, s a ^ 2) := by
  have hV' : V₀ ^ 2 ≤ K ^ 2 * (2 * (x ^ 2 + o ^ 2)) := by
    calc
      _ ≤ (K * (x + o)) ^ 2 := pow_le_pow_left₀ hV₀ hV 2
      _ = K ^ 2 * (x + o) ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (x - o)]) (sq_nonneg K)
  have hE' (a : Fin 4) : E a ^ 2 ≤ K ^ 2 * (3 * (x ^ 2 + o ^ 2 + s a ^ 2)) := by
    calc
      _ ≤ (K * (x + o + s a)) ^ 2 := pow_le_pow_left₀ (hE a) (hS a) 2
      _ = K ^ 2 * (x + o + s a) ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        nlinarith only [sq_nonneg (x - o), sq_nonneg (x - s a), sq_nonneg (o - s a)]) (sq_nonneg K)
  calc
    _ ≤ K ^ 2 * (2 * (x ^ 2 + o ^ 2)) + ∑ a, K ^ 2 * (3 * (x ^ 2 + o ^ 2 + s a ^ 2)) :=
      add_le_add hV' (Finset.sum_le_sum fun a _ => hE' a)
    _ = 14 * K ^ 2 * (x ^ 2 + o ^ 2) + 3 * K ^ 2 * ∑ a, s a ^ 2 := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      have h := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => sq_nonneg (s a))
      have hh : 0 ≤ K ^ 2 * ∑ a, s a ^ 2 := mul_nonneg (sq_nonneg _) h
      nlinarith only [hh]

set_option maxHeartbeats 6000000 in
-- Square and regroup the dependent physical cell and arclength residual sums.
/-- The energy of the physical local Poisson corrections and the unresolved
volume and side moments control the explicit residual indicator. -/
theorem navierStokesRectangularExplicitEstimatorSq_le_implicit_oscillation
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ K > 0, ∀ {D : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh D I) (R : PoissonRectangleSideRefinement M)
      (B : Finset (I × Fin 4)) (_hB : ∀ e ∈ B, poissonRectangleIsBoundarySide M R e)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) {ν : ℝ} (hν : 0 < ν)
      (f : Fin 2 → StokesPressure D)
      (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict
        (frontier (D : Set V) \ M.essentialSides B)))
      (w : ∀ i, Fin 2 → H[2,(M.cells i).cell]) (r : ∀ i, H[1,(M.cells i).cell]),
    navierStokesRectangularExplicitEstimatorSq M R B ν f gN w r ≤ K *
      (max (ν ^ 2) 1 * (navierStokesRectangleImplicitEstimator M R B hν f gN w r) ^ 2 +
        navierStokesRectangularOscillationSq M R B ν f gN w r) := by
  obtain ⟨C, hC, hP⟩ := poissonRectangle_poincare_mean_zero
  let C₀ := 9 / 4 * Real.sqrt (256 / 45) * ρ
  let C₁ := (9 / 2) * Real.sqrt ρ
  have h₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have h₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  let H := 1 + C₀ + C₁ * (C + 1)
  have hH : 1 ≤ H := by dsimp [H]; nlinarith only [h₀, h₁, hC.le, mul_nonneg h₁ hC.le]
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hC₀ : C₀ ≤ H := by dsimp [H]; nlinarith only [h₁, mul_nonneg h₁ hC.le]
  have hC₁ : C₁ ≤ H := by dsimp [H]; nlinarith only [h₀, mul_nonneg h₁ hC.le]
  have hCC₁ : C₁ * C ≤ H := by dsimp [H]; nlinarith only [h₀, h₁]
  have hK : 1 ≤ 14 * H ^ 2 := by nlinarith only [hH, sq_nonneg (H - 1)]
  refine ⟨14 * H ^ 2, zero_lt_one.trans_le hK, ?_⟩
  intro D I _ M R B hB ha ν hν f gN w r
  let u (i : I) (j : Fin 2) := gradNorm
    (navierStokesRectangleLocalPoissonCorrection M R B hν f gN w r i j :
      H[1,(M.cells i).cell])
  let v (i : I) (j : Fin 2) :=
    (M.cells i).size * ‖(navierStokesRectangleCellResiduals M ν f w r i).1 j‖
  let e (i : I) (j : Fin 2) (a : Fin 4) := Real.sqrt (poissonRectangleSideLength (M.cells i) a) *
    ‖navierStokesRectangleSideResidual M R ν (M.measurableSet_essentialSides B) gN w r j (i, a)‖
  let o (i : I) (j : Fin 2) := volumeOsc M ν f w r i j
  let s (i : I) (j : Fin 2) (a : Fin 4) := sideOsc M R B ν gN w r i j a
  have hsize (i : I) : 0 ≤ (M.cells i).size :=
    (M.cells i).width_pos.le.trans (le_max_left _ _)
  have ho (i : I) (j : Fin 2) : 0 ≤ o i j := mul_nonneg (hsize i) (norm_nonneg _)
  have hs (i : I) (j : Fin 2) (a : Fin 4) : 0 ≤ s i j a :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hu (i : I) (j : Fin 2) : 0 ≤ ν * u i j := mul_nonneg hν.le (gradNorm_nonneg _)
  have hv (i : I) (j : Fin 2) : v i j ≤ H * (ν * u i j + o i j) := by
    refine (navierStokesRectangle_volumeResidual_le_correction M R B hν f gN w r i j).trans ?_
    change _ + o i j ≤ _
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (hu i j)) ?_
    · exact (mul_le_mul_of_nonneg_left (ha i) (by positivity)).trans hC₀
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hH (ho i j)
  have he (i : I) (j : Fin 2) (a : Fin 4) : e i j a ≤ H * (ν * u i j + o i j + s i j a) := by
    classical
    by_cases hsA : a ∈ poissonRectangleActiveBubbleSides B i
    · let T := M.cells i
      let g := navierStokesRectangleSideResidual M R ν (M.measurableSet_essentialSides B)
        gN w r j (i, a)
      have hm := navierStokesRectangle_sideMoment_le_correction M R B hC.le hP hν f gN w r i j a hsA
      refine (rectangle_sideResidual_le_of_midpoint_moment T a g).trans ?_
      have hca : (9 / 2) * Real.sqrt T.aspect ≤ C₁ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ha i)) (by norm_num)
      have hb : |rectangleMidpointResidualMoment T a g| ≤
          3 * Real.sqrt T.aspect * (ν * u i j + C * o i j) := by
        convert hm using 1
        ring
      change (3 / 2) * |rectangleMidpointResidualMoment T a g| + s i j a ≤ _
      refine (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) le_rfl).trans ?_
      rw [show (3 / 2 : ℝ) * (3 * Real.sqrt T.aspect * (ν * u i j + C * o i j)) =
        ((9 / 2) * Real.sqrt T.aspect) * (ν * u i j + C * o i j) by ring]
      have hloc := mul_le_mul_of_nonneg_right hca (add_nonneg (hu i j) (mul_nonneg hC.le (ho i j)))
      refine (add_le_add hloc le_rfl).trans ?_
      calc
        _ = C₁ * (ν * u i j) + (C₁ * C) * o i j + s i j a := by ring
        _ ≤ H * (ν * u i j) + H * o i j + H * s i j a :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC₁ (hu i j))
            (mul_le_mul_of_nonneg_right hCC₁ (ho i j)))
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hH (hs i j a))
        _ = _ := by ring
    · have hd : (i, a) ∈ B := by
        simpa [poissonRectangleActiveBubbleSides] using hsA
      have hzero := navierStokesRectangleSideResidual_eq_zero_of_essential M R B hB ν gN w r j _ hd
      change Real.sqrt _ * ‖navierStokesRectangleSideResidual M R ν
        (M.measurableSet_essentialSides B) gN w r j (i, a)‖ ≤ _
      rw [hzero, norm_zero, mul_zero]
      exact mul_nonneg hH₀ (add_nonneg (add_nonneg (hu i j) (ho i j)) (hs i j a))
  have hcell (i : I) (j : Fin 2) :
      (v i j) ^ 2 + ∑ a, (e i j a) ^ 2 ≤
        14 * H ^ 2 * ((ν * u i j) ^ 2 + (o i j) ^ 2 + ∑ a, (s i j a) ^ 2) :=
    square_volume_sides_le H (ν * u i j) (o i j) (v i j) (e i j) (s i j)
      (mul_nonneg (hsize i) (norm_nonneg _))
      (fun _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (hv i j) (he i j)
  let δ (i : I) := ‖(navierStokesRectangleCellResiduals M ν f w r i).2‖ ^ 2
  let L := max (ν ^ 2) 1
  have hL₀ : 0 ≤ L := zero_le_one.trans (le_max_right _ _)
  have hmain (i : I) (j : Fin 2) :
      (v i j) ^ 2 + ∑ a, (e i j a) ^ 2 ≤
        14 * H ^ 2 * (L * (u i j) ^ 2 + ((o i j) ^ 2 + ∑ a, (s i j a) ^ 2)) := by
    apply (hcell i j).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_pow, add_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) le_rfl
  have hδ (i : I) : δ i ≤ 14 * H ^ 2 * (L * δ i) := by
    have h : δ i ≤ L * δ i := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right (ν ^ 2) 1)
        (sq_nonneg ‖(navierStokesRectangleCellResiduals M ν f w r i).2‖)
    exact h.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hK (mul_nonneg hL₀ (sq_nonneg _)))
  unfold navierStokesRectangularExplicitEstimatorSq poissonRectangleVolumeSideWeightedSq
    navierStokesRectangleImplicitEstimator navierStokesRectangularOscillationSq
  rw [navierStokesPoissonEstimator_sq]
  have hleft : (∑ j, ∑ i, ((M.cells i).size ^ 2 *
      ‖(navierStokesRectangleCellResiduals M ν f w r i).1 j‖ ^ 2 +
        ∑ a, poissonRectangleSideLength (M.cells i) a *
          ‖navierStokesRectangleSideResidual M R ν (M.measurableSet_essentialSides B)
            gN w r j (i, a)‖ ^ 2)) =
      ∑ i, ∑ j, ((v i j) ^ 2 + ∑ a, (e i j a) ^ 2) := by
    simp only [v, e, mul_pow, Real.sq_sqrt (poissonRectangleSideLength_pos _ _).le]
    exact Finset.sum_comm
  rw [hleft]
  change (∑ i, ∑ j, ((v i j) ^ 2 + ∑ a, (e i j a) ^ 2)) + (∑ i, δ i) ≤
    14 * H ^ 2 * (L * (∑ i, ((∑ j, (u i j) ^ 2) + δ i)) +
      ∑ i, ∑ j, ((o i j) ^ 2 + ∑ a, (s i j a) ^ 2))
  refine (add_le_add
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hmain i j)
    (Finset.sum_le_sum fun i _ => hδ i)).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end
end EstimatorComparison

section ImplicitReliability

open Chapter01 Chapter03 MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," Ω "]" => SobolevEuclidean 2 k 2 Ω

private theorem sqrt_add_le_sum_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
  have h₁ := Real.sq_sqrt ha
  have h₂ := Real.sq_sqrt hb
  have h₃ := Real.sq_sqrt (add_nonneg ha hb)
  nlinarith only [h₁, h₂, h₃, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

variable {D : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh D I)
  (R : PoissonRectangleSideRefinement M) (B : Finset (I × Fin 4))
  (hI : M.triangulation.InteriorEdgesSubset)
  (A : NavierStokesL4Embedding D) (Q : Submodule ℝ (StokesPressure D))

local notation "U" => StokesVelocity D
local notation "P" => StokesPressure D
local notation "C°[" i "]" => PoissonRectangle.cell (M.cells i)
local notation "ΓD" => M.essentialSides B
local notation "ΓN" => frontier (D : Set V) \ ΓD
local notation "T_D" => stokesBoundaryTrace D (M.triangulation.traceFamily hI) ΓD
local notation "V₀" => homogeneousVelocitySpace D T_D
local notation "ℓ[" f "," g "]" => (navierStokesLoad D f +
  stokesWeakLoad D (stokesBoundaryTrace D (M.triangulation.traceFamily hI) ΓN) g)

set_option maxHeartbeats 5000000 in
-- The estimate uses the physical dual spaces and both dependent families of cell data.
/-- **Proposition 8.9** with explicit oscillation terms. Near a nonsingular
steady solution, the physical local Poisson estimator and the residual
oscillation bound the velocity-gradient and pressure errors. If the oscillation
sum is zero, the bound is in terms of the implicit estimator alone. -/
theorem proposition_8_9_rectangular_with_oscillation
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hB : ∀ e ∈ B, poissonRectangleIsBoundarySide M R e)
    (hchains : ∀ i a, PoissonRectangleAveragingSideChain M R B i a)
    (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    {ν : ℝ} (hν : 0 < ν) (f : Fin 2 → P)
    (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓN))
    {gD : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓD)}
    {u : U} {p : P} (hu : IsWeakNavierStokesForLoad D A T_D gD ν ℓ[f,gN] u p)
    (hJ : (navierStokesWeakJacobian D A T_D Q ν u).IsInvertible) :
    ∃ δ > 0, ∃ C > 0, ∀ x : V₀ × Q, ‖x.1‖ ≤ δ →
      let uh := u - (x.1 : U)
      let ph := p - (x.2 : P)
      ∀ (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]),
      (∀ i j, stokesVelocityOfH2 C°[i] (w i) j = poissonRectangleRestrictH1 M i (uh j)) →
      (∀ i, SobolevMultiIndex.weakDeriv (r i) 0 = poissonRectangleCellResidual M ph i) →
      (∀ v : V₀, (∀ j, (v : U) j ∈ M.q1TestSpace (M.triangulation.traceFamily hI) B) →
        (navierStokesGaugeResidual A T_D Q ν ℓ[f,gN] uh ph).1 v = 0) →
      stokesVelocityGradientNorm (x.1 : U) + ‖(x.2 : P)‖ ≤ C *
        (navierStokesRectangleImplicitEstimator M R B hν f gN w r +
          Real.sqrt (navierStokesRectangularOscillationSq M R B ν f gN w r)) := by
  obtain ⟨δ, hδ, C, hC, hlocal⟩ :=
    navierStokes_rectangular_residual_reliability_of_nonsingular M R B hI A Q
      hρ hB hchains ha ν f gN hu hJ
  obtain ⟨K, hK, hcompare⟩ :=
    navierStokesRectangularExplicitEstimatorSq_le_implicit_oscillation ρ hρ
  let L := max (ν ^ 2) 1
  let L' := max (Real.sqrt L) 1
  have hL : 0 ≤ L := zero_le_one.trans (le_max_right _ _)
  have hL' : 0 < L' := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨δ, hδ, C * Real.sqrt K * L', by positivity, ?_⟩
  intro x hx uh ph w r hw hr horth
  let η := navierStokesRectangleImplicitEstimator M R B hν f gN w r
  let O := navierStokesRectangularOscillationSq M R B ν f gN w r
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hO : 0 ≤ O := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcomp : navierStokesRectangularExplicitEstimatorSq M R B ν f gN w r ≤
      K * (L * η ^ 2 + O) := hcompare M R B hB ha hν f gN w r
  have hr' := hlocal x hx w r hw hr horth
  have hs : Real.sqrt (L * η ^ 2 + O) ≤ L' * (η + Real.sqrt O) := by
    refine (sqrt_add_le_sum_sqrt (mul_nonneg hL (sq_nonneg _)) hO).trans ?_
    rw [Real.sqrt_mul hL, Real.sqrt_sq hη, mul_add]
    have hsqrt := mul_le_mul_of_nonneg_right (le_max_right (Real.sqrt L) 1)
      (Real.sqrt_nonneg O)
    rw [one_mul] at hsqrt
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hη) hsqrt
  calc
    _ ≤ C * Real.sqrt (navierStokesRectangularExplicitEstimatorSq M R B ν f gN w r) := hr'
    _ ≤ C * Real.sqrt (K * (L * η ^ 2 + O)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcomp) hC.le
    _ = C * Real.sqrt K * Real.sqrt (L * η ^ 2 + O) := by rw [Real.sqrt_mul hK.le, mul_assoc]
    _ ≤ C * Real.sqrt K * (L' * (η + Real.sqrt O)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      change C * Real.sqrt K * (L' * (η + Real.sqrt O)) =
        C * Real.sqrt K * L' * (η + Real.sqrt O)
      exact (mul_assoc (C * Real.sqrt K) L' (η + Real.sqrt O)).symm

end
end ImplicitReliability

end ElmanSilvesterWathen.Chapter08
