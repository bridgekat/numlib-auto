/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.RectangularNavierStokesResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleClementDual
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesResidualStability
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectanglePartitionNorm

/-! # Weighted residual reliability for fitted rectangular Navier–Stokes discretizations -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D

section Mesh

variable {D : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh D I)
  (R : PoissonRectangleSideRefinement M) (B : Finset (I × Fin 4))

local notation "U" => StokesVelocity D
local notation "P" => StokesPressure D
local notation "C°[" i "]" => PoissonRectangle.cell (M.cells i)
local notation "ΓD" => M.essentialSides B
local notation "ΓN" => frontier (D : Set V) \ ΓD

private abbrev momentumResiduals (ν : ℝ) (f : Fin 2 → P)
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (j : Fin 2) :=
  fun i => (navierStokesRectangleCellResiduals M ν f w p i).1 j

private abbrev sideResiduals (ν : ℝ)
    (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓN))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) (j : Fin 2) :=
  navierStokesRectangleSideResidual M R ν (M.measurableSet_essentialSides B) gN w p j

/-- The squared explicit indicator uses the weighted momentum and traction
residuals together with the unweighted divergence residual. -/
def navierStokesRectangularExplicitEstimatorSq (ν : ℝ) (f : Fin 2 → P)
    (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓN))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (p : ∀ i, H[1,C°[i]]) : ℝ :=
  (∑ j, poissonRectangleVolumeSideWeightedSq M (momentumResiduals M ν f w p j)
    (sideResiduals M R B ν gN w p j)) +
  ∑ i, ‖(navierStokesRectangleCellResiduals M ν f w p i).2‖ ^ 2

variable (hI : M.triangulation.InteriorEdgesSubset)

local notation "T_D" => stokesBoundaryTrace D (M.triangulation.traceFamily hI) ΓD
local notation "V₀" => homogeneousVelocitySpace D T_D
local notation "ℓ[" f "," g "]" => (navierStokesLoad D f +
  stokesWeakLoad D (stokesBoundaryTrace D (M.triangulation.traceFamily hI) ΓN) g)

omit [Fintype I] in
private theorem component_trace_zero (v : V₀) (j : Fin 2) :
    poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD ((v : U) j) = 0 := by
  have hv : T_D v = 0 := v.property
  exact congrArg (fun z : StokesBoundaryValues
    (M.triangulation.boundaryData.σ.restrict ΓD) => z j) hv

set_option maxHeartbeats 2000000 in
-- The two right-hand sides use dependent cell and side measures.
/-- The momentum row of the exact weak residual is the sum of the two
assembled scalar volume and arclength loads. -/
theorem navierStokesRectangularGaugeResidual_momentum
    (A : NavierStokesL4Embedding D) (Q : Submodule ℝ P) (ν : ℝ) (f : Fin 2 → P)
    (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓN))
    (uh : U) (ph : P) (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]])
    (hw : ∀ i j, stokesVelocityOfH2 C°[i] (w i) j = poissonRectangleRestrictH1 M i (uh j))
    (hr : ∀ i, weakDeriv (r i) 0 = poissonRectangleCellResidual M ph i)
    (v : V₀) :
    (navierStokesGaugeResidual A T_D Q ν ℓ[f,gN] uh ph).1 v =
      ∑ j, poissonRectangleVolumeSideDual M R (momentumResiduals M ν f w r j)
        (sideResiduals M R B ν gN w r j) ((v : U) j) := by
  have h := navierStokesRectangularLocalizedResidual_eq_weak M A hI
    (M.measurableSet_essentialSides B) ν f gN uh v ph 0 w r hw hr v.property
  rw [navierStokesRectangularLocalizedResidual_eq_sum_sides M R ν f
    (M.measurableSet_essentialSides B) gN w r (v : U) 0] at h
  have hq : ∀ i, poissonRectangleCellResidual M (0 : P) i = 0 := fun _ => map_zero _
  have hp0 : stokesPressureForm D (0 : P) uh = 0 := by rw [map_zero, zero_apply]
  simp only [hq, inner_zero_right, Finset.sum_const_zero, add_zero, hp0] at h
  change ℓ[f,gN] v - navierStokesConvection D A uh uh v -
    ν * stokesVelocityForm D uh v + stokesPressureForm D ph v = _
  simp only [poissonRectangleVolumeSideDual_apply]
  linarith only [h]

private theorem momentumResidual_orthogonal_component
    (A : NavierStokesL4Embedding D) (Q : Submodule ℝ P) (ν : ℝ) (f : Fin 2 → P)
    (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓN))
    (uh : U) (ph : P) (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]])
    (hw : ∀ i j, stokesVelocityOfH2 C°[i] (w i) j = poissonRectangleRestrictH1 M i (uh j))
    (hr : ∀ i, weakDeriv (r i) 0 = poissonRectangleCellResidual M ph i)
    (horth : ∀ v : V₀,
      (∀ j, (v : U) j ∈ M.q1TestSpace (M.triangulation.traceFamily hI) B) →
      (navierStokesGaugeResidual A T_D Q ν ℓ[f,gN] uh ph).1 v = 0)
    (j : Fin 2) (z : H[1,D]) (hz : z ∈ M.q1TestSpace (M.triangulation.traceFamily hI) B) :
    poissonRectangleVolumeSideDual M R (momentumResiduals M ν f w r j)
      (sideResiduals M R B ν gN w r j) z = 0 := by
  let u : U := WithLp.toLp 2 (fun k => if k = j then z else 0)
  have hu (k : Fin 2) : u k ∈ M.q1TestSpace (M.triangulation.traceFamily hI) B := by
    change (if k = j then z else 0) ∈ M.q1TestSpace (M.triangulation.traceFamily hI) B
    split_ifs with hk
    · exact hz
    · exact Submodule.zero_mem _
  have ht : T_D u = 0 := by
    apply PiLp.ext
    intro k
    rw [stokesBoundaryTrace_apply]
    exact (inf_le_right : M.q1TestSpace (M.triangulation.traceFamily hI) B ≤
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD).ker) (hu k)
  have h := navierStokesRectangularGaugeResidual_momentum M R B hI A Q ν f gN uh ph w r
    hw hr ⟨u, ht⟩
  rw [horth ⟨u, ht⟩ hu] at h
  have hs (k : Fin 2) :
      poissonRectangleVolumeSideDual M R (momentumResiduals M ν f w r k)
        (sideResiduals M R B ν gN w r k) (u k) =
      if k = j then poissonRectangleVolumeSideDual M R (momentumResiduals M ν f w r k)
        (sideResiduals M R B ν gN w r k) z else 0 := by
    by_cases hk : k = j <;> simp [u, hk]
  exact (by simpa only [hs, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h.symm)

end Mesh

set_option maxHeartbeats 4000000 in
-- The fitted rectangle data and two nested test-space norms elaborate together.
/-- On shape-regular fitted rectangles the physical squared residual indicator
bounds the weak mixed residual when the momentum row vanishes on the discrete
tests. The pressure row uses the unweighted cell divergence norms. -/
theorem navierStokesRectangularGaugeResidual_le_estimator (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {D : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh D I) (R : PoissonRectangleSideRefinement M)
      (B : Finset (I × Fin 4)) (hI : M.triangulation.InteriorEdgesSubset),
      (∀ e ∈ B, poissonRectangleIsBoundarySide M R e) →
      (∀ i a, PoissonRectangleAveragingSideChain M R B i a) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (A : NavierStokesL4Embedding D) (Q : Submodule ℝ (StokesPressure D))
        (ν : ℝ) (f : Fin 2 → StokesPressure D)
        (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict
          (frontier (D : Set V) \ M.essentialSides B)))
        (uh : StokesVelocity D) (ph : StokesPressure D)
        (w : ∀ i, Fin 2 → H[2,(M.cells i).cell]) (r : ∀ i, H[1,(M.cells i).cell]),
      (∀ i j, stokesVelocityOfH2 (M.cells i).cell (w i) j =
        poissonRectangleRestrictH1 M i (uh j)) →
      (∀ i, weakDeriv (r i) 0 = poissonRectangleCellResidual M ph i) →
      let tr := M.triangulation.traceFamily hI
      let traceD := stokesBoundaryTrace D tr (M.essentialSides B)
      let load := navierStokesLoad D f +
        stokesWeakLoad D (stokesBoundaryTrace D tr (frontier (D : Set V) \ M.essentialSides B)) gN
      let residual := navierStokesGaugeResidual A traceD Q ν load uh ph
      (∀ v : homogeneousVelocitySpace D traceD,
        (∀ j, (v : StokesVelocity D) j ∈ M.q1TestSpace tr B) → residual.1 v = 0) →
      ‖residual‖ ≤
        C * Real.sqrt (navierStokesRectangularExplicitEstimatorSq M R B ν f gN w r) := by
  obtain ⟨C, hC, hClément⟩ := poissonRectangleVolumeSideDual_bound_of_sideChains ρ hρ
  let K := max (2 * C) 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨K, hK, ?_⟩
  intro D I _ M R B hI hB hchains ha A Q ν f gN uh ph w r hw hr tr traceD load residual horth
  let ηsq := navierStokesRectangularExplicitEstimatorSq M R B ν f gN w r
  let η := Real.sqrt ηsq
  let d (j : Fin 2) := poissonRectangleVolumeSideWeightedSq M (momentumResiduals M ν f w r j)
    (sideResiduals M R B ν gN w r j)
  have hd (j : Fin 2) : 0 ≤ d j := poissonRectangleVolumeSideWeightedSq_nonneg M _ _
  have hsum : 0 ≤ ∑ j, d j := Finset.sum_nonneg fun j _ => hd j
  have hdiv (i : I) : 0 ≤ ‖(navierStokesRectangleCellResiduals M ν f w r i).2‖ ^ 2 :=
    sq_nonneg _
  have hdsum : 0 ≤ ∑ i, ‖(navierStokesRectangleCellResiduals M ν f w r i).2‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => hdiv i
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hηj (j : Fin 2) : Real.sqrt (d j) ≤ η := by
    apply Real.sqrt_le_sqrt
    change d j ≤ (∑ k, d k) + _
    exact (Finset.single_le_sum (fun k _ => hd k) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_right hdsum)
  have hDivSum : (∑ i, ‖(navierStokesRectangleCellResiduals M ν f w r i).2‖ ^ 2) =
      ‖stokesDivergence D uh‖ ^ 2 := by
    simp only [navierStokesRectangleCellResiduals_continuity M ν f uh w r hw]
    exact (poissonRectanglePartition_LpTwo_sq_sum M.toPoissonRectanglePartition
      (stokesDivergence D uh)).symm
  have hDiv : ‖stokesDivergence D uh‖ ≤ η := by
    rw [← Real.sqrt_sq (norm_nonneg (stokesDivergence D uh)), ← hDivSum]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left hsum)
  have hM : ‖residual.1‖ ≤ (2 * C) * η := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [Real.norm_eq_abs]
    have hpair := navierStokesRectangularGaugeResidual_momentum M R B hI A Q ν f gN
      uh ph w r hw hr v
    change |(navierStokesGaugeResidual A traceD Q ν load uh ph).1 v| ≤ _
    rw [hpair]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j : Fin 2, C * ‖v‖ * η := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hor := momentumResidual_orthogonal_component M R B hI A Q ν f gN
          uh ph w r hw hr horth j
        have hl := hClément M R hI B hB hchains ha _ _ hor
          ((v : StokesVelocity D) j) (component_trace_zero M B hI v j)
        refine hl.trans (mul_le_mul ?_ (hηj j) (Real.sqrt_nonneg _) (by positivity))
        exact mul_le_mul_of_nonneg_left
          ((gradNorm_le_norm _).trans (PiLp.norm_apply_le (v : StokesVelocity D) j)) hC.le
      _ = (2 * C) * η * ‖v‖ := by rw [Fin.sum_univ_two]; ring
  have hP : ‖residual.2‖ ≤ η := by
    apply ContinuousLinearMap.opNorm_le_bound _ hη
    intro q
    change ‖-stokesPressureForm D (q : StokesPressure D) uh‖ ≤ η * ‖q‖
    rw [norm_neg, Real.norm_eq_abs]
    have hq : stokesPressureForm D (q : StokesPressure D) uh =
        ⟪(q : StokesPressure D), stokesDivergence D uh⟫_ℝ := rfl
    rw [hq]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hDiv (norm_nonneg (q : StokesPressure D))).trans_eq
        (mul_comm _ _))
  rw [Prod.norm_def]
  exact max_le
    (hM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη))
    (hP.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right (2 * C) 1) hη))

section PhysicalError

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

set_option maxHeartbeats 4500000 in
-- Combine the two a posteriori estimates on the same dependent velocity and pressure spaces.
/-- The explicit weighted residual bounds the physical gradient and pressure
error locally around a nonsingular steady solution on a fitted rectangular
mesh. The velocity tests are the homogeneous assembled Q₁ test space. -/
theorem navierStokes_rectangular_residual_reliability_of_nonsingular
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hB : ∀ e ∈ B, poissonRectangleIsBoundarySide M R e)
    (hchains : ∀ i a, PoissonRectangleAveragingSideChain M R B i a)
    (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (ν : ℝ) (f : Fin 2 → P)
    (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓN))
    {gD : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓD)}
    {u : U} {p : P} (hu : IsWeakNavierStokesForLoad D A T_D gD ν ℓ[f,gN] u p)
    (hJ : (navierStokesWeakJacobian D A T_D Q ν u).IsInvertible) :
    ∃ δ > 0, ∃ C > 0, ∀ x : V₀ × Q, ‖x.1‖ ≤ δ →
      let uh := u - (x.1 : U)
      let ph := p - (x.2 : P)
      ∀ (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]),
      (∀ i j, stokesVelocityOfH2 C°[i] (w i) j = poissonRectangleRestrictH1 M i (uh j)) →
      (∀ i, weakDeriv (r i) 0 = poissonRectangleCellResidual M ph i) →
      (∀ v : V₀, (∀ j, (v : U) j ∈ M.q1TestSpace (M.triangulation.traceFamily hI) B) →
        (navierStokesGaugeResidual A T_D Q ν ℓ[f,gN] uh ph).1 v = 0) →
      stokesVelocityGradientNorm (x.1 : U) + ‖(x.2 : P)‖ ≤
        C * Real.sqrt (navierStokesRectangularExplicitEstimatorSq M R B ν f gN w r) := by
  obtain ⟨δ, hδ, hlocal⟩ :=
    navierStokesGaugeResidual_controls_error_of_nonsingular A T_D Q hu hJ
  obtain ⟨K, hK, hmesh⟩ := navierStokesRectangularGaugeResidual_le_estimator ρ hρ
  let a := ‖(navierStokesWeakJacobian D A T_D Q ν u).inverse‖
  refine ⟨δ, hδ, 4 * a * K + 1, by positivity, ?_⟩
  intro x hx uh ph w r hw hr horth
  let η := Real.sqrt (navierStokesRectangularExplicitEstimatorSq M R B ν f gN w r)
  let res := navierStokesGaugeResidual A T_D Q ν ℓ[f,gN] uh ph
  have hres : ‖res‖ ≤ K * η := hmesh M R B hI hB hchains ha A Q ν f gN uh ph w r hw hr horth
  have hxres : ‖x‖ ≤ 2 * a * ‖res‖ := hlocal x hx
  have hphys : stokesVelocityGradientNorm (x.1 : U) + ‖(x.2 : P)‖ ≤ ‖x‖ + ‖x‖ :=
    add_le_add ((stokesVelocityGradientNorm_le _).trans (norm_fst_le x)) (norm_snd_le x)
  change stokesVelocityGradientNorm (x.1 : U) + ‖(x.2 : P)‖ ≤ (4 * a * K + 1) * η
  calc
    _ ≤ ‖x‖ + ‖x‖ := hphys
    _ ≤ 2 * a * ‖res‖ + 2 * a * ‖res‖ := add_le_add hxres hxres
    _ ≤ 2 * a * (K * η) + 2 * a * (K * η) := add_le_add
      (mul_le_mul_of_nonneg_left hres (by positivity))
      (mul_le_mul_of_nonneg_left hres (by positivity))
    _ = 4 * a * K * η := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)

end PhysicalError

end
end ElmanSilvesterWathen.Chapter08
