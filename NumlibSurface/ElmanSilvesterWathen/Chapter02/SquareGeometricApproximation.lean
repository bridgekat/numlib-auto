/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareLevelPhysical
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquarePoissonRegularity
import NumlibSurface.ElmanSilvesterWathen.Chapter11.RectangularTraceValues
import NumlibSurface.ElmanSilvesterWathen.Chapter11.Section02

/-! # Mesh-uniform approximation and V-cycle convergence on the physical square -/

open EuclideanSpace MeasureTheory Set
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Chapter07 Chapter11 SobolevMultiIndex Multigrid

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "H₂" => SobolevEuclidean 2 2 2 G
local notation "T" => rectangularCavity_traceFamily zero_lt_one zero_lt_one
local notation "traceD" => BoundaryData.TraceFamily.traceL T 2 ENNReal.ofNat_ne_top
local notation "traceN" => (0 : H[G] →L[ℝ] Lp ℝ 2 (0 : Measure V))

private theorem unitSquareH2_trace_zero_representative (u : H₂)
    (hu : traceD (poissonH2InEnergy u) = 0) :
    ∃ v : V → ℝ, Continuous v ∧ fn u =ᵐ[volume.restrict (G : Set V)] v ∧
      EqOn v 0 (frontier (G : Set V)) := by
  obtain ⟨_, _, _, _, _, _, hrep⟩ :=
    SobolevEuclidean.exists_forall_continuous_ae_eq_of_order_of_hasSobolevExtension
      (m := 2) (p := 2) (rectangularCavity_isSobolevExtensionDomainAll zero_lt_one zero_lt_one)
      (Or.inl (le_refl (2 : ℕ))) (by norm_num)
  obtain ⟨v, hvc, hvae, _, _⟩ := hrep u
  refine ⟨v, hvc, hvae, rectangularCavity_eqOn_frontier_of_ae_eq_zero zero_lt_one zero_lt_one hvc ?_⟩
  have ht := (T).traceL_ae_eq 2 ENNReal.ofNat_ne_top (poissonH2InEnergy u) v hvae hvc.continuousOn
  rw [hu] at ht
  exact ht.symm.trans (Lp.coeFn_zero ℝ 2 (rectangularCavityArclength 1 1))

/-- The homogeneous Galerkin gradient estimate is uniform over all initial
square grids and all their dyadic levels. -/
theorem poissonSquareGalerkinGradientEstimate_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m l,
      poissonGalerkinGradientEstimate traceD traceN (poissonSquareLevelSpace m l)
        (poissonSquareLevelWidth m l 1) C := by
  obtain ⟨C, hC, hgrad⟩ := poissonGalerkinGradientEstimate_q1_of_admissible_interpolant
  refine ⟨C, hC, fun m l => ?_⟩
  let M := poissonSquareLevelMesh m l
  let h := poissonSquareLevelWidth m l 1
  have hh : 0 < h := poissonSquareLevelWidth_pos m l
  refine hgrad traceD traceN M.toPoissonRectanglePartition (poissonSquareLevelSpace m l)
    h hh.le (fun u hu => ?_) (fun i => ?_) (fun i => ?_) (fun f u hu => ?_)
  · exact (T).traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top (poissonSquareLevelSpace_le_zero m l hu)
  · change (M.cells i).aspect ≤ 1
    rw [poissonSquareLevelMesh_cells]
    change max (h / h) (h / h) ≤ 1
    simp only [div_self hh.ne', max_self, le_refl]
  · change (M.cells i).size ≤ h
    rw [poissonSquareLevelMesh_cells]
    simp [PoissonRectangle.size, poissonUniformSquareCell, h]
  · obtain ⟨v, hvc, hv, hb⟩ := unitSquareH2_trace_zero_representative u hu.1
    exact ⟨v, hv, hvc.continuousOn, ⟨M.q1Interp v, poissonSquareLevelMesh_q1Interp_mem m l v hb⟩,
      M.fn_q1Interp_on_cell v⟩

/-- **Equation (2.54)** of [elman2014finite] for the explicitly assembled
homogeneous square bilinear hierarchy. The constant is uniform in the
initial grid and in the refinement level. -/
theorem poissonSquareQ1Approximation_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m,
      poissonApproximationProperty (fun l => poissonSquareLevelMatrix m (l + 1))
        (poissonSquareLevelProlong m) (fun _ => 1) C := by
  obtain ⟨C₁, hC₁, hgrad⟩ := poissonSquareGalerkinGradientEstimate_uniform
  let CΩ := Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2))
  have hCΩ : 0 < CΩ := by
    apply Real.sqrt_pos.2
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨(0 : MultiIndexLE (Fin 2) 2)⟩)
  refine ⟨9 * C₁ * CΩ, by positivity, fun m => ?_⟩
  exact poissonSquareQ1Approximation_of_physicalBases m zero_lt_one hC₁ hCΩ traceD traceN
    (poissonSquareLevelBasis m) (poissonSquareLevelSpace_le_succ m)
    (poissonSquareLevelBasis_stiffness m) (poissonSquareLevelBasis_mass m)
    (poissonSquareLevelBasis_prolong m) (poissonUnitSquare_dirichletH2 traceN) (hgrad m)

/-- **Theorem 2.15** of [elman2014finite] on the assembled physical square
hierarchy. A single rate constant applies to every coarsest grid
and every number of levels. -/
theorem theorem_2_15_physicalSquareQ1 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m k, 0 < k → ∀ l,
      ∀ u x b : EuclideanSpace ℝ (poissonSquareLevel m l),
        Matrix.toEuclideanLin (poissonSquareLevelMatrix m l) u = b →
        let A := Matrix.toEuclideanLin (poissonSquareLevelMatrix m l)
        energyNorm A (u - residualCorrection A (poissonSquareQ1VCycle m k l) b x) ≤
          K / (K + (k : ℝ)) * energyNorm A (u - x) ∧ K / (K + (k : ℝ)) < 1 := by
  obtain ⟨C, _, hC⟩ := poissonSquareQ1Approximation_uniform
  exact ⟨3 * C ^ 2, by positivity, fun m k hk l u x b hu =>
    theorem_2_15_uniformSquareQ1 m (hC m) k hk l u x b hu⟩

end
end ElmanSilvesterWathen.Chapter02
