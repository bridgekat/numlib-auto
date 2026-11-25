/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareP1Hierarchy
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquarePoissonRegularity
import NumlibSurface.ElmanSilvesterWathen.Chapter11.Section02

/-! # Geometric multigrid on the physical right-triangle square hierarchy -/

open EuclideanSpace Filter Matrix MeasureTheory Set SobolevMultiIndex
open scoped ENNReal Kronecker Matrix Topology

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Chapter07 Chapter11 Multigrid

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "H₁" => SobolevEuclidean 2 1 2 G
local notation "H₂" => SobolevEuclidean 2 2 2 G
local notation "Γ" => rectangularCavity_traceFamily zero_lt_one zero_lt_one
local notation "traceD" => BoundaryData.TraceFamily.traceL Γ 2 ENNReal.ofNat_ne_top
local notation "traceN" => (0 : H₁ →L[ℝ] Lp ℝ 2 (0 : Measure V))
local notation "L" => Matrix.toEuclideanLin

/-- The physical level stiffness, assembled in the interior vertex basis. -/
def poissonSquareP1LevelMatrix (m l : ℕ) :
    Matrix (poissonSquareLevel m l) (poissonSquareLevel m l) ℝ :=
  poissonStiffness (poissonSquareP1LevelBasis m l)

private theorem squareP1StiffnessStencil_posDef (n : ℕ) : (squareP1StiffnessStencil n).PosDef := by
  let K := symmTridiagonalToeplitz n (-1 : ℝ) 2
  change (K ⊕ₖ K).PosDef
  have hK := posDef_symmTridiagonalToeplitz_neg_one_two n
  exact posDef_kroneckerSum hK hK

/-- The diagonal of the assembled triangular matrix is the scalar four. -/
theorem poissonSquareP1LevelMatrix_diag (m l : ℕ) (i : poissonSquareLevel m l) :
    poissonSquareP1LevelMatrix m l i i = 4 := by
  rw [poissonSquareP1LevelMatrix, poissonSquareP1LevelBasis_stiffness]
  simp [squareP1StiffnessStencil, Matrix.kroneckerMap_apply]
  norm_num

private theorem poissonSquareP1LevelMatrix_posDef (m l : ℕ) :
    (poissonSquareP1LevelMatrix m l).PosDef := by
  rw [poissonSquareP1LevelMatrix, poissonSquareP1LevelBasis_stiffness]
  exact squareP1StiffnessStencil_posDef _

private theorem squareP1StiffnessStencil_eigenvalue_bounds (n : ℕ) (t : ℝ)
    (ht : Module.End.HasEigenvalue (L (squareP1StiffnessStencil n)) t) : 0 < t ∧ t ≤ 8 := by
  let K := symmTridiagonalToeplitz n (-1 : ℝ) 2
  change Module.End.HasEigenvalue (L (K ⊕ₖ K)) t at ht
  have hK := isSymmetricBoundedBy_symmTridiagonalToeplitz n (-1) 2
  have hbound := (isSymmetricBoundedBy_kroneckerSum hK hK).re_mem_Icc_of_hasEigenvalue ht
  have hpos := ((squareP1StiffnessStencil_posDef n).isSymmetricCoercive_toEuclideanLin
    ).re_pos_of_hasEigenvalue ht
  rw [RCLike.re_to_real] at hpos hbound
  have hupper := hbound.2
  norm_num at hupper
  exact ⟨hpos, by linarith [Real.cos_le_one (Real.pi / ((n : ℝ) + 1))]⟩

/-- Damped Jacobi with weight $2/3$ on the physical five-point stencil has
smoothing spectrum in $[-1/3,1)$, uniformly in the grid size. -/
theorem poissonSquareP1LevelJacobi_spectral_interval (m l : ℕ) (t : ℝ)
    (ht : Module.End.HasEigenvalue (L (1 - (6 : ℝ)⁻¹ • poissonSquareP1LevelMatrix m l)) t) :
    t ∈ Ico (-(1 / 3 : ℝ)) 1 := by
  let A := poissonSquareP1LevelMatrix m l
  obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
  have he := Module.End.mem_eigenspace_iff.mp hv.1
  change L (1 - (6 : ℝ)⁻¹ • A) v = t • v at he
  rw [map_sub, map_smul, Matrix.toEuclideanLin_one, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smul_apply] at he
  have hAv : L A v = (6 * (1 - t)) • v := calc
    _ = (6 : ℝ) • ((6 : ℝ)⁻¹ • (L A v)) := by rw [smul_smul]; norm_num
    _ = (6 : ℝ) • (v - t • v) := by
      rw [← he, sub_sub_cancel]
    _ = _ := by
      rw [smul_sub, smul_smul, mul_sub, mul_one, sub_smul]
  have hEig : Module.End.HasEigenvalue (L A) (6 * (1 - t)) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hAv, hv.2⟩
  change Module.End.HasEigenvalue (L (poissonStiffness (poissonSquareP1LevelBasis m l)))
    (6 * (1 - t)) at hEig
  rw [poissonSquareP1LevelBasis_stiffness] at hEig
  obtain ⟨h₀, h₈⟩ := squareP1StiffnessStencil_eigenvalue_bounds _ _ hEig
  exact ⟨by linarith, by linarith⟩

private theorem squareP1H2_trace_zero_rep (u : H₂) (hu : traceD (poissonH2InEnergy u) = 0) :
    ∃ v : V → ℝ, Continuous v ∧ fn u =ᵐ[volume.restrict (G : Set V)] v ∧
      EqOn v 0 (frontier (G : Set V)) := by
  obtain ⟨_, _, _, _, _, _, hrep⟩ :=
    SobolevEuclidean.exists_forall_continuous_ae_eq_of_order_of_hasSobolevExtension
      (m := 2) (p := 2) (rectangularCavity_isSobolevExtensionDomainAll zero_lt_one zero_lt_one)
      (Or.inl (le_refl (2 : ℕ))) (by norm_num)
  obtain ⟨v, hvc, hvae, _, _⟩ := hrep u
  refine ⟨v, hvc, hvae,
    rectangularCavity_eqOn_frontier_of_ae_eq_zero zero_lt_one zero_lt_one hvc ?_⟩
  have ht := (Γ).traceL_ae_eq 2 ENNReal.ofNat_ne_top (poissonH2InEnergy u) v hvae hvc.continuousOn
  rw [hu] at ht
  exact ht.symm.trans (Lp.coeFn_zero ℝ 2 (rectangularCavityArclength 1 1))

/-- Homogeneous Galerkin approximation has a first-order physical gradient
bound with one constant for all right-triangle square grids and levels. -/
theorem poissonSquareP1GalerkinGradientEstimate_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m l,
      poissonGalerkinGradientEstimate traceD traceN (poissonSquareP1LevelSpace m l)
        (poissonSquareLevelWidth m l 1) C := by
  obtain ⟨C, hC, hI⟩ := poissonP1Interpolation_gradNorm_le
  let θ : ℝ := 1 / 4
  have hθ : 0 < θ := by norm_num [θ]
  have hθ' : θ ≤ Real.pi / 3 := by dsimp [θ]; linarith [Real.pi_gt_three]
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.le
    (hθ'.trans (by linarith [Real.pi_pos]))
  have hcs : 0 ≤ C / Real.sin θ := div_nonneg hC hsin
  refine ⟨2 * (C / Real.sin θ), by positivity, fun m l f u uh hu hg => ?_⟩
  let T := poissonSquareP1LevelMesh m l
  let h := poissonSquareLevelWidth m l 1
  obtain ⟨hsize, hangle⟩ := poissonSquareP1LevelMesh_geometry m l
  have hh : 0 ≤ h := (poissonSquareLevelWidth_pos m l).le
  obtain ⟨v, hvc, hv, hb⟩ := squareP1H2_trace_zero_rep u hu.1
  let x (i : poissonSquareLevel m l) :=
    v (squareP1InteriorEmbedding (poissonSquareLevelWidth_pos m l) i).val
  let w := poissonSquareP1LevelNodal m l x
  have hw : w = (poissonP1Interpolant T v).val := poissonSquareP1LevelNodal_interpolant m l v hb
  have hmem : w ∈ poissonDiscreteSpaces (poissonSquareP1LevelSpace m l) 0 := by
    change w - 0 ∈ poissonSquareP1LevelSpace m l
    rw [sub_zero]
    exact ⟨x, rfl⟩
  have hker : poissonSquareP1LevelSpace m l ≤ (traceD).ker := fun _ ha =>
    LinearMap.mem_ker.mpr ((Γ).traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top
      (poissonSquareP1LevelSpace_le_zero m l ha))
  have hbest := (theorem_1_3 hker hu hg).2 ⟨w, hmem, rfl⟩
  rw [hw] at hbest
  have hHess : Real.sqrt (poissonHessianSq u) ≤ ‖u‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1
    have hn : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt hn, definition_1_8]
    exact le_add_of_nonneg_left (sq_nonneg _)
  calc
    _ ≤ C / Real.sin θ * T.meshSize * Real.sqrt (poissonHessianSq u) :=
      hbest.trans (hI T u v hv hvc.continuousOn θ hθ hθ' hangle)
    _ ≤ C / Real.sin θ * (2 * h) * Real.sqrt (poissonHessianSq u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize hcs) (Real.sqrt_nonneg _)
    _ ≤ C / Real.sin θ * (2 * h) * ‖u‖ :=
      mul_le_mul_of_nonneg_left hHess (mul_nonneg hcs (mul_nonneg (by norm_num) hh))
    _ = _ := by ring

/-- **Equation (2.54)** of [elman2014finite] for the physical nested
right-triangle square spaces. The approximation constant is uniform in the
initial grid and refinement level. -/
theorem poissonSquareP1Approximation_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m,
      poissonApproximationProperty (fun l => poissonSquareP1LevelMatrix m (l + 1))
        (poissonSquareP1LevelProlong m) (fun _ => 1) C := by
  obtain ⟨C, hC, hgrad⟩ := poissonSquareP1GalerkinGradientEstimate_uniform
  let CΩ := Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2))
  have hCΩ : 0 < CΩ := by
    apply Real.sqrt_pos.2
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨(0 : MultiIndexLE (Fin 2) 2)⟩)
  refine ⟨3 * C * CΩ / Real.sqrt (1 / 4), by positivity, fun m => ?_⟩
  let h := fun l => poissonSquareLevelWidth m (l + 1) 1
  have hcoarse (l : ℕ) :
      poissonGalerkinGradientEstimate traceD traceN (poissonSquareP1LevelSpace m l)
        (2 * h l) C := by
    have hl : h l = poissonSquareLevelWidth m l 1 / 2 := poissonSquareLevelSize_meshWidth m l 1
    rw [show 2 * h l = poissonSquareLevelWidth m l 1 by linarith only [hl]]
    exact hgrad m l
  exact theorem_2_9 (fun l => poissonSquareP1LevelBasis m (l + 1)) (poissonSquareP1LevelBasis m)
    (poissonSquareP1LevelSpace_le_succ m) traceD traceN h
    (fun l => poissonSquareLevelWidth_pos m (l + 1)) (by norm_num : (0 : ℝ) < 1 / 4) hC hCΩ
    (fun l => poissonSquareP1LevelMatrix_posDef m (l + 1)) (poissonUnitSquare_dirichletH2 traceN)
    (fun l => hgrad m (l + 1)) hcoarse rfl (fun l => poissonSquareP1LevelBasis_mass_lower m (l + 1))

private def squareP1Jacobi (m l : ℕ) : Module.End ℝ (EuclideanSpace ℝ (poissonSquareLevel m l)) :=
  L ((6 : ℝ)⁻¹ • 1)

/-- The symmetric physical triangular V-cycle with paired damped Jacobi sweeps. -/
def poissonSquareP1VCycle (m k l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (poissonSquareLevel m l)) :=
  let A := poissonSquareP1LevelMatrix m
  let B := squareP1Jacobi m
  algorithm_2_7 (fun i => L (A i)) B B (fun i => poissonEuclideanTransfer
    (poissonSquareP1LevelProlong m i)) k k (L (A 0)⁻¹) l

/-- The physical triangular W-cycle with independent pre- and postsweep counts. -/
def poissonSquareP1WCycle (m k s l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (poissonSquareLevel m l)) :=
  let A := poissonSquareP1LevelMatrix m
  let B := squareP1Jacobi m
  poissonWCycle (fun i => L (A i)) B B (fun i => poissonEuclideanTransfer
    (poissonSquareP1LevelProlong m i)) k s (L (A 0)⁻¹) l

/-- **Theorem 2.15** of [elman2014finite] on the physical homogeneous
right-triangle square hierarchy. One rate constant covers every initial
grid and every number of levels. -/
theorem theorem_2_15_physicalSquareP1 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m k, 0 < k → ∀ l,
      ∀ u x b : EuclideanSpace ℝ (poissonSquareLevel m l),
        L (poissonSquareP1LevelMatrix m l) u = b →
        let A := L (poissonSquareP1LevelMatrix m l)
        energyNorm A (u - residualCorrection A (poissonSquareP1VCycle m k l) b x) ≤
          K / (K + (k : ℝ)) * energyNorm A (u - x) ∧ K / (K + (k : ℝ)) < 1 := by
  obtain ⟨C, _, hC⟩ := poissonSquareP1Approximation_uniform
  let K := 6 * C ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, fun m k hk l u x b hu => ?_⟩
  have h := theorem_2_15 (poissonSquareP1LevelMatrix m) (poissonSquareP1LevelProlong m)
    (fun _ => 6) (fun _ => 1) (poissonSquareP1LevelMatrix_posDef m)
    (fun i => (poissonSquareP1Level_galerkin m i).symm) (fun _ => by norm_num)
    (fun _ => by norm_num) (Θ := 6) (σ := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (fun _ => by norm_num) (fun i t ht =>
      Ico_subset_Icc_self (poissonSquareP1LevelJacobi_spectral_interval m i t ht))
    (hC m) k hk l (u - x)
  have hd : poissonJacobiLossConstant (1 / 3) = 1 := by norm_num [poissonJacobiLossConstant]
  simp only [hd, mul_one] at h
  dsimp only
  rw [residualCorrection_error _ _ hu x]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  exact ⟨h, (div_lt_one (add_pos_of_nonneg_of_pos hK hk')).2 (lt_add_of_pos_right _ hk')⟩

private theorem residualError_toEuclidean {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℝ) :
    residualError (L A) (L B) = L (1 - B * A) := by
  rw [residualError, map_sub, toEuclideanLin_mul, toEuclideanLin_one]
  rfl

/-- **Theorem 2.14** of [elman2014finite] on the physical homogeneous
right-triangle square hierarchy. The same presweep threshold works for
all initial grids, refinement levels and postsweep counts. -/
theorem theorem_2_14_physicalSquareP1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k₀ : ℕ, ∀ m k, k₀ ≤ k → ∀ s l : ℕ,
      ∀ x u b : EuclideanSpace ℝ (poissonSquareLevel m l),
        L (poissonSquareP1LevelMatrix m l) u = b →
        let A := L (poissonSquareP1LevelMatrix m l)
        let q := 5 / 3 * (C * Real.sqrt (6 * poissonJacobiScalarBound (1 / 3) k))
        energyNorm A (u - residualCorrection A (poissonSquareP1WCycle m k s l) b x) ≤
          q * energyNorm A (u - x) ∧ q ≤ 1 / 3 := by
  obtain ⟨C, hC, happrox⟩ := poissonSquareP1Approximation_uniform
  let η (j : ℕ) := Real.sqrt (6 * poissonJacobiScalarBound (1 / 3) j)
  have hη : Tendsto η atTop (𝓝 0) := by
    have h := (poissonJacobiScalarBound_tendsto (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num)).const_mul 6
    simpa [η, Function.comp_def] using (Real.continuous_sqrt.tendsto (6 * 0)).comp h
  have hlim : Tendsto (fun j => C * η j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hη.const_mul C
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (1 / 5) (by norm_num))
  refine ⟨C, hC, k₀, fun m k hk s l x u b hu => ?_⟩
  let A := poissonSquareP1LevelMatrix m
  let P := poissonSquareP1LevelProlong m
  let B (i : ℕ) : Matrix (poissonSquareLevel m i) (poissonSquareLevel m i) ℝ := (6 : ℝ)⁻¹ • 1
  let T (i : ℕ) := L (A i)
  let S (i : ℕ) := L (B i)
  let D (i : ℕ) := L (A i)⁻¹
  let tr (i : ℕ) := poissonEuclideanTransfer (P i)
  have hA (i : ℕ) : (A i).PosDef := poissonSquareP1LevelMatrix_posDef m i
  have hgal (i : ℕ) : poissonCoarseMatrix (A (i + 1)) (P i) = A i :=
    poissonSquareP1Level_galerkin m i
  have hs (i : ℕ) (t : ℝ) (ht : Module.End.HasEigenvalue (L (1 - (6 : ℝ)⁻¹ • A i)) t) :
      t ∈ Icc (-(1 / 3 : ℝ)) 1 :=
    Ico_subset_Icc_self (poissonSquareP1LevelJacobi_spectral_interval m i t ht)
  have hS : poissonSmoothingProperty (fun i => A (i + 1)) (fun i => B (i + 1))
      (fun _ => 1) η :=
    theorem_2_10 _ (fun _ => 6) (fun _ => 1) (fun i => hA (i + 1)) (fun _ => by norm_num)
      (fun _ => by norm_num) (Θ := 6) (σ := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => by norm_num) (fun i => hs (i + 1))
  have hsweep (i j : ℕ) (y : EuclideanSpace ℝ (poissonSquareLevel m i)) :
      energyNorm (T i) ((residualError (T i) (S i) ^ j) y) ≤ energyNorm (T i) y := by
    change energyNorm (L (A i)) ((residualError (L (A i)) (L (B i)) ^ j) y) ≤ _
    rw [residualError_toEuclidean, ← toEuclideanLin_pow]
    dsimp only [B]
    rw [smul_mul_assoc, Matrix.one_mul]
    exact corollary_2_11_of_spectral_interval (A i) (hA i) 6 (by norm_num) (hs i) j y
  have hTG (i : ℕ) (y : EuclideanSpace ℝ (poissonSquareLevel m (i + 1))) :
      energyNorm (T (i + 1))
        (residualError (T (i + 1)) ((tr i).coarseResponse (D i) 1)
          ((residualError (T (i + 1)) (S (i + 1)) ^ k) y)) ≤
        (C * η k) * energyNorm (T (i + 1)) y := by
    have hd : (tr i).coarseResponse (D i) 1 = L (poissonCoarseResponse (A (i + 1)) (P i)) := by
      change (poissonEuclideanTransfer (P i)).coarseResponse (L (A i)⁻¹) 1 = _
      apply LinearMap.ext
      intro z
      simp only [TransferPair.coarseResponse_apply, poissonEuclideanTransfer, one_smul,
        poissonCoarseResponse, toEuclideanLin_mul_apply, hgal i]
    rw [hd]
    change energyNorm (L (A (i + 1)))
        (residualError (L (A (i + 1))) (L (poissonCoarseResponse (A (i + 1)) (P i)))
          ((residualError (L (A (i + 1))) (L (B (i + 1))) ^ k) y)) ≤ _
    rw [residualError_toEuclidean, residualError_toEuclidean,
      ← toEuclideanLin_pow, ← toEuclideanLin_mul_apply]
    exact poissonTwoGrid_energy_le (fun i => A (i + 1)) (fun i => B (i + 1)) P
      (fun _ => 1) (fun i => (hA (i + 1)).isUnit) (fun _ => zero_lt_one) hC hS (happrox m) i k y
  have hiso (i : ℕ) (v : EuclideanSpace ℝ (poissonSquareLevel m i)) :
      energyNorm (T (i + 1)) ((tr i).prolong v) = energyNorm (T i) v := by
    have he := poissonCoarseEnergy_eq (A (i + 1)) (P i) v
    simpa only [T, tr, poissonEuclideanTransfer, hgal i] using he
  obtain ⟨hw, hW, hthird⟩ := theorem_2_14 T S S D tr k s
    (fun i => (hA i).isSymmetricCoercive_toEuclideanLin)
    (fun i => toEuclideanLin_mul_nonsing_inv_apply (hA i).isUnit)
    hiso (fun i => hsweep (i + 1) k) (fun i => hsweep (i + 1) s)
    (mul_nonneg hC (Real.sqrt_nonneg _)) (hk₀ k hk).le hTG l hu x
  exact ⟨hw.trans (mul_le_mul_of_nonneg_right hW (energyNorm_nonneg _ _)), hthird⟩

end

end ElmanSilvesterWathen.Chapter02
