/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.HyperrectangleCoarseApproximation

/-! # Uniform physical point-Jacobi multigrid on Cartesian boxes -/

namespace ElmanSilvesterWathen.Chapter02

open Matrix Multigrid
open scoped Matrix

noncomputable section

variable {d : ℕ}

private abbrev BoxLevelNodes (m : Fin d → ℕ) (l : ℕ) :=
  (k : Fin d) → Fin (poissonHyperrectangleLevelCount m l k)

local notation "G[" m "," l "]" => BoxLevelNodes m l
local notation "L" => Matrix.toEuclideanLin

/-- The response uses the actual assembled diagonal and dimension-dependent damping. -/
def poissonHyperrectangleLevelJacobiResponse (s : Fin d → ℝ) (m : Fin d → ℕ) (l : ℕ) :
    Matrix (G[m,l]) (G[m,l]) ℝ :=
  poissonHyperrectangleJacobiDamping d • (diagPart (poissonHyperrectangleLevelMatrix s m l))⁻¹

private def levelDenominator (s : Fin d → ℝ) (m : Fin d → ℕ) (l : ℕ) : ℝ :=
  poissonHyperrectangleJacobiDenominator (poissonHyperrectangleLevelWidth s m l)

private def levelScale (s : Fin d → ℝ) (m : Fin d → ℕ) (l : ℕ) : ℝ :=
  poissonHyperrectangleApproximationScale (poissonHyperrectangleLevelWidth s m l)

private theorem levelDenominator_pos (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ k, 0 < s k)
    (m : Fin d → ℕ) (l : ℕ) : 0 < levelDenominator s m l :=
  poissonHyperrectangleJacobiDenominator_pos hd (hyperrectangleLevelWidth_pos hs m l)

private theorem levelScale_pos (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ k, 0 < s k)
    (m : Fin d → ℕ) (l : ℕ) : 0 < levelScale s m l :=
  Real.sqrt_pos.mpr (levelDenominator_pos hd hs m l)

private theorem levelParam (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ k, 0 < s k)
    (m : Fin d → ℕ) (l : ℕ) : levelDenominator s m l ≤ 1 * levelScale s m l ^ 2 := by
  rw [one_mul]
  exact (Real.sq_sqrt (levelDenominator_pos hd hs m l).le).ge

private theorem levelMatrix_posDef (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ k, 0 < s k)
    (m : Fin d → ℕ) (l : ℕ) : (poissonHyperrectangleLevelMatrix s m l).PosDef :=
  poissonHyperrectanglePhysicalStiffness_posDef hd _ (hyperrectangleLevelWidth_pos hs m l)

private theorem levelSpectral (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ k, 0 < s k)
    (m : Fin d → ℕ) (l : ℕ) (t : ℝ)
    (ht : Module.End.HasEigenvalue
      (L (1 - (levelDenominator s m l)⁻¹ • poissonHyperrectangleLevelMatrix s m l)) t) :
      t ∈ Set.Icc (-(0 : ℝ)) 1 := by
  have he := poissonHyperrectangleJacobi_eq hd (poissonHyperrectangleLevelCount m l)
    (hyperrectangleLevelWidth_pos hs m l)
  have h : Module.End.HasEigenvalue (L (poissonHyperrectangleJacobi
      (poissonHyperrectangleLevelCount m l) (poissonHyperrectangleLevelWidth s m l))) t := by
    rw [he]
    exact ht
  simpa only [neg_zero] using Set.Ico_subset_Icc_self
    (poissonHyperrectangleLevelJacobi_spectral hd hs m l t h)

private theorem levelResponse_eq (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ k, 0 < s k)
    (m : Fin d → ℕ) (l : ℕ) :
    poissonHyperrectangleLevelJacobiResponse s m l =
      (levelDenominator s m l)⁻¹ • (1 : Matrix (G[m,l]) (G[m,l]) ℝ) := by
  let A := poissonHyperrectangleLevelMatrix s m l
  let B := poissonHyperrectangleLevelJacobiResponse s m l
  let J := (levelDenominator s m l)⁻¹ • (1 : Matrix (G[m,l]) (G[m,l]) ℝ)
  have hj := poissonHyperrectangleJacobi_eq hd (poissonHyperrectangleLevelCount m l)
    (hyperrectangleLevelWidth_pos hs m l)
  have h : 1 - B * A = 1 - J * A := by
    change 1 - (poissonHyperrectangleJacobiDamping d • (diagPart A)⁻¹) * A =
      1 - ((levelDenominator s m l)⁻¹ • 1) * A
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
    exact hj
  have he : B * A = J * A := sub_right_inj.mp h
  have hu : IsUnit A.det := (levelMatrix_posDef hd hs m l).isUnit.map Matrix.detMonoidHom
  have hc := congrArg (fun Q : Matrix (G[m,l]) (G[m,l]) ℝ => Q * A⁻¹) he
  simpa only [mul_nonsing_inv_cancel_right _ _ hu] using hc

/-- The physical W-cycle with point Jacobi on each fitted box level. -/
def poissonHyperrectangleQ1WCycle (s : Fin d → ℝ) (m : Fin d → ℕ) (k j l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (G[m,l])) :=
  let A := poissonHyperrectangleLevelMatrix s m
  let B i := L (poissonHyperrectangleLevelJacobiResponse s m i)
  poissonWCycle (fun i => L (A i)) B B
    (fun i => poissonEuclideanTransfer (poissonHyperrectangleLevelProlong m i))
    k j (L (A 0)⁻¹) l

/-- The physical symmetric V-cycle with point Jacobi on each fitted box level. -/
def poissonHyperrectangleQ1VCycle (s : Fin d → ℝ) (m : Fin d → ℕ) (k l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (G[m,l])) :=
  let A := poissonHyperrectangleLevelMatrix s m
  let B i := L (poissonHyperrectangleLevelJacobiResponse s m i)
  algorithm_2_7 (fun i => L (A i)) B B
    (fun i => poissonEuclideanTransfer (poissonHyperrectangleLevelProlong m i))
    k k (L (A 0)⁻¹) l

set_option maxHeartbeats 1100000 in
-- Resolve the dependent index types of each physical level.
/-- The W-cycle estimate of Theorem 2.14 extends to fixed positive-side boxes
in any dimension. The presweep threshold is independent of level and postsweeps. -/
theorem poissonHyperrectangleQ1WCycle_contracts (hd : 0 < d) {s : Fin d → ℝ}
    (hs : ∀ k, 0 < s k) (m : Fin d → ℕ) :
    ∃ C ≥ 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ j l : ℕ,
      ∀ x u b : EuclideanSpace ℝ (G[m,l]),
        let A := L (poissonHyperrectangleLevelMatrix s m l)
        A u = b →
          let q := 5 / 3 * (C * Real.sqrt (poissonJacobiScalarBound 0 k))
          energyNorm A (u - residualCorrection A (poissonHyperrectangleQ1WCycle s m k j l) b x) ≤
            q * energyNorm A (u - x) ∧ q ≤ 1 / 3 := by
  obtain ⟨C, hC, ha⟩ := poissonHyperrectangleLevel_approximation hd hs m
  have h := theorem_2_14_jacobi (poissonHyperrectangleLevelMatrix s m)
    (poissonHyperrectangleLevelProlong m) (levelDenominator s m) (levelScale s m)
    (levelMatrix_posDef hd hs m) (poissonHyperrectangleLevel_galerkin hs m)
    (levelDenominator_pos hd hs m) (levelScale_pos hd hs m) (Θ := 1) (σ := 0)
    zero_le_one le_rfl zero_lt_one hC (levelParam hd hs m) (levelSpectral hd hs m) ha
  refine ⟨C, hC, ?_⟩
  simpa only [poissonHyperrectangleQ1WCycle, levelResponse_eq hd hs, one_mul] using h

set_option maxHeartbeats 1100000 in
-- Resolve the dependent index types of each physical level.
/-- The symmetric V-cycle estimate of Theorem 2.15 extends to fixed positive-side boxes
in any dimension. The energy contraction is uniform over all refinement levels. -/
theorem poissonHyperrectangleQ1VCycle_contracts (hd : 0 < d) {s : Fin d → ℝ}
    (hs : ∀ k, 0 < s k) (m : Fin d → ℕ) :
    ∃ K ≥ 0, ∀ k : ℕ, 0 < k → ∀ l, ∀ x : EuclideanSpace ℝ (G[m,l]),
      let A := L (poissonHyperrectangleLevelMatrix s m l)
      energyNorm A (residualError A (poissonHyperrectangleQ1VCycle s m k l) x) ≤
        K / (K + (k : ℝ)) * energyNorm A x ∧ K / (K + (k : ℝ)) < 1 := by
  obtain ⟨C, _, ha⟩ := poissonHyperrectangleLevel_approximation hd hs m
  let K := poissonJacobiLossConstant 0 * C ^ 2
  have hK : 0 ≤ K := by unfold K poissonJacobiLossConstant; positivity
  refine ⟨K, hK, fun k hk l x => ?_⟩
  have h := theorem_2_15 (poissonHyperrectangleLevelMatrix s m)
    (poissonHyperrectangleLevelProlong m) (levelDenominator s m) (levelScale s m)
    (levelMatrix_posDef hd hs m) (poissonHyperrectangleLevel_galerkin hs m)
    (levelDenominator_pos hd hs m) (levelScale_pos hd hs m) (Θ := 1) (σ := 0)
    zero_le_one le_rfl zero_lt_one (levelParam hd hs m) (levelSpectral hd hs m) ha k hk l x
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨?_, (div_lt_one (add_pos_of_nonneg_of_pos hK hk')).2 (lt_add_of_pos_right _ hk')⟩
  simpa only [poissonHyperrectangleQ1VCycle, levelResponse_eq hd hs, one_mul, K] using h

end
end ElmanSilvesterWathen.Chapter02
