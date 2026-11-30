/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.LinearAlgebra.Multigrid.SymmetricSmoothing
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section05

/-!
# Elman, Silvester and Wathen, Chapter 2: Recursive Galerkin cycles with symmetric residual smoothing

For (2.54) and (2.58), the symmetric residual comparison carries the square of the approximation
scale. This cancels the reciprocal squared scale in the coarse-complement loss. This material
accompanies Chapter 2 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter02

open Filter Matrix Multigrid
open scoped InnerProductSpace Topology

noncomputable section

local notation "L" => Matrix.toEuclideanLin

variable {Grid : ℕ → Type*} [∀ l, Fintype (Grid l)] [∀ l, DecidableEq (Grid l)]

section Operators

variable (A : ∀ l, Matrix (Grid l) (Grid l) ℝ) (P : ∀ l, Matrix (Grid (l + 1)) (Grid l) ℝ)

private theorem coarse_error_energy_le (i : ℕ) (hA : (A (i + 1)).PosDef)
    (hgal : A i = poissonCoarseMatrix (A (i + 1)) (P i)) {C : ℝ}
    (scale : ℕ → ℝ)
    (ha : poissonApproximationProperty (fun l => A (l + 1)) P (fun l => scale (l + 1)) C)
    (z : EuclideanSpace ℝ (Grid (i + 1))) :
    energyNorm (L (A (i + 1)))
      (residualError (L (A (i + 1)))
        ((poissonEuclideanTransfer (P i)).coarseResponse (L (A i)⁻¹) 1) z) ≤
      (C / scale (i + 1)) * ‖L (A (i + 1)) z‖ := by
  let Af := A (i + 1)
  let Q := poissonCoarseResponse Af (P i)
  have hQ : (poissonEuclideanTransfer (P i)).coarseResponse (L (A i)⁻¹) 1 = L Q := by
    apply LinearMap.ext
    intro v
    simp only [TransferPair.coarseResponse_apply, poissonEuclideanTransfer, one_smul,
      Q, poissonCoarseResponse, toEuclideanLin_mul_apply, Af, hgal]
  have he : L (Af⁻¹ - Q) (L Af z) = residualError (L Af) (L Q) z := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_nonsing_inv_mul_apply hA.isUnit,
      residualError_apply]
  change energyNorm (L Af) (residualError (L Af) _ z) ≤ _
  rw [hQ, ← he]
  exact ha i (L Af z)

end Operators

set_option maxHeartbeats 1500000 in
-- Instantiate the cycle on the family of level-dependent coefficient spaces.
/-- Theorem 2.14 for a scaled Galerkin approximation property. The
residual comparison on level $l$ is $D$ times its squared scale. -/
theorem theorem_2_14_symmetricSmoothing_scaled
    (A B : ∀ l, Matrix (Grid l) (Grid l) ℝ) (P : ∀ l, Matrix (Grid (l + 1)) (Grid l) ℝ)
    (hA : ∀ l, (A l).PosDef)
    (hgal : ∀ l, A l = poissonCoarseMatrix (A (l + 1)) (P l)) {D C : ℝ} (hC : 0 ≤ C)
    (scale : ℕ → ℝ) (hscale : ∀ l, 0 < scale l)
    (hs : ∀ l, SymmetricSmoother (L (A l)) (L (B l)) (D * scale l ^ 2))
    (ha : poissonApproximationProperty (fun l => A (l + 1)) P (fun l => scale (l + 1)) C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ s l : ℕ, ∀ x u b : EuclideanSpace ℝ (Grid l),
      L (A l) u = b →
        let q := 5 / 3 * (C * Real.sqrt (D / ((k : ℝ) + 1)))
        energyNorm (L (A l))
          (u - residualCorrection (L (A l))
            (poissonWCycle (fun i => L (A i)) (fun i => L (B i)) (fun i => L (B i))
              (fun i => poissonEuclideanTransfer (P i)) k s (L (A 0)⁻¹) l) b x) ≤
          q * energyNorm (L (A l)) (u - x) ∧ q ≤ 1 / 3 := by
  let η (k : ℕ) := Real.sqrt (D / ((k : ℝ) + 1))
  have hlim : Tendsto (fun k => C * η k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (sqrt_smoothingFactor_tendsto D).const_mul C
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (1 / 5) (by norm_num))
  refine ⟨k₀, fun k hk s l x u b hu => ?_⟩
  let T := fun i => L (A i)
  let S := fun i => L (B i)
  let I := fun i => L (A i)⁻¹
  let tr := fun i => poissonEuclideanTransfer (P i)
  have hiso (i : ℕ) (v : EuclideanSpace ℝ (Grid i)) :
      energyNorm (T (i + 1)) ((tr i).prolong v) = energyNorm (T i) v := by
    simpa only [T, tr, poissonEuclideanTransfer, ← hgal i] using
      poissonCoarseEnergy_eq (A (i + 1)) (P i) v
  have hTG (i : ℕ) (y : EuclideanSpace ℝ (Grid (i + 1))) :
      energyNorm (T (i + 1))
        (residualError (T (i + 1)) ((tr i).coarseResponse (I i) 1)
          ((residualError (T (i + 1)) (S (i + 1)) ^ k) y)) ≤
          (C * η k) * energyNorm (T (i + 1)) y := by
    let z := (residualError (T (i + 1)) (S (i + 1)) ^ k) y
    let a := scale (i + 1)
    have ha₀ : 0 < a := hscale _
    have hsqrt : Real.sqrt (D * a ^ 2 / ((k : ℝ) + 1)) = a * η k := by
      rw [mul_comm D, mul_div_assoc, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha₀.le]
    have hb := (hs (i + 1)).smoothing k y
    change ‖T (i + 1) z‖ ≤ Real.sqrt (D * a ^ 2 / ((k : ℝ) + 1)) *
      energyNorm (T (i + 1)) y at hb
    rw [hsqrt] at hb
    calc
      _ ≤ (C / a) * ‖T (i + 1) z‖ := coarse_error_energy_le A P i (hA _) (hgal i) scale ha z
      _ ≤ (C / a) * ((a * η k) * energyNorm (T (i + 1)) y) :=
        mul_le_mul_of_nonneg_left hb (div_nonneg hC ha₀.le)
      _ = _ := by field_simp
  have hnonneg : 0 ≤ C * η k := mul_nonneg hC (Real.sqrt_nonneg _)
  obtain ⟨hw, hW, hthird⟩ := theorem_2_14 T S S I tr k s
    (fun i => (hs i).stiffness) (fun i => toEuclideanLin_mul_nonsing_inv_apply (hA i).isUnit)
    hiso (fun i => (hs (i + 1)).nonexpansive k) (fun i => (hs (i + 1)).nonexpansive s)
    hnonneg (hk₀ k hk).le hTG l hu x
  exact ⟨hw.trans (mul_le_mul_of_nonneg_right hW (energyNorm_nonneg _ _)), hthird⟩

set_option maxHeartbeats 1500000 in
-- The Galerkin and smoothing identities live on the level-dependent spaces.
/-- Theorem 2.15 for a scaled Galerkin approximation property.
Equal sweeps give the contraction $K/(K+k)$ with $K=D C^2$. -/
theorem theorem_2_15_symmetricSmoothing_scaled
    (A B : ∀ l, Matrix (Grid l) (Grid l) ℝ) (P : ∀ l, Matrix (Grid (l + 1)) (Grid l) ℝ)
    (hA : ∀ l, (A l).PosDef)
    (hgal : ∀ l, A l = poissonCoarseMatrix (A (l + 1)) (P l)) {D C : ℝ}
    (scale : ℕ → ℝ) (hscale : ∀ l, 0 < scale l)
    (hs : ∀ l, SymmetricSmoother (L (A l)) (L (B l)) (D * scale l ^ 2))
    (ha : poissonApproximationProperty (fun l => A (l + 1)) P (fun l => scale (l + 1)) C)
    (k : ℕ) (hk : 0 < k) (l : ℕ) (x : EuclideanSpace ℝ (Grid l)) :
    let K := D * C ^ 2
    energyNorm (L (A l))
      (residualError (L (A l))
        (algorithm_2_7 (fun i => L (A i)) (fun i => L (B i)) (fun i => L (B i))
          (fun i => poissonEuclideanTransfer (P i)) k k (L (A 0)⁻¹) l) x) ≤
      K / (K + (k : ℝ)) * energyNorm (L (A l)) x := by
  let T := fun i => L (A i)
  let S := fun i => L (B i)
  let I := fun i => L (A i)⁻¹
  let tr := fun i => poissonEuclideanTransfer (P i)
  have hR (i : ℕ) (v : EuclideanSpace ℝ (Grid i)) (w : EuclideanSpace ℝ (Grid (i + 1))) :
      inner ℝ ((tr i).prolong v) w = inner ℝ v ((tr i).restrict w) :=
    (Matrix.toEuclideanLin_transpose_inner_right (P i) v w).symm
  have hG (i : ℕ) (v : EuclideanSpace ℝ (Grid i)) :
      (tr i).restrict (T (i + 1) ((tr i).prolong v)) = T i v := by
    change L (P i)ᵀ (L (A (i + 1)) (L (P i) v)) = L (A i) v
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← poissonCoarseMatrix, ← hgal i]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left (hs 0).constant_nonneg
    (sq_pos_of_pos (hscale 0))
  refine poissonVCycle_energy_le_of_smoothingLoss T S S I tr k hk
    (fun i => (hs i).stiffness) hR hG (fun i => toEuclideanLin_mul_nonsing_inv_apply (hA i).isUnit)
    (fun i => (hs i).symmetric) (mul_nonneg hD (sq_nonneg C)) ?_ l x
  intro i y
  let a := scale (i + 1)
  have ha₀ : 0 < a := hscale _
  let z := (residualError (T (i + 1)) (S (i + 1)) ^ k) y
  let e := z - (tr i).prolong (I i ((tr i).restrict (T (i + 1) z)))
  let loss := energyNorm (T (i + 1)) y ^ 2 - energyNorm (T (i + 1)) z ^ 2
  have he : residualError (T (i + 1)) ((tr i).coarseResponse (I i) 1) z = e := by
    rw [residualError_apply, TransferPair.coarseResponse_apply, one_smul]
  have hc : energyNorm (T (i + 1)) e ≤ (C / a) * ‖T (i + 1) z‖ := by
    rw [← he]
    exact coarse_error_energy_le A P i (hA _) (hgal i) scale ha z
  have hr : ‖T (i + 1) z‖ ^ 2 ≤ D * a ^ 2 * loss / (k : ℝ) :=
    (le_div_iff₀ hk').2 (by rw [mul_comm]; exact (hs (i + 1)).energy_loss k y)
  change energyNorm (T (i + 1)) e ^ 2 ≤ (D * C ^ 2 / (k : ℝ)) * loss
  calc
    _ ≤ (C / a) ^ 2 * ‖T (i + 1) z‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (energyNorm_nonneg _ _) hc 2
    _ ≤ (C / a) ^ 2 * (D * a ^ 2 * loss / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = _ := by field_simp [ha₀.ne', hk'.ne']

/-- Theorem 2.14 for the unit-scale Galerkin approximation property and
uniform symmetric smoothing bounds. The response may vary with the level. -/
theorem theorem_2_14_symmetricSmoothing
    (A B : ∀ l, Matrix (Grid l) (Grid l) ℝ) (P : ∀ l, Matrix (Grid (l + 1)) (Grid l) ℝ)
    (hA : ∀ l, (A l).PosDef)
    (hgal : ∀ l, A l = poissonCoarseMatrix (A (l + 1)) (P l)) {D C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ l, SymmetricSmoother (L (A l)) (L (B l)) D)
    (ha : poissonApproximationProperty (fun l => A (l + 1)) P (fun _ => 1) C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ s l : ℕ, ∀ x u b : EuclideanSpace ℝ (Grid l),
      L (A l) u = b →
        let q := 5 / 3 * (C * Real.sqrt (D / ((k : ℝ) + 1)))
        energyNorm (L (A l))
          (u - residualCorrection (L (A l))
            (poissonWCycle (fun i => L (A i)) (fun i => L (B i)) (fun i => L (B i))
              (fun i => poissonEuclideanTransfer (P i)) k s (L (A 0)⁻¹) l) b x) ≤
          q * energyNorm (L (A l)) (u - x) ∧ q ≤ 1 / 3 := by
  exact theorem_2_14_symmetricSmoothing_scaled A B P hA hgal hC (fun _ => 1)
    (fun _ => zero_lt_one) (by simpa only [one_pow, mul_one] using hs) ha

/-- Theorem 2.15 for the unit-scale Galerkin approximation property and
uniform symmetric smoothing bounds. Equal sweeps give the contraction
$K/(K+k)$ with $K=D C^2$. -/
theorem theorem_2_15_symmetricSmoothing
    (A B : ∀ l, Matrix (Grid l) (Grid l) ℝ) (P : ∀ l, Matrix (Grid (l + 1)) (Grid l) ℝ)
    (hA : ∀ l, (A l).PosDef)
    (hgal : ∀ l, A l = poissonCoarseMatrix (A (l + 1)) (P l)) {D C : ℝ}
    (hs : ∀ l, SymmetricSmoother (L (A l)) (L (B l)) D)
    (ha : poissonApproximationProperty (fun l => A (l + 1)) P (fun _ => 1) C)
    (k : ℕ) (hk : 0 < k) (l : ℕ) (x : EuclideanSpace ℝ (Grid l)) :
    let K := D * C ^ 2
    energyNorm (L (A l))
      (residualError (L (A l))
        (algorithm_2_7 (fun i => L (A i)) (fun i => L (B i)) (fun i => L (B i))
          (fun i => poissonEuclideanTransfer (P i)) k k (L (A 0)⁻¹) l) x) ≤
      K / (K + (k : ℝ)) * energyNorm (L (A l)) x := by
  exact theorem_2_15_symmetricSmoothing_scaled A B P hA hgal (fun _ => 1)
    (fun _ => zero_lt_one) (by simpa only [one_pow, mul_one] using hs) ha k hk l x

end
end ElmanSilvesterWathen.Chapter02
