/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Nonlinear.Quadratic.QuadraticFold

/-!
# Galerkin approximation of a simple quadratic fold

The exact augmented derivative can serve as the invertible mixed linear
form in the quadratic Galerkin theorem. The residual perturbation then has
zero derivative at the exact fold.
-/

open Filter
open scoped Topology

namespace NonlinearGalerkin

open ContinuousLinearMap

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "T" => FoldState X
local notation "Dual[" Y "]" => Y →L[ℝ] ℝ
local notation "Form" => X →L[ℝ] Dual[X]
local notation "FoldForm" => T →L[ℝ] Dual[T]

/-- Both state components belong to the conforming trial subspace, and
the scalar parameter is free. -/
def foldTrial (V : Submodule ℝ X) : Submodule ℝ T :=
  (⊤ : Submodule ℝ ℝ).prod (V.prod V)

/-- Membership in the augmented trial space is determined by its state and null vector. -/
theorem mem_foldTrial {V : Submodule ℝ X} {z : T} :
    z ∈ foldTrial V ↔ z.2.1 ∈ V ∧ z.2.2 ∈ V := by
  simp [foldTrial]

instance (V : Submodule ℝ X) [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (foldTrial V) := by
  let : FiniteDimensional ℝ (V.prod V) := (V.prodEquiv V).symm.finiteDimensional
  exact ((⊤ : Submodule ℝ ℝ).prodEquiv (V.prod V)).symm.finiteDimensional

/-- Independent approximation of the state and the null vector bounds the
best approximation of the entire fold. -/
theorem foldTrial_infDist_le (V : Submodule ℝ X) (z : T) :
    Metric.infDist z (foldTrial V : Set T) ≤
      Metric.infDist z.2.1 (V : Set X) + Metric.infDist z.2.2 (V : Set X) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hV : (V : Set X).Nonempty := ⟨0, V.zero_mem⟩
  obtain ⟨v, hv, hdv⟩ := (Metric.infDist_lt_iff hV).mp
    (lt_add_of_pos_right (Metric.infDist z.2.1 (V : Set X)) (half_pos hε))
  obtain ⟨w, hw, hdw⟩ := (Metric.infDist_lt_iff hV).mp
    (lt_add_of_pos_right (Metric.infDist z.2.2 (V : Set X)) (half_pos hε))
  have hz : (z.1, v, w) ∈ foldTrial V := mem_foldTrial.mpr ⟨hv, hw⟩
  refine (Metric.infDist_le_dist_of_mem hz).trans ?_
  rw [Prod.dist_eq, Prod.dist_eq, dist_self]
  rw [max_eq_right (dist_nonneg.trans (le_max_left _ _))]
  exact (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)).trans
    (by linarith only [hdv, hdw])

/-- Restriction of the state row and null row to the conforming physical
tests, together with the unchanged scalar normalization. -/
def IsGalerkinFold (A D : Form) (B : X →L[ℝ] Form) (f l : Dual[X])
    (V : Submodule ℝ X) (z : T) : Prop :=
  l z.2.2 = 1 ∧
    (∀ v : V, (A z.2.1 + z.1 • D z.2.1 + B z.2.1 z.2.1) v = f v) ∧
    ∀ v : V, foldStateJacobian A D B z.1 z.2.1 z.2.2 v = 0

/-- The Galerkin rows of the quadratic augmented equation agree with the
state and null rows tested on the same subspace. -/
theorem isGalerkinFold_iff (A D : Form) (B : X →L[ℝ] Form) (f l : Dual[X])
    (V : Submodule ℝ X) (z : T) :
    IsGalerkinFold A D B f l V z ↔
      ∀ w : foldTrial V, (foldLinear A l z + foldQuadratic D B z z) w = foldLoad 1 f 0 w := by
  constructor
  · rintro ⟨hn, hs, hk⟩ w
    have hm := mem_foldTrial.mp w.property
    rw [foldEquation_rows, foldLoad_apply, foldLoad_apply, hn,
      hs ⟨w.val.2.1, hm.1⟩, hk ⟨w.val.2.2, hm.2⟩, zero_apply]
  · intro h
    have h₁ := h ⟨(1, 0, 0), mem_foldTrial.mpr ⟨V.zero_mem, V.zero_mem⟩⟩
    refine ⟨?_, fun v => ?_, fun v => ?_⟩
    · simpa only [foldEquation_rows, foldLoad_apply, mul_one, map_zero, add_zero] using h₁
    · have h₂ := h ⟨(0, v.val, 0), mem_foldTrial.mpr ⟨v.property, V.zero_mem⟩⟩
      simpa only [foldEquation_rows, foldLoad_apply, mul_zero, map_zero, zero_add, add_zero]
        using h₂
    · have h₃ := h ⟨(0, 0, v.val), mem_foldTrial.mpr ⟨V.zero_mem, v.property⟩⟩
      simpa only [foldEquation_rows, foldLoad_apply, mul_zero, map_zero, zero_add, zero_apply]
        using h₃

variable [CompleteSpace X]

/-- Uniform stability of the restricted augmented derivative and conforming
density give a unique nearby normalized Galerkin fold. The error includes
the state and null-vector best-approximation distances. The new augmented
derivative has trivial kernel on the discrete tests. -/
theorem existsUnique_quadraticFold_galerkin
    (A D : Form) (B : X →L[ℝ] Form) (f l : Dual[X]) (z₀ : T)
    (hroot : A z₀.2.1 + z₀.1 • D z₀.2.1 + B z₀.2.1 z₀.2.1 = f)
    (hfold : IsSimpleQuadraticFold (foldStateJacobian A D B z₀.1 z₀.2.1)
      (D z₀.2.1) (B z₀.2.2 z₀.2.2 + B z₀.2.2 z₀.2.2) l z₀.2.2)
    (V : ℕ → Submodule ℝ X) [∀ n, FiniteDimensional ℝ (V n)]
    (hdense : ∀ x, Tendsto (fun n => Metric.infDist x (V n : Set X)) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ)
    (hstab : ∀ n, ∀ v : foldTrial (V n), γ * ‖v‖ ≤
      ‖((foldJacobian A D B l z₀).bilinearComp
        (foldTrial (V n)).subtypeL (foldTrial (V n)).subtypeL) v‖) :
    ∃ C > 0, ∃ r > 0, ∀ᶠ n in atTop, ∃ z : foldTrial (V n),
      IsGalerkinFold A D B f l (V n) z ∧
      ‖(z : T) - z₀‖ ≤ C * (Metric.infDist z₀.2.1 (V n : Set X) +
        Metric.infDist z₀.2.2 (V n : Set X)) ∧
      ‖(z : T) - z₀‖ ≤ r ∧
      (∀ w : foldTrial (V n), ‖(w : T) - z₀‖ ≤ r →
        IsGalerkinFold A D B f l (V n) w → w = z) ∧
      ∀ d : foldTrial (V n), (∀ w : foldTrial (V n), foldJacobian A D B l z d w = 0) → d = 0 := by
  let A₀ := foldLinear A l
  let N := foldQuadratic D B
  obtain ⟨S, hS⟩ := foldJacobian_isInvertible A D B l z₀ hfold
  let D₀ := -(N z₀ + N.flip z₀)
  have hAD : (S : FoldForm) + D₀ = A₀ := by
    rw [hS]
    change A₀ + (N z₀ + N.flip z₀) + -(N z₀ + N.flip z₀) = A₀
    exact add_neg_cancel_right _ _
  have hterm (z w : T) : S z w + (D₀ z w + N z z w) = (A₀ z + N z z) w := by
    have he := DFunLike.congr_fun (DFunLike.congr_fun hAD z) w
    change S z w + D₀ z w = A₀ z w at he
    rw [← add_assoc, he, add_apply]
  have hzero : D₀ + (N z₀ + N.flip z₀) = 0 := neg_add_cancel _
  have heq : S z₀ + (D₀ z₀ + N z₀ z₀) = foldLoad (1 : ℝ) f 0 := by
    apply ContinuousLinearMap.ext
    intro w
    change S z₀ w + (D₀ z₀ w + N z₀ z₀ w) = _
    rw [hterm]
    change (foldLinear A l z₀ + foldQuadratic D B z₀ z₀) w = _
    rw [foldEquation_rows, hfold.normalized, hroot, hfold.null]
  have hV (z : T) : Tendsto (fun n => Metric.infDist z (foldTrial (V n) : Set T)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Metric.infDist_nonneg) (fun n => foldTrial_infDist_le (V n) z)
      (by simpa only [add_zero] using (hdense z.2.1).add (hdense z.2.2))
  obtain ⟨C, hC, r, hr, hN⟩ := existsUnique_bStable_quadraticGalerkin_withLinearPart
    S N D₀ heq (hzero.symm ▸ isCompactOperator_zero)
    (by rw [hzero, add_zero]; exact ⟨S, rfl⟩) (fun n => foldTrial (V n)) hV hγ
    (by rw [hS]; exact hstab)
  refine ⟨C, hC, r, hr, ?_⟩
  filter_upwards [hN] with n hn
  obtain ⟨z, hz, herr, hnear, huniq, hlin⟩ := hn
  refine ⟨z, (isGalerkinFold_iff A D B f l (V n) z).mpr (fun w => (hterm z w).symm.trans (hz w)),
    herr.trans (mul_le_mul_of_nonneg_left (foldTrial_infDist_le (V n) z₀) hC.le), hnear,
    ?_, ?_⟩
  · intro w hw hf
    exact huniq w hw fun v => (hterm w v).trans ((isGalerkinFold_iff A D B f l (V n) w).mp hf v)
  · intro d hd
    apply hlin d
    intro w
    have he := DFunLike.congr_fun (DFunLike.congr_fun hAD (d : T)) (w : T)
    change S d w + D₀ d w = A₀ d w at he
    rw [← add_assoc, he]
    exact hd w

end
end NonlinearGalerkin
