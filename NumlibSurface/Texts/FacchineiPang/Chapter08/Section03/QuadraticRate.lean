/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.DirectionRates
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations
import Numlib.Optimization.LineSearch.QuadraticRate
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section03.ForcingSteps

/-!
# Section 8.3. Superlinear rates for quadratic search directions
-/

open Filter Set Topology Optimization LineSearch Optimization.LineSearch Newton
open scoped InnerProductSpace

namespace FacchineiPang.Chapter08

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℝ

/-- **Theorem 8.3.15** of [facchinei2003finite]. The isolated accumulation
point of the smooth quadratic line search is stationary and attracts the
whole run. Under the stated gradient residual condition, the convergence
is Q-superlinear exactly when full steps are eventually taken. -/
theorem theorem_8_3_15 {θ : E → ℝ} {X : Set E} {a : E} {H : ℕ → M}
    {u d : ℕ → E} {i : ℕ → ℕ} {γ c C : ℝ}
    (hX : IsClosed X) (hXc : Convex ℝ X) (hθ : ContDiff ℝ 1 θ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hH : ∀ k, (H k).PosDef)
    (h : algorithm_8_3_6 θ X H γ u d i)
    (ha : MapClusterPt a atTop u)
    (hIso : ∃ R > 0, ∀ z, dist z a < R → MapClusterPt z atTop u → z = a)
    (hc : 0 < c) (hC : 0 < C)
    (hbound : ∀ k (v : E), c * ‖v‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin (H k) v, v⟫_ℝ ∧
      ⟪Matrix.toEuclideanLin (H k) v, v⟫_ℝ ≤ C * ‖v‖ ^ 2) :
    equation_8_2_2 X θ a ∧ Tendsto u atTop (𝓝 a) ∧
      (Tendsto (fun k ↦
        ‖gradient θ (u k) - gradient θ a - Matrix.toEuclideanLin (H k) (u k - a)‖ /
          ‖u k - a‖) atTop (𝓝 0) →
        (ConvergesSuperlinearly u a ↔ ∀ᶠ k in atTop, dyadicStep (i k) = 1)) := by
  obtain ⟨κ, hκ, hsub⟩ := ha.tendsto_subseq
  have hb (x : E) := (hθ.contDiffAt (x := x)).bouligandDifferentiableAt one_ne_zero
  have hbd (x : E) : HasBouligandDerivativeAt θ (fderiv ℝ θ x) x :=
    (hθ.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero).hasStrongBouligandDerivativeAt.1
  have hdiff := hθ.differentiable one_ne_zero
  obtain ⟨hlim, hstat⟩ := corollary_8_3_12 hX hXc (fun x _ ↦ hb x) hγ hH h hκ hsub hIso
    hc hC (hθ.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero)
    (fun k v ↦ (hbound k v).1) (fun k v ↦ (hbound (κ k) v).2)
  refine ⟨hstat, hlim, ?_⟩
  intro happrox
  have hstatD : IsDiniStationary θ X a := by
    refine ⟨hstat.1, fun v hv ↦ ?_⟩
    rw [upperDiniDerivative_eq_of_hasRightLineDerivAt ((hbd a).2 v), EReal.coe_nonneg]
    have hh := hstat.2 v hv
    exact ((hbd a).2 v).bouligandDerivative_eq ▸ hh
  have hne (k : ℕ) : u k ≠ a := fun hk ↦ h.1.nonstationary k (hk.symm ▸ hstatD)
  let Hc (k : ℕ) := (Matrix.toEuclideanLin (H k)).toContinuousLinearMap
  let R k := gradient θ (u k) - gradient θ a - Hc k (u k - a)
  have he (k : ℕ) : ‖u k + d k - a‖ ≤ c⁻¹ * ‖R k‖ := by
    have hm : DirectionalQuadraticMinimizer (fderiv ℝ θ (u k)) (Hc k) X (u k) (d k) :=
      (hbd (u k)).bouligandDerivative_eq ▸ h.2 k
    have hsym (v w : E) : ⟪Hc k v, w⟫_ℝ = ⟪Hc k w, v⟫_ℝ :=
      (((hH k).isSymmetricCoercive_toEuclideanLin.isSymmetric v w).trans (real_inner_comm _ _))
    exact hm.full_trial_error_le hXc hstatD (hb a) (hdiff a) hsym hc (fun v ↦ (hbound k v).1)
  have hd : SuperlinearDirections u d a := by
    have hupper : Tendsto (fun k ↦ c⁻¹ * (‖R k‖ / ‖u k - a‖)) atTop (𝓝 0) := by
      change Tendsto (fun k ↦ ‖R k‖ / ‖u k - a‖) atTop (𝓝 0) at happrox
      simpa only [mul_zero] using happrox.const_mul c⁻¹
    refine squeeze_zero (fun k ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun k ↦ ?_) hupper
    exact (div_le_div_of_nonneg_right (he k) (norm_nonneg _)).trans_eq (mul_div_assoc _ _ _)
  have hτ (k : ℕ) : dyadicStep (i k) ∈ Ioc (0 : ℝ) 1 := ⟨dyadicStep_pos _, dyadicStep_le_one _⟩
  have hstep (k : ℕ) : dyadicStep (i k) = 1 ∨ dyadicStep (i k) ≤ 1 / 2 := by
    rcases eq_or_ne (i k) 0 with he | he
    · exact Or.inl (by rw [he]; simp [dyadicStep])
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero he
      right
      rw [hj]
      have hh := dyadicStep_le_one j
      rw [← two_mul_dyadicStep_succ] at hh
      linarith only [hh]
  obtain ⟨hfull, hconv⟩ := superlinearDirections_fullStep_convergence hne h.1.next hτ
    (show (1 / 2 : ℝ) < 1 by norm_num) hstep
  exact ⟨hconv hd, fun hunit ↦ (hfull hunit).mp hd⟩

end FacchineiPang.Chapter08
