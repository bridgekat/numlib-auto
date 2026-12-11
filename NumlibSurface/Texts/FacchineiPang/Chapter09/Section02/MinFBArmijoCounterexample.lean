/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Numlib.Nonlinear.Newton.LinearApproximationCalculus
import Numlib.Optimization.FischerBurmeister
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section02.PrintedMinFB

/-!
# Cycling under the printed min–Fischer–Burmeister Armijo test
-/

open Filter LineSearch Newton Numlib.Optimization Set Topology

namespace FacchineiPang.Chapter09

private noncomputable def cycleResidual (x : ℝ) : ℝ := x ^ 2 - 3 * x + 3
private noncomputable def cycleDenom (x : ℝ) : ℝ := x + cycleResidual x
private noncomputable def cycleField (x : ℝ) : ℝ :=
  (x ^ 2 / cycleDenom x - cycleDenom x) / 2

private theorem cycleDenom_le (x : ℝ) : 2 ≤ cycleDenom x := by
  unfold cycleDenom cycleResidual
  nlinarith [sq_nonneg (x - 1)]

private theorem cycleDenom_pos (x : ℝ) : 0 < cycleDenom x :=
  (by norm_num : (0 : ℝ) < 2).trans_le (cycleDenom_le x)

private theorem cycleField_lt (x : ℝ) : cycleField x < x := by
  have he : cycleDenom x + 2 * x = x ^ 2 + 3 := by unfold cycleDenom cycleResidual; ring
  have h := mul_le_mul_of_nonneg_right (cycleDenom_le x) (show 0 ≤ x ^ 2 + 3 by positivity)
  change (x ^ 2 / cycleDenom x - cycleDenom x) / 2 < x
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), sub_lt_iff_lt_add, div_lt_iff₀ (cycleDenom_pos x)]
  calc
    x ^ 2 < 2 * (x ^ 2 + 3) := by nlinarith only [sq_nonneg x]
    _ ≤ cycleDenom x * (x ^ 2 + 3) := h
    _ = (x * 2 + cycleDenom x) * cycleDenom x := by rw [← he]; ring

private theorem cycleField_contDiff : ContDiff ℝ 1 cycleField := by
  have hq : ContDiff ℝ 1 cycleDenom := by unfold cycleDenom cycleResidual; fun_prop
  unfold cycleField
  exact (((contDiff_id.pow 2).div hq (fun x => (cycleDenom_pos x).ne')).sub hq).div_const 2

private theorem cycleFischerBurmeister_eq (x : ℝ) :
    fischerBurmeister x (cycleField x) = cycleResidual x := by
  let q := cycleDenom x
  have hq : 0 < q := cycleDenom_pos x
  have hp : 0 ≤ q + cycleField x := by
    change 0 ≤ q + (x ^ 2 / q - q) / 2
    have hdiv := div_nonneg (sq_nonneg x) hq.le
    linarith
  have he : x ^ 2 + cycleField x ^ 2 = (q + cycleField x) ^ 2 := by
    change x ^ 2 + ((x ^ 2 / q - q) / 2) ^ 2 = (q + (x ^ 2 / q - q) / 2) ^ 2
    field_simp
    ring
  unfold fischerBurmeister
  rw [he, Real.sqrt_sq hp]
  dsimp [q, cycleDenom]
  ring

private noncomputable def cycleMerit (x : ℝ) : ℝ :=
  ‖fischerBurmeister x (cycleField x)‖ ^ 2 / 2

private theorem cycleMerit_eq : cycleMerit = fun x => cycleResidual x ^ 2 / 2 := by
  funext x
  rw [cycleMerit, cycleFischerBurmeister_eq, Real.norm_eq_abs, sq_abs]

private theorem cycleResidual_hasDerivAt (x : ℝ) :
    HasDerivAt cycleResidual (2 * x - 3) x := by
  have h := ((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul 3)).add_const 3
  convert h using 1
  · rfl
  · norm_num

private theorem cycleField_hasDerivAt (x : ℝ) :
    HasDerivAt cycleField
      (((2 * x * cycleDenom x - x ^ 2 * (2 * x - 2)) / cycleDenom x ^ 2 -
        (2 * x - 2)) / 2) x := by
  have hq : HasDerivAt cycleDenom (2 * x - 2) x := by
    have h := (hasDerivAt_id x).add (cycleResidual_hasDerivAt x)
    convert h using 1
    · rfl
    · ring
  have h := (((hasDerivAt_pow 2 x).div hq (cycleDenom_pos x).ne').sub hq).div_const 2
  convert h using 1
  · rfl
  · norm_num

private theorem cycleMerit_hasDerivAt (x : ℝ) :
    HasDerivAt cycleMerit (cycleResidual x * (2 * x - 3)) x := by
  rw [cycleMerit_eq]
  convert ((cycleResidual_hasDerivAt x).pow 2).div_const 2 using 1
  ring

private theorem cycleField_deriv_one : HasDerivAt cycleField (1 / 2) 1 := by
  convert cycleField_hasDerivAt 1 using 1
  norm_num [cycleDenom, cycleResidual]

private theorem cycleField_deriv_two : HasDerivAt cycleField (-7 / 9) 2 := by
  convert cycleField_hasDerivAt 2 using 1
  norm_num [cycleDenom, cycleResidual]

private theorem cycleMerit_deriv_one : HasDerivAt cycleMerit (-1) 1 := by
  convert cycleMerit_hasDerivAt 1 using 1
  norm_num [cycleResidual]

private theorem cycleMerit_deriv_two : HasDerivAt cycleMerit 1 2 := by
  convert cycleMerit_hasDerivAt 2 using 1
  norm_num [cycleResidual]

private noncomputable def cycleX (k : ℕ) : ℝ := if k % 2 = 0 then 1 else 2
private noncomputable def cycleD (k : ℕ) : ℝ := if k % 2 = 0 then 1 else -1
private noncomputable def cycleMin (x : ℝ) : ℝ := min x (cycleField x)
private noncomputable def cycleFB (x : ℝ) : ℝ := fischerBurmeister x (cycleField x)

private theorem cycleMin_eq : cycleMin = cycleField := by
  funext x
  exact min_eq_right (cycleField_lt x).le

private theorem cycleRun :
    algorithm_9_2_3_printed cycleMin cycleFB cycleMerit (fun x => {fderiv ℝ cycleField x})
      2 2 (1 / 2) cycleX cycleD (fun k => fderiv ℝ cycleField (cycleX k)) (fun _ => 0) := by
  have hg₁ : gradient cycleMerit 1 = -1 := cycleMerit_deriv_one.hasGradientAt'.gradient
  have hg₂ : gradient cycleMerit 2 = 1 := cycleMerit_deriv_two.hasGradientAt'.gradient
  have hF₁ (v : ℝ) : fderiv ℝ cycleField 1 v = v / 2 := by
    rw [cycleField_deriv_one.hasFDerivAt.fderiv]
    simp [div_eq_mul_inv]
  have hF₂ (v : ℝ) : fderiv ℝ cycleField 2 v = -(7 / 9) * v := by
    rw [cycleField_deriv_two.hasFDerivAt.fderiv]
    change v * (-7 / 9) = -(7 / 9) * v
    ring
  have hθ₁ (v : ℝ) : fderiv ℝ cycleMerit 1 v = -v := by
    rw [cycleMerit_deriv_one.hasFDerivAt.fderiv]
    simp
  have hθ₂ (v : ℝ) : fderiv ℝ cycleMerit 2 v = v := by
    rw [cycleMerit_deriv_two.hasFDerivAt.fderiv]
    simp
  have hfb : cycleFB = cycleResidual := funext cycleFischerBurmeister_eq
  refine ⟨fun k => ?_, fun _ => mem_singleton _, fun k => ?_, fun k => ?_⟩
  · by_cases hk : k % 2 = 0
    · simp [cycleX, hk, hg₁]
    · simp [cycleX, hk, hg₂]
  · right
    by_cases hk : k % 2 = 0
    · simp only [cycleX, cycleD, hk, ite_true, one_mul]
      constructor
      · unfold IsMinFBLineSearchTrial
        right
        refine ⟨id, Or.inr ⟨3 / 2, ?_, ?_, Or.inr ⟨?_, by rw [hg₁]; norm_num⟩⟩⟩
        · norm_num [cycleMin_eq, cycleField, cycleDenom, cycleResidual, hF₁]
        · norm_num [hfb, cycleResidual, Real.norm_eq_abs]
        · norm_num [hθ₁, Real.rpow_two, Real.norm_eq_abs]
      · refine ⟨?_, fun _ _ => Nat.zero_le _⟩
        unfold DiniArmijo
        rw [hθ₁]
        norm_num [dyadicStep, smul_eq_mul, cycleMerit_eq, cycleResidual]
    · simp only [cycleX, cycleD, hk, ite_false, one_mul]
      constructor
      · unfold IsMinFBLineSearchTrial
        right
        refine ⟨id, Or.inr ⟨-15 / 14, ?_, ?_, Or.inr ⟨?_, by rw [hg₂]⟩⟩⟩
        · norm_num [cycleMin_eq, cycleField, cycleDenom, cycleResidual, hF₂]
        · norm_num [hfb, cycleResidual, Real.norm_eq_abs]
        · norm_num [hθ₂, Real.rpow_two, Real.norm_eq_abs]
      · refine ⟨?_, fun _ _ => Nat.zero_le _⟩
        unfold DiniArmijo
        rw [hθ₂]
        norm_num [dyadicStep, smul_eq_mul, cycleMerit_eq, cycleResidual]
  · by_cases hk : k % 2 = 0
    · have hsucc : (k + 1) % 2 ≠ 0 := by omega
      norm_num [cycleX, cycleD, hk, hsucc, dyadicStep, smul_eq_mul]
    · have hsucc : (k + 1) % 2 = 0 := by omega
      norm_num [cycleX, cycleD, hk, hsucc, dyadicStep, smul_eq_mul]

private theorem cycleX_cluster_one : MapClusterPt (1 : ℝ) atTop cycleX := by
  let s (k : ℕ) := 2 * k
  have hm : StrictMono s := fun a b hab => Nat.mul_lt_mul_of_pos_left hab (by decide)
  have h : Tendsto (cycleX ∘ s) atTop (𝓝 1) := by
    have he : cycleX ∘ s = fun _ => (1 : ℝ) := by
      funext k
      simp [s, cycleX]
    rw [he]
    exact tendsto_const_nhds
  exact MapClusterPt.of_comp hm.tendsto_atTop h.mapClusterPt

private theorem cycleX_cluster_two : MapClusterPt (2 : ℝ) atTop cycleX := by
  let s (k : ℕ) := 2 * k + 1
  have hm : StrictMono s := fun a b hab => Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_left hab (by decide)) 1
  have h : Tendsto (cycleX ∘ s) atTop (𝓝 2) := by
    have he : cycleX ∘ s = fun _ => (2 : ℝ) := by
      funext k
      have hk : s k % 2 ≠ 0 := by dsimp only [s]; omega
      simp [cycleX, hk]
    rw [he]
    exact tendsto_const_nhds
  exact MapClusterPt.of_comp hm.tendsto_atTop h.mapClusterPt

private theorem cycleX_cluster_cases {a : ℝ} (ha : MapClusterPt a atTop cycleX) :
    a = 1 ∨ a = 2 := by
  obtain ⟨s, _, hs⟩ := ha.tendsto_subseq
  have hc : IsClosed ({1, 2} : Set ℝ) := by
    rw [← singleton_union]
    exact isClosed_singleton.union isClosed_singleton
  have hmem := hc.mem_of_tendsto hs (Eventually.of_forall (fun k => by
    change cycleX (s k) ∈ ({1, 2} : Set ℝ)
    by_cases hk : s k % 2 = 0 <;> simp [cycleX, hk]))
  simpa using hmem

/-- The printed Armijo sign in Algorithm 9.2.3 admits a periodic run.
Both limits of its constant subsequences are nonstationary. Thus the
stationarity and isolated-cluster convergence claims in Theorem 9.2.4
fail with the printed sign, even for a smooth scalar field and the
ordinary derivative of the min residual as model. -/
theorem counterexample_9_2_4_printed_armijo :
    ∃ F : ℝ → ℝ, let Rmin := fun x => min x (F x)
      let Rfb := fun x => fischerBurmeister x (F x)
      let θ := fun x => ‖Rfb x‖ ^ 2 / 2
      let T := fun x => {fderiv ℝ F x}
      ContDiff ℝ 1 F ∧ (∀ a, IsLinearApproximationAt Rmin T a) ∧
      ∃ x d : ℕ → ℝ,
        algorithm_9_2_3_printed Rmin Rfb θ T 2 2 (1 / 2) x d (fun k => fderiv ℝ F (x k))
          (fun _ => 0) ∧
        MapClusterPt 1 atTop x ∧ MapClusterPt 2 atTop x ∧
        (∀ a, MapClusterPt a atTop x → a = 1 ∨ a = 2) ∧
        gradient θ 1 ≠ 0 ∧ gradient θ 2 ≠ 0 := by
  refine ⟨cycleField, cycleField_contDiff, ?_, cycleX, cycleD, cycleRun,
    cycleX_cluster_one, cycleX_cluster_two, fun _ => cycleX_cluster_cases, ?_, ?_⟩
  · change ∀ a, IsLinearApproximationAt cycleMin (fun x => {fderiv ℝ cycleField x}) a
    rw [cycleMin_eq]
    exact fun _ => isLinearApproximationAt_singleton_fderiv cycleField_contDiff
  · change gradient cycleMerit 1 ≠ 0
    rw [cycleMerit_deriv_one.hasGradientAt'.gradient]
    norm_num
  · change gradient cycleMerit 2 ≠ 0
    rw [cycleMerit_deriv_two.hasGradientAt'.gradient]
    norm_num

end FacchineiPang.Chapter09
