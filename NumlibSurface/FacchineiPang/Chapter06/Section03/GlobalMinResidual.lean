/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Numlib.Analysis.Variational.Inequality.Complementarity.GlobalMinResidual
import Numlib.Analysis.Variational.Inequality.Product.Connectedness
import Numlib.Analysis.Variational.Inequality.Product.LocalShiftExistence
import Numlib.Analysis.Variational.Inequality.Sensitivity.PointwiseStability

/-!
# Global minimum-residual estimates

The local bound used in the proof of Theorem 6.3.8 of [facchinei2003finite]
holds at every solution if each solution is semistable and the field is
locally Lipschitz there. Corollary 6.3.9 also uses local Lipschitz
continuity at its semistable solution.
-/

open Bornology Complementarity Filter Metric ProductVI Set
open scoped NNReal Topology

namespace FacchineiPang.Chapter06

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Orthant" => nonnegOrthant (Fin n)

private theorem orthantClosed : IsClosed (Orthant : Set E) := by
  rw [show Orthant = ⋂ i : Fin n, {x : E | 0 ≤ x i} by ext x; simp [nonnegOrthant]]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

private theorem orthantConvex : Convex ℝ (Orthant : Set E) :=
  (nonnegOrthantCone (Fin n)).convex

private theorem local_minResidual_bound {F : E → E} (hF : Continuous F) {a : E}
    (ha : IsVISemistableSolution Orthant F a) {δ : ℝ} (hδ : 0 < δ)
    {L : ℝ≥0} (hL : LipschitzOnWith L F (ball a δ)) :
    ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ c * ‖minResidual id F x‖ := by
  obtain ⟨c, hc, hb⟩ :=
    (isVISemistableSolution_iff_eventually_norm_sub_le_mul_norm_naturalMap
      orthantClosed orthantConvex hF ha.1 hδ hL).mp ha
  exact ⟨c, hc, hb.mono fun x hx ↦ (naturalMap_orthant_eq_minResidual F x) ▸ hx⟩

/-- **Theorem 6.3.8** of [facchinei2003finite], with the local error bound
at every solution used by the proof. The nonvanishing growth condition is
expressed as failure of convergence of the nonnegative normalized residual to zero. -/
theorem theorem_6_3_8_of_local_bounds {F : E → E} {r : E → ℝ}
    (hF : Continuous F) (hr : ∀ x, 0 ≤ r x)
    (hne : {x | IsNonlinearSolution F x}.Nonempty)
    (hnear : ∀ a, IsNonlinearSolution F a → ∃ c > (0 : ℝ),
      ∀ᶠ x in 𝓝 a, infDist x {y | IsNonlinearSolution F y} ≤ c * ‖minResidual id F x‖)
    (hb : ∃ ε > (0 : ℝ), IsBounded {x | ‖minResidual id F x‖ ≤ ε})
    (hgrowth : ∀ x : ℕ → E, (∀ k, minResidual id F (x k) ≠ 0) →
      Tendsto (fun k ↦ ‖x k‖) atTop atTop →
      Tendsto (fun k ↦ ‖negativePart (x k)‖ / ‖x k‖) atTop (𝓝 0) →
      Tendsto (fun k ↦ ‖negativePart (F (x k))‖ / ‖x k‖) atTop (𝓝 0) →
      ¬ Tendsto (fun k ↦ r (x k) / ‖x k‖) atTop (𝓝 0)) :
    ∃ C > (0 : ℝ), ∀ x,
      infDist x {y | IsNonlinearSolution F y} ≤ C * (‖minResidual id F x‖ + r x) :=
  global_minResidual_bound_of_local_bounds hF hr hne hnear hb hgrowth

/-- A sufficient hypothesis for the local part of Theorem 6.3.8 is
semistability and local Lipschitz continuity at every solution. -/
theorem theorem_6_3_8_of_semistable_solutions {F : E → E} {r : E → ℝ}
    (hF : Continuous F) (hr : ∀ x, 0 ≤ r x)
    (hne : {x | IsNonlinearSolution F x}.Nonempty)
    (hstable : ∀ a, IsNonlinearSolution F a → IsVISemistableSolution Orthant F a)
    (hLip : ∀ a, IsNonlinearSolution F a → ∃ δ > (0 : ℝ), ∃ L : ℝ≥0,
      LipschitzOnWith L F (ball a δ))
    (hb : ∃ ε > (0 : ℝ), IsBounded {x | ‖minResidual id F x‖ ≤ ε})
    (hgrowth : ∀ x : ℕ → E, (∀ k, minResidual id F (x k) ≠ 0) →
      Tendsto (fun k ↦ ‖x k‖) atTop atTop →
      Tendsto (fun k ↦ ‖negativePart (x k)‖ / ‖x k‖) atTop (𝓝 0) →
      Tendsto (fun k ↦ ‖negativePart (F (x k))‖ / ‖x k‖) atTop (𝓝 0) →
      ¬ Tendsto (fun k ↦ r (x k) / ‖x k‖) atTop (𝓝 0)) :
    ∃ C > (0 : ℝ), ∀ x,
      infDist x {y | IsNonlinearSolution F y} ≤ C * (‖minResidual id F x‖ + r x) := by
  refine theorem_6_3_8_of_local_bounds hF hr hne (fun a ha ↦ ?_) hb hgrowth
  obtain ⟨δ, hδ, L, hL⟩ := hLip a ha
  obtain ⟨c, hc, hb⟩ := local_minResidual_bound hF (hstable a ha) hδ hL
  exact ⟨c, hc, hb.mono fun x hx ↦
    (infDist_le_dist_of_mem ha).trans (by rwa [dist_eq_norm])⟩

private theorem exists_uniform_positive_coordinate (y : E) (hy : ∀ i, 0 < y i) :
    ∃ m > (0 : ℝ), ∀ i, m ≤ y i := by
  classical
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
      (fun j ↦ y j) Finset.univ_nonempty
    exact ⟨y i, hy i, fun j ↦ hi j (Finset.mem_univ _)⟩
  · exact ⟨1, zero_lt_one, fun i ↦ (hn ⟨i⟩).elim⟩

private theorem norm_le_sum_abs (x : E) : ‖x‖ ≤ ∑ i, |x i| := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i ↦ |x i|) (fun _ _ ↦ abs_nonneg _)

private theorem pStar_growth {F : E → E} {σ : ℝ} (hP : IsPStarOnWith F univ σ)
    {y : E} (hy : y ∈ Orthant) (hFy : ∀ i, 0 < F y i) :
    ∃ m > (0 : ℝ), ∃ A B D : ℝ, ∀ x : E,
      m * ‖x‖ ≤ (1 + σ) * (∑ i, max 0 (x i * F x i)) +
        A * ‖negativePart x‖ + B * ‖negativePart (F x)‖ + D := by
  classical
  obtain ⟨m, hm, hmF⟩ := exists_uniform_positive_coordinate (F y) hFy
  let L := 1 + σ
  have hL : 1 ≤ L := le_add_of_nonneg_right hP.1.le
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  refine ⟨m, hm, ∑ i, (L * F y i + m), ∑ i, L * y i,
    ∑ i, L * y i * F y i, fun x ↦ ?_⟩
  let P (i : Fin n) := (x i - y i) * (F x i - F y i)
  let w (i : Fin n) := if 0 ≤ P i then L else 1
  have hw₁ (i : Fin n) : 1 ≤ w i := by dsimp only [w]; split <;> first | exact le_rfl | exact hL
  have hw₂ (i : Fin n) : w i ≤ L := by dsimp only [w]; split <;> first | rfl | assumption
  have hw₀ (i : Fin n) : 0 ≤ w i := zero_le_one.trans (hw₁ i)
  have hsum : 0 ≤ ∑ i, w i * P i := by
    have he : (∑ i, w i * P i) = (∑ i, P i) + σ * (∑ i, max 0 (P i)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [w]
      split_ifs with hi
      · rw [max_eq_right hi]
        dsimp only [L]
        ring
      · rw [max_eq_left (le_of_not_ge hi)]
        ring
    rw [he]
    have hh := hP.2 (mem_univ x) (mem_univ y)
    rw [← sum_blockPairing] at hh
    have hpair (i : Fin n) : blockPairing F x y i = P i := by
      rw [blockPairing, Real.inner_apply]
      ring
    simp only [hpair] at hh
    linarith only [hh]
  have hterm (i : Fin n) :
      w i * P i ≤ L * max 0 (x i * F x i) +
        (L * F y i + m) * ‖negativePart x‖ +
        (L * y i) * ‖negativePart (F x)‖ + L * y i * F y i - m * |x i| := by
    have hY : 0 ≤ y i := hy i
    have hFY : 0 ≤ F y i := (hFy i).le
    have h₁ : w i * (x i * F x i) ≤ L * max 0 (x i * F x i) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (hw₀ i)).trans
        (mul_le_mul_of_nonneg_right (hw₂ i) (le_max_left _ _))
    have h₂ : -(w i * y i * F x i) ≤ (L * y i) * ‖negativePart (F x)‖ := by
      have hn : -(F x i) ≤ ‖negativePart (F x)‖ := by
        have h := PiLp.norm_apply_le (negativePart (F x)) i
        rw [Real.norm_eq_abs, negativePart_apply, abs_of_nonneg (le_max_left _ _)] at h
        exact (le_max_right _ _).trans h
      calc
        _ = (w i * y i) * (-(F x i)) := by ring
        _ ≤ (w i * y i) * ‖negativePart (F x)‖ :=
          mul_le_mul_of_nonneg_left hn (mul_nonneg (hw₀ i) hY)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw₂ i) hY)
          (norm_nonneg _)
    have h₃ : -(w i * F y i * x i) ≤ (L * F y i + m) * ‖negativePart x‖ -
        m * |x i| := by
      by_cases hxi : 0 ≤ x i
      · rw [abs_of_nonneg hxi]
        have hp := mul_le_mul_of_nonneg_right
          ((hmF i).trans (le_mul_of_one_le_left hFY (hw₁ i))) hxi
        linarith only [hp, mul_nonneg (add_nonneg (mul_nonneg hL₀ hFY) hm.le)
          (norm_nonneg (negativePart x))]
      · have hn : |x i| ≤ ‖negativePart x‖ := by
          have h := PiLp.norm_apply_le (negativePart x) i
          rwa [Real.norm_eq_abs, negativePart_apply,
            max_eq_right (neg_nonneg.mpr (le_of_not_ge hxi)),
            abs_neg] at h
        rw [abs_of_neg (lt_of_not_ge hxi)] at hn ⊢
        have hh := (mul_le_mul_of_nonneg_left hn (mul_nonneg (hw₀ i) hFY)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw₂ i) hFY) (norm_nonneg _))
        nlinarith only [hh, mul_le_mul_of_nonneg_left hn hm.le]
    have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw₂ i) hY) hFY
    dsimp only [P]
    linarith only [h₁, h₂, h₃, h₄]
  have hAll := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hterm i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul] at hAll
  have hNorm := mul_le_mul_of_nonneg_left (norm_le_sum_abs x) hm.le
  change m * ‖x‖ ≤ L * (∑ i, max 0 (x i * F x i)) + _ + _ + _
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [hAll, hNorm, hsum]

private theorem pStar_positive_products_not_sublinear {F : E → E} {σ : ℝ}
    (hP : IsPStarOnWith F univ σ) {y : E} (hy : y ∈ Orthant) (hFy : ∀ i, 0 < F y i)
    (x : ℕ → E) (hEscape : Tendsto (fun k ↦ ‖x k‖) atTop atTop)
    (hx : Tendsto (fun k ↦ ‖negativePart (x k)‖ / ‖x k‖) atTop (𝓝 0))
    (hFx : Tendsto (fun k ↦ ‖negativePart (F (x k))‖ / ‖x k‖) atTop (𝓝 0)) :
    ¬ Tendsto (fun k ↦ (∑ i, max 0 (x k i * F (x k) i)) / ‖x k‖) atTop (𝓝 0) := by
  intro hp
  obtain ⟨m, hm, A, B, D, hb⟩ := pStar_growth hP hy hFy
  have hD : Tendsto (fun k ↦ D / ‖x k‖) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hEscape).const_mul D
  have hT := (((hp.const_mul (1 + σ)).add (hx.const_mul A)).add
    (hFx.const_mul B)).add hD
  simp only [mul_zero, zero_add] at hT
  have hm₀ : m ≤ 0 := ge_of_tendsto hT (by
    filter_upwards [hEscape.eventually_ge_atTop 1] with k hk
    have hk₀ : 0 < ‖x k‖ := zero_lt_one.trans_le hk
    have h := (div_le_div_of_nonneg_right (hb (x k)) hk₀.le)
    simpa only [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hk₀.ne'] using h)
  exact hm.not_ge hm₀

/-- **Corollary 6.3.9** of [facchinei2003finite], with local Lipschitz
continuity at the semistable solution. The coefficient in the bound is
uniform over all feasible and infeasible test points. -/
theorem corollary_6_3_9_of_locally_lipschitz {F : E → E} {σ : ℝ}
    (hF : Continuous F) (hP : IsPStarOnWith F univ σ) {a : E}
    (ha : IsVISemistableSolution Orthant F a) {δ : ℝ} (hδ : 0 < δ)
    {L : ℝ≥0} (hLip : LipschitzOnWith L F (ball a δ)) :
    ∃ C > (0 : ℝ), ∀ x,
      ‖x - a‖ ≤ C * (‖minResidual id F x‖ + ∑ i, max 0 (x i * F x i)) := by
  let A (_ : Fin n) := Ici (0 : ℝ)
  let S := {x | IsVariationalInequalitySolution F 0 0 (feasible A) x}
  have hK : feasible A = Orthant := by ext x; simp [feasible, A, nonnegOrthant]
  have hAcl (i : Fin n) : IsClosed (A i) := isClosed_Ici
  have hAc (i : Fin n) : Convex ℝ (A i) := convex_Ici _
  have haS : a ∈ S := by dsimp only [S]; rw [hK]; exact ha.1
  have hIso := IsVISemiregularSolution.eventually_eq_of_isVariationalInequalitySolution
    ((isVISemistableSolution_iff_isVISemiregularSolution hF).mp ha)
  have hOpen : IsOpen ((Subtype.val : S → E) ⁻¹' {a}) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hza : (z : E) = a := hz
    have ht : Tendsto (Subtype.val : S → E) (𝓝 z) (𝓝 a) := by
      rw [← hza]
      exact continuous_subtype_val.continuousAt
    exact (ht.eventually hIso).mono fun w hw ↦ hw (by
      have h : IsVariationalInequalitySolution F 0 0 (feasible A) (w : E) := w.property
      rwa [hK] at h)
  have hS : S = {a} := hP.isPZeroOn.solutions_eq_singleton_of_isolated_solution
    hF hAcl hAc haS hOpen
  have hcomp : IsCompact S := hS.symm ▸ isCompact_singleton
  have hNCP : {x | IsNonlinearSolution F x} = {a} :=
    (show S = {x | IsNonlinearSolution F x} by
      simp only [S, hK, isVariationalInequalitySolution_iff_isNonlinearSolution]).symm.trans hS
  have hsmall := hP.isPZeroOn.exists_pos_isBounded_naturalMap_sublevel hF hAcl hAc
    ⟨a, haS⟩ hcomp
  have hP₀ : IsPZeroOn F (feasible A) := fun _ _ _ _ hxy ↦
    hP.isPZeroOn (mem_univ _) (mem_univ _) hxy
  obtain ⟨ε, hε, hshift⟩ :=
    hP₀.exists_solution_add_const_of_isCompact hF.continuousOn hAcl hAc ⟨a, haS⟩ hcomp
  let e : E := WithLp.toLp 2 (fun _ ↦ 1)
  let t := ε / (2 * (1 + ‖e‖))
  have ht : 0 < t := by positivity
  have hshiftSmall : ‖-(t • e)‖ < ε := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_comm]
    change ‖e‖ * (ε / (2 * (1 + ‖e‖))) < ε
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith only [hε, mul_nonneg hε.le (norm_nonneg e)]
  obtain ⟨y, hy⟩ := hshift (-(t • e)) hshiftSmall
  rw [hK, isVariationalInequalitySolution_iff_isNonlinearSolution, isNonlinearSolution_iff] at hy
  have hyF (i : Fin n) : 0 < F y i := by
    have h := (hy i).2.1
    rw [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply] at h
    have he : e i = 1 := rfl
    rw [he, smul_eq_mul, mul_one] at h
    linarith only [h, ht]
  obtain ⟨c, hc, hb⟩ := local_minResidual_bound hF ha hδ hLip
  have hLocal : ∀ b, IsNonlinearSolution F b → ∃ c > (0 : ℝ),
      ∀ᶠ x in 𝓝 b, infDist x {z | IsNonlinearSolution F z} ≤ c * ‖minResidual id F x‖ := by
    intro b hsol
    have hb' : b = a := by
      have h : b ∈ {z | IsNonlinearSolution F z} := hsol
      simpa [hNCP] using h
    subst b
    exact ⟨c, hc, by simpa only [hNCP, infDist_singleton, dist_eq_norm] using hb⟩
  obtain ⟨C, hC, hAll⟩ := theorem_6_3_8_of_local_bounds hF
    (r := fun x ↦ ∑ i, max 0 (x i * F x i)) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
    (hNCP.symm ▸ singleton_nonempty a) hLocal
    (by simpa only [hK, naturalMap_orthant_eq_minResidual] using hsmall)
    (fun x _ ↦ pStar_positive_products_not_sublinear hP (fun i ↦ (hy i).1) hyF x)
  exact ⟨C, hC, by simpa only [hNCP, infDist_singleton, dist_eq_norm] using hAll⟩

end FacchineiPang.Chapter06
