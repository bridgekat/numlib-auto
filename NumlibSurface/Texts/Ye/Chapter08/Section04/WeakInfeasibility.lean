/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section04.NewtonClusters
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Ye, Section 8.4.4: Weak infeasibility of the original problem

In the paragraph following Theorem 8.29, the recovery alternatives apply to
asymptotically solvable and strongly infeasible problems [ye1997interior].
The standing hypotheses of continuity, monotonicity on the positive orthant,
and scaled Lipschitz continuity also permit a weakly infeasible problem. The
scalar field $f(x)=-1/(1+x)$ has residuals approaching zero along points
escaping to infinity, and every bounded strictly positive approximating
sequence is excluded by the negative limiting field value.

## Main results

* `Ye.exists_scaledLipschitz_weaklyInfeasibleMcp`: a weakly infeasible problem satisfying the
  standing hypotheses.
* `Ye.exists_scaledLipschitz_weaklyInfeasibleMcp_cluster`: a run of the homogeneous method with
  a maximal cluster point whose last primal and slack coordinates are both zero.

## Deviations from the source

* **Paragraph after Theorem 8.29** (correction). The recovered maximal solution need not be a
  solution or an infeasibility certificate. See
  `Ye.exists_scaledLipschitz_weaklyInfeasibleMcp_cluster`.
-/

open Set Filter Complementarity Complementarity.InteriorPoint
open scoped Topology RealInnerProductSpace

namespace Ye

local notation "V" => EuclideanSpace ℝ Unit

private noncomputable def scalarCoord : V ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ (fun _ : Unit => ℝ)

@[simp]
private theorem scalarCoord_apply (x : V) : scalarCoord x = x () := rfl

@[simp]
private theorem scalarCoord_symm_apply (t : ℝ) : scalarCoord.symm t () = t := rfl

private noncomputable def weakField (x : V) : V :=
  scalarCoord.symm (-(1 + scalarCoord x)⁻¹)

private noncomputable def weakModulus (α : ℝ) : ℝ :=
  (1 - α)⁻¹

private noncomputable def weakDerivative (x : V) : V →L[ℝ] V :=
  ((1 + scalarCoord x) ^ 2)⁻¹ • ContinuousLinearMap.id ℝ V

private theorem weakField_hasFDerivAt (x : V) (hx : 1 + scalarCoord x ≠ 0) :
    HasFDerivAt weakField (weakDerivative x) x := by
  have hx₁ : HasDerivAt (fun t : ℝ => 1 + t) 1 (scalarCoord x) :=
    (hasDerivAt_id _).const_add _
  have hd : HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-((1 + scalarCoord x) ^ 2)⁻¹)
      (scalarCoord x) := by
    simpa only [Function.comp_def, mul_one] using (hasDerivAt_inv hx).comp (scalarCoord x) hx₁
  have hd' : HasDerivAt (fun t : ℝ => -(1 + t)⁻¹) (((1 + scalarCoord x) ^ 2)⁻¹)
      (scalarCoord x) := by
    simpa only [neg_neg] using hd.fun_neg
  have hr := scalarCoord.symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hd'.hasFDerivAt.comp x scalarCoord.toContinuousLinearMap.hasFDerivAt)
  change HasFDerivAt weakField _ x at hr
  convert hr using 1
  ext d : 1
  apply scalarCoord.injective
  simp [weakDerivative, smul_eq_mul, mul_comm]

private theorem weakField_monotone :
    ∀ x ∈ interior (nonnegOrthant Unit), ∀ y ∈ interior (nonnegOrthant Unit),
      0 ≤ ⟪x - y, weakField x - weakField y⟫ := by
  intro x hx y hy
  have hx₀ := mem_interior_nonnegOrthant_iff.mp hx ()
  have hy₀ := mem_interior_nonnegOrthant_iff.mp hy ()
  have hx₁ : 0 < 1 + x () := by linarith
  have hy₁ : 0 < 1 + y () := by linarith
  rw [inner_eq_sum_coordProduct]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  change 0 ≤ (x () - y ()) * (-(1 + x ())⁻¹ - (-(1 + y ())⁻¹))
  rw [sub_neg_eq_add]
  rw [show (x () - y ()) * (-(1 + x ())⁻¹ + (1 + y ())⁻¹) =
    (x () - y ()) ^ 2 / ((1 + x ()) * (1 + y ())) by
      field_simp [hx₁.ne', hy₁.ne']
      ring]
  exact div_nonneg (sq_nonneg _) (mul_nonneg hx₁.le hy₁.le)

private theorem weakField_scalar_remainder {x d α : ℝ} (hx : 0 < x) (hα : α < 1)
    (hd : |d| ≤ α * x) :
    |x * (-(1 + x + d)⁻¹ - (-(1 + x)⁻¹) - ((1 + x) ^ 2)⁻¹ * d)| ≤
      weakModulus α * (d * (((1 + x) ^ 2)⁻¹ * d)) := by
  have h₁ : 0 < 1 + x := by linarith
  have h₂ : 0 < (1 - α) * x := mul_pos (sub_pos.mpr hα) hx
  have h₃ : (1 - α) * x ≤ 1 + x + d := by linarith only [(abs_le.mp hd).1]
  have h₄ : 0 < 1 + x + d := h₂.trans_le h₃
  let Q := d * (((1 + x) ^ 2)⁻¹ * d)
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    rw [show d * (((1 + x) ^ 2)⁻¹ * d) = ((1 + x) ^ 2)⁻¹ * d ^ 2 by ring]
    positivity
  have hR : x * (-(1 + x + d)⁻¹ - (-(1 + x)⁻¹) - ((1 + x) ^ 2)⁻¹ * d) =
      -(x / (1 + x + d) * Q) := by
    dsimp only [Q]
    field_simp [h₁.ne', h₄.ne']
    ring
  rw [hR, abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg hx.le h₄.le) hQ)]
  refine mul_le_mul_of_nonneg_right ?_ hQ
  calc
    _ ≤ x / ((1 - α) * x) := div_le_div_of_nonneg_left hx.le h₂ h₃
    _ = _ := by
      rw [weakModulus]
      field_simp [(sub_pos.mpr hα).ne', hx.ne']

private theorem weakField_scaledLipschitz : IsScaledLipschitz weakField weakModulus := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hx₀ := mem_interior_nonnegOrthant_iff.mp hx ()
    exact (weakField_hasFDerivAt x (by
      have hs : 0 < 1 + scalarCoord x := by simpa using add_pos_of_pos_of_nonneg one_pos hx₀.le
      exact hs.ne')).differentiableAt
  · intro a ha b hb hab
    unfold weakModulus
    rw [inv_eq_one_div, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hb.2) (by linarith)
  · intro a ha
    refine ⟨?_, fun x hx d hd => ?_⟩
    · rw [weakModulus, inv_eq_one_div, lt_div_iff₀ (sub_pos.mpr ha.2)]
      linarith only [ha.1]
    · have hx₀ := mem_interior_nonnegOrthant_iff.mp hx ()
      have hs : 0 < 1 + scalarCoord x := by simpa using add_pos_of_pos_of_nonneg one_pos hx₀.le
      rw [(weakField_hasFDerivAt x hs.ne').fderiv, inner_eq_sum_coordProduct]
      simpa [scaledLipschitzRemainderNorm, weakField, weakDerivative, smul_eq_mul, add_assoc] using
        weakField_scalar_remainder hx₀ ha.2 (hd ())

private theorem weakField_not_stronglyInfeasible : ¬IsStronglyInfeasible weakField := by
  intro h
  apply h
  let x (k : ℕ) : ℝ := (k : ℝ) + 1
  let s (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let u (k : ℕ) : V × V := (scalarCoord.symm (x k), scalarCoord.symm (s k))
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have hh := hs.comp (tendsto_add_atTop_nat 1)
    refine hh.congr fun k => ?_
    change 1 / (((k + 1 : ℕ) : ℝ) + 1) = 1 / ((k : ℝ) + 2)
    rw [Nat.cast_add, Nat.cast_one, add_assoc]
    norm_num
  refine ⟨u, fun k => ?_, ?_⟩
  · refine ⟨mem_interior_nonnegOrthant_iff.mpr ?_, mem_interior_nonnegOrthant_iff.mpr ?_⟩
    · intro i
      cases i
      change 0 < x k
      dsimp [x]
      positivity
    · intro i
      cases i
      change 0 < s k
      dsimp [s]
      positivity
  · have hh := scalarCoord.symm.continuous.continuousAt.tendsto.comp (hs.add ht)
    rw [add_zero, map_zero] at hh
    refine hh.congr fun k => ?_
    apply scalarCoord.injective
    change scalarCoord (scalarCoord.symm (s k + 1 / ((k : ℝ) + 2))) =
      scalarCoord ((u k).2 - weakField (u k).1)
    simp only [u, weakField, map_sub, ContinuousLinearEquiv.apply_symm_apply, sub_neg_eq_add]
    rw [show 1 + x k = (k : ℝ) + 2 by dsimp [x]; ring, one_div]

private theorem weakField_not_asymptoticallyFeasible (p : V × V) :
    ¬IsAsymptoticallyFeasiblePoint weakField p := by
  intro hp
  have hn := hp.nonneg
  obtain ⟨u, _, hu, hr⟩ := hp
  have hx : 0 < 1 + scalarCoord p.1 := by
    change 0 < 1 + p.1 ()
    exact add_pos_of_pos_of_nonneg one_pos (hn.1 ())
  have hf := (weakField_hasFDerivAt p.1 hx.ne').continuousAt.tendsto.comp hu.fst_nhds
  have he := sub_eq_zero.mp (tendsto_nhds_unique (hu.snd_nhds.sub hf) hr)
  have hs := hn.2 ()
  change 0 ≤ p.2 () at hs
  rw [he] at hs
  change 0 ≤ -(1 + scalarCoord p.1)⁻¹ at hs
  exact (neg_neg_of_pos (inv_pos.mpr hx)).not_ge hs

/-- The standing hypotheses of Theorem 8.29 allow an original problem that
is neither asymptotically solvable nor strongly infeasible. -/
theorem exists_scaledLipschitz_weaklyInfeasibleMcp :
    ∃ (f : V → V) (v : ℝ → ℝ), IsScaledLipschitz f v ∧
      (∀ x ∈ interior (nonnegOrthant Unit), ∀ y ∈ interior (nonnegOrthant Unit),
        0 ≤ ⟪x - y, f x - f y⟫) ∧
      ¬IsAsymptoticallySolvable f ∧ ¬IsStronglyInfeasible f := by
  refine ⟨weakField, weakModulus, weakField_scaledLipschitz, weakField_monotone, ?_,
    weakField_not_stronglyInfeasible⟩
  rintro ⟨p, hp, _⟩
  exact weakField_not_asymptoticallyFeasible p hp


/-- **Section 8.4.4** of [ye1997interior], counterexample to the recovery claim after
Theorem 8.29. There is a scalar field $f$, scaled Lipschitz and monotone on the positive orthant,
and a run of the homogeneous method with a maximal cluster point whose last primal and slack
coordinates are both zero. Each recovery test requires a strictly positive coordinate. -/
theorem exists_scaledLipschitz_weaklyInfeasibleMcp_cluster :
    ∃ (f : V → V) (v : ℝ → ℝ)
      (p : ℕ → EuclideanSpace ℝ (Unit ⊕ Unit) × EuclideanSpace ℝ (Unit ⊕ Unit))
      (z : EuclideanSpace ℝ (Unit ⊕ Unit) × EuclideanSpace ℝ (Unit ⊕ Unit)),
      IsScaledLipschitz f v ∧
        (∀ x ∈ interior (nonnegOrthant Unit), ∀ y ∈ interior (nonnegOrthant Unit),
          0 ≤ ⟪x - y, f x - f y⟫) ∧
        IsHomogeneousMcpRun f (globalHomogeneousMcpModulus v) p ∧
        IsHomogeneousMcpRunClusterPoint p z ∧ IsHomogeneousMcpMaximalSolution f z ∧
        (homogeneousMcpBlocks z.1).2 = 0 ∧ (homogeneousMcpBlocks z.2).2 = 0 := by
  obtain ⟨f, v, hv, hm, hns, hni⟩ := exists_scaledLipschitz_weaklyInfeasibleMcp
  obtain ⟨p, hp⟩ := exists_homogeneousMcpRun_of_scaledLipschitz hv hm
  have hψ := theorem_8_25_iii_global hv
  obtain ⟨z, hz⟩ := hp.exists_clusterPoint hv.1 hψ hm
  have hmax := hz.maximal hp hv.1 hψ hm
  have htest := hz.solution_or_certificate hp hv.1 hψ hm
  have hn := hmax.1.nonneg
  refine ⟨f, v, p, z, hv, hm, hp, hz, hmax, ?_, ?_⟩
  · exact le_antisymm (le_of_not_gt (hns ∘ htest.1.mpr)) (hn.1 (Sum.inr ()))
  · exact le_antisymm (le_of_not_gt (hni ∘ htest.2.mpr)) (hn.2 (Sum.inr ()))

end Ye
