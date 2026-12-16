/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section07

/-!
# The two-dimensional moving halfspace example

Example 4.7.4 of [facchinei2003finite] gives a projector whose parameter
dependence fails to be locally Lipschitz. In the reference slice (p=0)
the two active gradients are identical and constant in the primal input,
so every subset has constant rank there. Along (p=(t,0)) with (t>0)
the two gradients are independent. Thus the use of CRCQ in Theorem 4.7.5
requires constant rank as both the primal variable and parameter vary.
-/

open Set Filter Metric Constrained
open scoped Topology ContDiff NNReal

namespace FacchineiPang.Chapter04

local notation "E" => EuclideanSpace ℝ (Fin 2)

private noncomputable def pt (a b : ℝ) : E := !₂[a, b]

@[simp] private theorem pt_zero (a b : ℝ) : pt a b 0 = a := rfl

@[simp] private theorem pt_one (a b : ℝ) : pt a b 1 = b := rfl

private theorem inner_two (x y : E) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem pt_sub (a b c d : ℝ) : pt a b - pt c d = pt (a - c) (b - d) := by
  ext i; fin_cases i <;> rfl

private theorem norm_pt (a b : ℝ) : ‖pt a b‖ = √(a ^ 2 + b ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

private theorem pt_zero_zero : pt 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

/-- The parametric affine inequalities in Example 4.7.4 of [facchinei2003finite]. -/
def example_4_7_4_constraints (j : Fin 2) (q : E × E) : ℝ :=
  if j = 0 then q.1 0 else q.1 0 + q.2 0 * q.1 1 + q.2 1

/-- The projection of $(1,0)$ in Example 4.7.4 of [facchinei2003finite]. -/
noncomputable def example_4_7_4_projector (p : E) : E :=
  bestApprox (equation_4_7_1 example_4_7_4_constraints p) (pt 1 0)

private def feasibleSlice (a b : ℝ) : Set E := {x | x 0 ≤ 0 ∧ x 0 + a * x 1 + b ≤ 0}

private theorem feasibleSlice_eq (a b : ℝ) :
    equation_4_7_1 example_4_7_4_constraints (pt a b) = feasibleSlice a b := by
  ext x
  simp [equation_4_7_1, feasibleSlice, example_4_7_4_constraints, Fin.forall_fin_two]

private theorem feasibleSlice_closed (a b : ℝ) : IsClosed (feasibleSlice a b) := by
  have h₀ := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have h₁ := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  exact (isClosed_le h₀ continuous_const).inter
    (isClosed_le ((h₀.add (continuous_const.mul h₁)).add continuous_const) continuous_const)

private theorem feasibleSlice_convex (a b : ℝ) : Convex ℝ (feasibleSlice a b) := by
  intro x hx y hy c d hc hd hcd
  have hx' : x 0 + a * x 1 + b ≤ 0 := hx.2
  have hy' : y 0 + a * y 1 + b ≤ 0 := hy.2
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hx.1)
      (mul_nonpos_of_nonneg_of_nonpos hd hy.1)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hc hx',
      mul_nonpos_of_nonneg_of_nonpos hd hy', congrArg (fun r : ℝ => b * r) hcd]

private theorem projector_eq_of_multipliers {a b lam μ : ℝ} {x : E}
    (hfeas : x ∈ feasibleSlice a b) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hlamx : lam * x 0 = 0) (hμx : μ * (x 0 + a * x 1 + b) = 0)
    (h₀ : 1 - x 0 = lam + μ) (h₁ : -x 1 = μ * a) :
    example_4_7_4_projector (pt a b) = x := by
  have := FiniteDimensional.completeSpace ℝ E
  rw [example_4_7_4_projector, feasibleSlice_eq]
  refine (bestApprox_eq_iff ⟨x, hfeas⟩ (feasibleSlice_closed a b)
    (feasibleSlice_convex a b)).mpr ⟨hfeas, fun y hy => ?_⟩
  have hy' : y 0 + a * y 1 + b ≤ 0 := hy.2
  rw [inner_two, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
    pt_zero, pt_one, zero_sub, h₀, h₁]
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hlam hy.1,
    mul_nonpos_of_nonneg_of_nonpos hμ hy', hlamx, hμx]

/-- Example 4.7.4 of [facchinei2003finite]. The projection formulas in the
three parameter regions. -/
theorem example_4_7_4 (a b : ℝ) :
    (b ≤ 0 → example_4_7_4_projector !₂[a, b] = !₂[0, 0]) ∧
    (0 < b → b ≤ a ^ 2 → example_4_7_4_projector !₂[a, b] = !₂[0, -b / a]) ∧
    (a ^ 2 ≤ b → example_4_7_4_projector !₂[a, b] =
      !₂[(a ^ 2 - b) / (1 + a ^ 2), (-a - a * b) / (1 + a ^ 2)]) := by
  change (b ≤ 0 → example_4_7_4_projector (pt a b) = pt 0 0) ∧
    (0 < b → b ≤ a ^ 2 → example_4_7_4_projector (pt a b) = pt 0 (-b / a)) ∧
    (a ^ 2 ≤ b → example_4_7_4_projector (pt a b) =
      pt ((a ^ 2 - b) / (1 + a ^ 2)) ((-a - a * b) / (1 + a ^ 2)))
  constructor
  · intro hb
    apply projector_eq_of_multipliers (lam := 1) (μ := 0)
    · exact ⟨by simp, by simpa only [pt_zero, pt_one, mul_zero, zero_add] using hb⟩
    all_goals norm_num
  constructor
  · intro hb hba
    have ha : a ≠ 0 := by
      intro h
      simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hba
      exact hb.not_ge hba
    have ha₂ : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    let μ := b / a ^ 2
    have hμ : μ ≤ 1 := (div_le_one₀ ha₂).mpr hba
    have he : a * (-b / a) + b = 0 := by field_simp; ring
    apply projector_eq_of_multipliers (lam := 1 - μ) (μ := μ)
    · exact ⟨by simp, by simpa only [pt_zero, pt_one, zero_add, he] using le_refl (0 : ℝ)⟩
    · exact sub_nonneg.mpr hμ
    · exact div_nonneg hb.le ha₂.le
    · simp
    · simp only [pt_zero, pt_one, zero_add, he, mul_zero]
    · simp
    · simp only [pt_one, μ]
      field_simp
  · intro hab
    have hb : 0 ≤ b := (sq_nonneg a).trans hab
    have hden : 0 < 1 + a ^ 2 := by positivity
    let μ := (1 + b) / (1 + a ^ 2)
    have he : (a ^ 2 - b) / (1 + a ^ 2) + a * ((-a - a * b) / (1 + a ^ 2)) + b = 0 := by
      field_simp; ring
    apply projector_eq_of_multipliers (lam := 0) (μ := μ)
    · exact ⟨div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) hden.le,
        by simpa only [pt_zero, pt_one, he] using le_refl (0 : ℝ)⟩
    · exact le_rfl
    · exact div_nonneg (by positivity) hden.le
    · simp
    · simp only [pt_zero, pt_one, he, mul_zero]
    · simp only [pt_zero, zero_add, μ]
      field_simp; ring
    · simp only [pt_one, μ]
      field_simp; ring

/-- The constraints are smooth and convex in the primal variable. MFCQ holds
at the reference projection, and every derivative of a primal slice at
the reference parameter is independent of the primal point. -/
theorem example_4_7_4_fixed_slice :
    (∀ j, ContDiff ℝ 2 (example_4_7_4_constraints j)) ∧
    (∀ (p : E) j, ConvexOn ℝ univ (fun x => example_4_7_4_constraints j (x, p))) ∧
    IsMFCQPoint (fun (i : Fin 0) _ => i.elim0)
      (fun j x => example_4_7_4_constraints j (x, 0)) (example_4_7_4_projector 0) ∧
    ∀ (x : E) j, fderiv ℝ (fun y => example_4_7_4_constraints j (y, 0)) x =
      fderiv ℝ (fun y => example_4_7_4_constraints j (y, 0)) 0 := by
  let L (i : Fin 2) : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have hcd₀ : ContDiff ℝ 2 (fun x : E => x 0) := (L 0).contDiff
  have hcd₁ : ContDiff ℝ 2 (fun x : E => x 1) := (L 1).contDiff
  have hzero (x : E) (j : Fin 2) : example_4_7_4_constraints j (x, 0) = x 0 := by
    simp [example_4_7_4_constraints]
  have hproj : example_4_7_4_projector (pt 0 0) = pt 0 0 := (example_4_7_4 0 0).1 le_rfl
  rw [pt_zero_zero] at hproj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · change ContDiff ℝ 2 (example_4_7_4_constraints 0)
      have he : example_4_7_4_constraints 0 = fun q => q.1 0 := by
        funext q
        exact ite_eq_left rfl
      rw [he]
      exact hcd₀.comp contDiff_fst
    · change ContDiff ℝ 2 (example_4_7_4_constraints 1)
      have he : example_4_7_4_constraints 1 =
          fun q => q.1 0 + q.2 0 * q.1 1 + q.2 1 := by
        funext q
        exact ite_eq_right (by decide)
      rw [he]
      fun_prop
  · intro p j
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    fin_cases j
    · change (a • x + b • y) 0 ≤ a * x 0 + b * y 0
      exact le_rfl
    · change (a • x + b • y) 0 + p 0 * (a • x + b • y) 1 + p 1 ≤
        a * (x 0 + p 0 * x 1 + p 1) + b * (y 0 + p 0 * y 1 + p 1)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith only [congrArg (fun r : ℝ => r * p 1) hab]
  · rw [hproj, isMFCQPoint_iff_direction]
    refine ⟨⟨fun i => i.elim0, fun j => ?_⟩, linearIndependent_empty_type, pt (-1) 0,
      fun i => i.elim0, fun j _ => ?_⟩
    · simp only [hzero, PiLp.zero_apply, le_refl]
    · have he : (fun y => example_4_7_4_constraints j (y, 0)) = L 0 :=
        funext fun y => hzero y j
      rw [he, ContinuousLinearMap.fderiv]
      change -1 < (0 : ℝ)
      norm_num
  · intro x j
    have he : (fun y => example_4_7_4_constraints j (y, 0)) = L 0 :=
      funext fun y => hzero y j
    rw [he, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]

/-- In Example 4.7.4 the parameterized projection is Lipschitz on no
neighborhood of zero. For $t>0$, the projection displacement between
parameters $(t,0)$ and $(t,t^2)$ has norm $t$. -/
theorem example_4_7_4_not_locally_lipschitz :
    ¬ ∃ U ∈ 𝓝 (0 : E), ∃ L : ℝ≥0, LipschitzOnWith L example_4_7_4_projector U := by
  rintro ⟨U, hU, L, hL⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let t := min (r / 4) (1 / (2 * ((L : ℝ) + 1)))
  have hLp : 0 < (L : ℝ) + 1 := by positivity
  have ht : 0 < t :=
    lt_min (div_pos hr (by norm_num)) (div_pos zero_lt_one (mul_pos (by norm_num) hLp))
  have htr : t ≤ r / 4 := min_le_left _ _
  have hLt : ((L : ℝ) + 1) * t ≤ 1 / 2 := by
    calc
      ((L : ℝ) + 1) * t ≤ ((L : ℝ) + 1) * (1 / (2 * ((L : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hLp.le
      _ = 1 / 2 := by field_simp [hLp.ne']
  have ht₁ : t ≤ 1 := by nlinarith only [hLt, mul_nonneg (NNReal.coe_nonneg L) ht.le]
  have hp : pt t 0 ∈ U := by
    apply hball
    rw [mem_ball, dist_zero_right, norm_pt, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.sqrt_sq ht.le]
    linarith only [htr, hr]
  have hq : pt t (t ^ 2) ∈ U := by
    apply hball
    rw [mem_ball, dist_zero_right, norm_pt]
    have hnorm : √(t ^ 2 + (t ^ 2) ^ 2) ≤ t + t ^ 2 := by
      apply (Real.sqrt_le_iff).2
      exact ⟨by positivity, by nlinarith only [mul_nonneg ht.le (sq_nonneg t)]⟩
    have ht₂ : t ^ 2 ≤ t := by nlinarith only [mul_le_mul_of_nonneg_left ht₁ ht.le]
    linarith only [hnorm, ht₂, htr, hr]
  have hpProj : example_4_7_4_projector (pt t 0) = pt 0 0 := (example_4_7_4 t 0).1 le_rfl
  have hqProj : example_4_7_4_projector (pt t (t ^ 2)) = pt 0 (-t) := by
    have hp' : example_4_7_4_projector (pt t (t ^ 2)) = pt 0 (-(t ^ 2) / t) :=
      (example_4_7_4 t (t ^ 2)).2.1 (sq_pos_of_pos ht) le_rfl
    rw [hp']
    congr 1
    rw [pow_two]
    field_simp [ht.ne']
  have hin := hL.dist_le_mul (pt t 0) hp (pt t (t ^ 2)) hq
  simp only [hpProj, hqProj, dist_eq_norm, pt_sub, norm_pt,
    sub_self, zero_sub, neg_neg, zero_pow (by decide : 2 ≠ 0),
    zero_add, neg_sq, Real.sqrt_sq ht.le, Real.sqrt_sq (sq_nonneg t)] at hin
  have hprod := mul_le_mul_of_nonneg_right hLt ht.le
  nlinarith only [hprod, hin, ht, sq_nonneg t]

/-- Fixing the projection input at $(1,0)$ in Example 4.7.4 rules out
joint local Lipschitz continuity at the reference input and parameter. -/
theorem example_4_7_4_not_jointly_lipschitz :
    ¬ ∃ U ∈ 𝓝 ((!₂[1, 0] : E), (0 : E)), ∃ L : ℝ≥0,
      LipschitzOnWith L
        (fun q : E × E => bestApprox (equation_4_7_1 example_4_7_4_constraints q.2) q.1) U := by
  rintro ⟨U, hU, L, hL⟩
  let input (p : E) := (pt 1 0, p)
  have hinput : Tendsto input (𝓝 (0 : E)) (𝓝 (pt 1 0, (0 : E))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine example_4_7_4_not_locally_lipschitz ⟨input ⁻¹' U, hinput.eventually hU, L, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  have h := hL.dist_le_mul (input p) hp (input q) hq
  change dist (example_4_7_4_projector p) (example_4_7_4_projector q) ≤
    (L : ℝ) * dist (pt 1 0, p) (pt 1 0, q) at h
  rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h

end FacchineiPang.Chapter04
