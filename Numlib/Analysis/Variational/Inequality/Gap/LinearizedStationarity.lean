/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand
import Numlib.Analysis.Variational.Inequality.Gap.LinearizedContinuity
import Numlib.Analysis.Variational.Inequality.Polyhedral
import Numlib.Optimization.Constrained.ConstraintQualification

/-!
# Multiplier variation and stationarity of the linearized gap
-/

open Constrained Filter Set Topology

namespace LinearizedGap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  {g : ι → E → ℝ} {A : E →ₗ[ℝ] E} {F : E → E} {x y : E}

/-- Nonnegative KKT multipliers of the affine inequalities at the linearized gap maximizer. -/
def multiplierSet (g : ι → E → ℝ) (A : E →ₗ[ℝ] E) (F : E → E) (x y : E) :
    Set (ι → ℝ) :=
  {l | (∀ i, 0 ≤ l i) ∧
    0 = F x + A (y - x) + ∑ i, l i • gradient (g i) x ∧
    ∀ i, l i * (g i x + fderiv ℝ (g i) x (y - x)) = 0}

variable [FiniteDimensional ℝ E]

/-- The affine variational inequality at the gap maximizer yields a multiplier. -/
theorem multiplierSet_nonempty (hne : (linearizedFeasible g x).Nonempty)
    (hA : A.IsCoercive) (hy : y = RegularizedGap.maximizer hne (isClosed_linearizedFeasible g x)
      (convex_linearizedFeasible g x) hA F x) :
    (multiplierSet g A F x y).Nonempty := by
  let a (i : ι) := gradient (g i) x
  let b (i : ι) := fderiv ℝ (g i) x x - g i x
  let B (z : E) := F x + A (z - x)
  have hset : linearizedFeasible g x =
      {z | (∀ i, inner ℝ z (a i) ≤ b i) ∧
        (∀ j : Fin 0, inner ℝ z ((Fin.elim0 : Fin 0 → E) j) = (Fin.elim0 : Fin 0 → ℝ) j)} := by
    ext z
    simp only [linearizedFeasible, mem_ofPred_eq, Fin.forall_fin_zero, and_true]
    apply forall_congr'
    intro i
    rw [show inner ℝ z (a i) = inner ℝ (a i) z from real_inner_comm _ _,
      show a i = gradient (g i) x from rfl, inner_gradient_left, map_sub]
    dsimp only [b]
    constructor <;> intro h <;> linarith only [h]
  have hVI : IsVariationalInequalitySolution B 0 0 (linearizedFeasible g x) y := by
    rw [hy, isVariationalInequalitySolution_zero_zero_iff]
    exact RegularizedGap.maximizer_spec hne (isClosed_linearizedFeasible g x)
      (convex_linearizedFeasible g x) hA F x
  rw [hset, isVariationalInequalitySolution_zero_zero_iff_exists_polyhedral_multipliers] at hVI
  obtain ⟨_, _, l, μ, hl, hstat, hcomp⟩ := hVI
  refine ⟨l, hl, ?_, fun i => ?_⟩
  · simpa [B, a] using hstat
  · have hi := hcomp i
    rw [show inner ℝ y (a i) = inner ℝ (a i) y from real_inner_comm _ _,
      show a i = gradient (g i) x from rfl, inner_gradient_left] at hi
    dsimp only [b] at hi
    rw [map_sub]
    linear_combination -hi

/-- The objective variation with the maximizing point held fixed. -/
noncomputable def baseVariation (A : E →ₗ[ℝ] E) (F : E → E) (x y : E) : E →L[ℝ] ℝ :=
  innerSL ℝ (F x + A (y - x)) + (innerSL ℝ (x - y)).comp (fderiv ℝ F x)

/-- The constraint variation with the maximizing point held fixed. -/
noncomputable def constraintVariation (g : ι → E → ℝ) (x y : E) (i : ι) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (y - x)).comp (fderiv ℝ (fderiv ℝ (g i)) x)

/-- The first variation of the maximizing Lagrangian at fixed maximizer and multiplier. -/
noncomputable def lagrangianVariation (g : ι → E → ℝ) (A : E →ₗ[ℝ] E) (F : E → E)
    (x y : E) (l : ι → ℝ) : E →L[ℝ] ℝ :=
  baseVariation A F x y - ∑ i, l i • constraintVariation g x y i

/-- The directional multiplier formula takes the least Lagrangian variation over the
multipliers, or equivalently subtracts the maximum constraint variation. -/
def HasMultiplierDerivative (g : ι → E → ℝ) (A : E →ₗ[ℝ] E) (F : E → E) (x y : E) : Prop :=
  ∀ d, ∃ l ∈ multiplierSet g A F x y,
    HasRightLineDerivAt (value g A F) (lagrangianVariation g A F x y l d) x d ∧
      ∀ μ ∈ multiplierSet g A F x y,
        lagrangianVariation g A F x y l d ≤ lagrangianVariation g A F x y μ d

omit [FiniteDimensional ℝ E] in
/-- When the multiplier is unique, the right directional derivatives use the same
linear functional in every direction, so the two-sided Gâteaux derivative exists. -/
theorem HasMultiplierDerivative.hasLineDerivAt_of_unique
    (h : HasMultiplierDerivative g A F x y) {μ : ι → ℝ}
    (hμ : ∀ l ∈ multiplierSet g A F x y, l = μ) (d : E) :
    HasLineDerivAt ℝ (value g A F) (lagrangianVariation g A F x y μ d) x d := by
  have hr (v : E) : Tendsto (fun t => rightLineSlope (value g A F) x t v)
      (𝓝[>] (0 : ℝ)) (𝓝 (lagrangianVariation g A F x y μ v)) := by
    obtain ⟨l, hl, hderiv, _⟩ := h v
    rw [hμ l hl] at hderiv
    exact hasRightLineDerivAt_iff_tendsto.mp hderiv
  rw [hasLineDerivAt_iff_tendsto_slope_zero, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  refine ⟨?_, hr d⟩
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    simpa using (tendsto_neg_nhdsLT_neg (a := (0 : ℝ)))
  have ht := ((hr (-d)).comp hn).neg
  simpa only [Function.comp_def, map_neg, neg_neg, rightLineSlope, smul_neg, neg_smul, inv_neg,
    neg_add_rev] using ht

omit [FiniteDimensional ℝ E] in
/-- The direction to the linearized maximizer admits the multiplier-by-multiplier
upper bound in the linearized gap descent lemma. -/
theorem HasMultiplierDerivative.exists_descent_bound (h : HasMultiplierDerivative g A F x y) :
    let d := y - x
    ∃ v, HasRightLineDerivAt (value g A F) v x d ∧
      ∀ l ∈ multiplierSet g A F x y,
        v ≤ -inner ℝ (fderiv ℝ F x d) d + ∑ i, l i * max (g i x) 0 -
          ∑ i, l i * constraintVariation g x y i d := by
  classical
  let d := y - x
  obtain ⟨μ, _, hderiv, hle⟩ := h d
  refine ⟨_, hderiv, fun l hl => (hle l hl).trans ?_⟩
  have hstat := congrArg (fun z => inner ℝ z d) hl.2.1
  simp only [inner_zero_left, inner_add_left, sum_inner, real_inner_smul_left,
    inner_gradient_left] at hstat
  have hcomp : (∑ i, l i * (g i x + fderiv ℝ (g i) x d)) = 0 :=
    Finset.sum_eq_zero fun i _ => hl.2.2 i
  simp only [mul_add, Finset.sum_add_distrib] at hcomp
  have hupper : (∑ i, l i * g i x) ≤ ∑ i, l i * max (g i x) 0 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hl.1 i)
  change lagrangianVariation g A F x y l d ≤ _
  simp only [lagrangianVariation, baseVariation, sub_apply, add_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, innerSL_apply_apply]
  have hd : x - y = -d := by simp [d]
  rw [hd, inner_neg_left, real_inner_comm (fderiv ℝ F x d), inner_add_left]
  change _ ≤ -inner ℝ (fderiv ℝ F x d) d + _ - _
  linarith only [hstat, hcomp, hupper]

local notation "K" => (feasible (Fin.elim0 : Fin 0 → E → ℝ) g)

/-- Tangent stationarity and strict copositivity of one Lagrangian Jacobian force a zero
of the linearized gap. Slater makes the displacement to its optimizer tangent, even
when the optimizer lies outside the original feasible set. -/
theorem isSolution_of_stationary_of_strictlyCopositive {U : Set E}
    (hU : IsOpen U) (hKU : K ⊆ U) (hg : ∀ i, DifferentiableOn ℝ (g i) U)
    (hconv : ∀ i, ConvexOn ℝ U (g i)) {s : E} (hs : s ∈ U) (hslater : ∀ i, g i s < 0)
    (hA : A.IsSymmetricCoercive) (hx : x ∈ K) (hne : (linearizedFeasible g x).Nonempty)
    (hy : y = RegularizedGap.maximizer hne (isClosed_linearizedFeasible g x)
      (convex_linearizedFeasible g x) hA.isCoercive F x)
    (hDeriv : HasMultiplierDerivative g A F x y)
    (hstat : ∀ d ∈ posTangentConeAt K x, ∀ v,
      HasRightLineDerivAt (value g A F) v x d → 0 ≤ v)
    {l : ι → ℝ} (hl : l ∈ multiplierSet g A F x y)
    (hcop : ∀ d ∈ posTangentConeAt K x, inner ℝ (F x) d ≤ 0 → d ≠ 0 →
      0 < inner ℝ (fderiv ℝ F x d) d + ∑ i, l i * constraintVariation g x (x + d) i d) :
    IsVariationalInequalitySolution F 0 0 K x := by
  let d := y - x
  have hdx : ∀ i, DifferentiableAt ℝ (g i) x :=
    fun i => (hg i x (hKU hx)).differentiableAt (hU.mem_nhds (hKU hx))
  have hQ : IsMFCQPoint (Fin.elim0 : Fin 0 → E → ℝ) g x := by
    apply isMFCQPoint_iff_direction.mpr
    refine ⟨hx, linearIndependent_empty_type, s - x, fun i => i.elim0, fun i hi => ?_⟩
    have he := affine_le_of_convexOn (hconv i) (hKU hx) hs (hdx i).hasFDerivAt
    rw [mem_activeSet.mp hi, zero_add] at he
    exact he.trans_lt (hslater i)
  have hAb := hQ.isAbadiePoint (fun i => i.elim0) hdx
  let hL := RegularizedGap.maximizer_spec hne (isClosed_linearizedFeasible g x)
    (convex_linearizedFeasible g x) hA.isCoercive F x
  have hyL : y ∈ linearizedFeasible g x := hy ▸ hL.1
  have hdT : d ∈ posTangentConeAt K x := by
    rw [hAb.2]
    refine ⟨fun i => i.elim0, fun i hi => ?_⟩
    have hh := hyL i
    rwa [mem_activeSet.mp hi, zero_add] at hh
  have hxL : x ∈ linearizedFeasible g x := by
    intro i
    simpa only [sub_self, map_zero, add_zero] using (mem_feasible.mp hx).2 i
  have hv : 0 ≤ inner ℝ (F x + A d) (-d) := by
    change 0 ≤ inner ℝ (F x + A (y - x)) (-(y - x))
    rw [show -(y - x) = x - y by simp, hy]
    exact hL.2 x hxL
  have hF : inner ℝ (F x) d ≤ 0 := by
    rw [inner_neg_right, inner_add_left] at hv
    have hn : 0 ≤ inner ℝ (A d) d := by
      by_cases he : d = 0
      · simp [he]
      · exact (hA.isCoercive.inner_self_pos he).le
    linarith only [hv, hn]
  obtain ⟨v, hline, hbound⟩ := hDeriv.exists_descent_bound
  have hstat' := hstat d hdT v hline
  have hopt := hbound l hl
  have hgzero (i : ι) : max (g i x) 0 = 0 := max_eq_right ((mem_feasible.mp hx).2 i)
  simp only [hgzero, mul_zero, Finset.sum_const_zero, add_zero] at hopt
  have hzero : d = 0 := by
    by_contra hn
    have happ : x + d = y := by dsimp [d]; abel
    have hc := hcop d hdT hF hn
    rw [happ] at hc
    linarith only [hopt, hstat', hc]
  have he : y = x := sub_eq_zero.mp hzero
  have hgap : value g A F x = 0 := by
    unfold value
    rw [RegularizedGap.value_eq_objective_maximizer hne (isClosed_linearizedFeasible g x)
      (convex_linearizedFeasible g x) hA.isCoercive hA.isSymmetric, ← hy, he]
    simp [RegularizedGap.objective]
  exact isSolution_of_value_eq_zero hA hx
    (feasible_subset_linearizedFeasible hU hKU hconv hg (hKU hx)) hgap

end LinearizedGap
