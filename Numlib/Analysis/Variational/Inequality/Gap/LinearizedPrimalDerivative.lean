/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.LinearizedStationarity
import Numlib.Optimization.Linear.HalfspaceDuality

/-!
# The primal directional program for the linearized gap
-/

open Constrained ContinuousLinearMap ConvexAnalysis InnerProductSpace Set

namespace LinearizedGap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  {g : ι → E → ℝ} {A : E →ₗ[ℝ] E} {F : E → E} {x y : E}

/-- The feasible first-order motions at the maximizer when the base point
moves in direction `d`. Each binding linearized inequality gives one row. -/
def directionalPrimalFeasible (g : ι → E → ℝ) (x y d : E) : Set E :=
  {v | ∀ i, g i x + fderiv ℝ (g i) x (y - x) = 0 →
    constraintVariation g x y i d + fderiv ℝ (g i) x v ≤ 0}

omit [CompleteSpace E] in
/-- A strict point of a finite family of homogeneous linear inequalities
can be scaled into the halfspaces for any right-hand side. -/
private theorem exists_mem_halfspaces_of_strict_direction {σ : Type*} [Finite σ]
    (a : σ → E) (b : σ → ℝ) {w : E} (hw : ∀ i, inner ℝ w (a i) < 0) :
    ∃ v : E, ∀ i, inner ℝ v (a i) ≤ b i := by
  let _ : Fintype σ := Fintype.ofFinite σ
  let T := ∑ i, max (b i / inner ℝ w (a i)) 0
  refine ⟨T • w, fun i => ?_⟩
  have ht : b i / inner ℝ w (a i) ≤ T :=
    (le_max_left _ (0 : ℝ)).trans
      (Finset.single_le_sum (f := fun j => max (b j / inner ℝ w (a j)) 0)
        (fun j _ => le_max_right _ _) (Finset.mem_univ i))
  rw [real_inner_smul_left]
  calc
    _ ≤ (b i / inner ℝ w (a i)) * inner ℝ w (a i) :=
      mul_le_mul_of_nonpos_right ht (hw i).le
    _ = b i := div_mul_cancel₀ _ (hw i).ne

/-- The multiplier derivative is the fixed-maximizer variation minus
the attained minimum of the primal directional program. Strict
feasibility of the linearized inequalities suffices for this identification. -/
theorem HasMultiplierDerivative.exists_primal_dual_optima [FiniteDimensional ℝ E]
    (h : HasMultiplierDerivative g A F x y) {s : E}
    (hs : ∀ i, g i x + fderiv ℝ (g i) x (s - x) < 0) (d : E) :
    ∃ v ∈ directionalPrimalFeasible g x y d,
      IsMinOn (inner ℝ (F x + A (y - x))) (directionalPrimalFeasible g x y d) v ∧
      ∃ l ∈ multiplierSet g A F x y,
        IsMaxOn (fun l => ∑ i, l i * constraintVariation g x y i d)
          (multiplierSet g A F x y) l ∧
        inner ℝ (F x + A (y - x)) v = ∑ i, l i * constraintVariation g x y i d ∧
        HasRightLineDerivAt (value g A F)
          (baseVariation A F x y d - inner ℝ (F x + A (y - x)) v) x d := by
  classical
  let φ (i : ι) (z : E) := g i x + fderiv ℝ (g i) x (z - x)
  let I := activeSet φ y
  let _ : Fintype I := Fintype.ofFinite I
  let a (i : I) := gradient (g i) x
  let b (i : I) := -constraintVariation g x y i d
  let c := F x + A (y - x)
  have hs' (i : I) : inner ℝ (s - y) (a i) < 0 := by
    rw [real_inner_comm, show a i = gradient (g i) x from rfl, inner_gradient_left, map_sub]
    have he : g i x + fderiv ℝ (g i) x (y - x) = 0 := i.property
    have hn := hs i
    rw [map_sub] at he hn
    linarith only [he, hn]
  have hfeas : directionalPrimalFeasible g x y d = {v | ∀ i : I, inner ℝ v (a i) ≤ b i} := by
    ext v
    simp only [directionalPrimalFeasible, mem_ofPred_eq]
    constructor
    · intro hv i
      rw [real_inner_comm, show a i = gradient (g i) x from rfl, inner_gradient_left]
      have h := hv i i.property
      change _ ≤ -constraintVariation g x y i d
      linarith only [h]
    · intro hv i hi
      have he := hv ⟨i, hi⟩
      change inner ℝ v (gradient (g i) x) ≤ -constraintVariation g x y i d at he
      rw [real_inner_comm, inner_gradient_left] at he
      linarith only [he]
  obtain ⟨l₀, hl₀, hDeriv, hMin⟩ := h d
  have hl₀zero (i : ι) (hi : i ∉ I) : l₀ i = 0 :=
    (mul_eq_zero.mp (hl₀.2.2 i)).resolve_right hi
  have hl₀vec : ∑ i, l₀ i • gradient (g i) x = ∑ i : I, l₀ i • a i :=
    Constrained.sum_eq_sum_activeSet
      (g := φ) (x := y) (fun i hi => by rw [hl₀zero i hi, zero_smul])
  have hl₀scalar : ∑ i, l₀ i * constraintVariation g x y i d = -(∑ i : I, l₀ i * b i) := by
    have hm : ∑ i, l₀ i * constraintVariation g x y i d =
        ∑ i : I, l₀ i * constraintVariation g x y i d :=
      Constrained.sum_eq_sum_activeSet (g := φ) (x := y)
        (fun i hi => by rw [hl₀zero i hi, zero_mul])
    rw [hm]
    simp only [b, mul_neg, Finset.sum_neg_distrib, neg_neg]
  have hstat : c + ∑ i : I, l₀ i • a i = 0 := by rw [← hl₀vec]; exact hl₀.2.1.symm
  obtain ⟨v, hv, hOpt, μ, hμ, hμStat, _, hEq⟩ :=
    exists_isMinOn_halfspaces_eq_multiplier
      (exists_mem_halfspaces_of_strict_direction a b hs') (fun i => hl₀.1 i) hstat
  let total (i : ι) := if hi : i ∈ I then μ ⟨i, hi⟩ else 0
  have htotal0 (i : ι) (hi : i ∉ I) : total i = 0 := dite_eq_right hi
  have htotalI (i : I) : total i = μ i := dite_eq_left i.property
  have htotalVec : ∑ i, total i • gradient (g i) x = ∑ i : I, μ i • a i := by
    rw [Constrained.sum_eq_sum_activeSet (g := φ) (x := y)
      (fun i hi => by rw [htotal0 i hi, zero_smul])]
    exact Finset.sum_congr rfl fun i _ => by rw [htotalI]
  have htotalScalar : ∑ i, total i * constraintVariation g x y i d = -(∑ i : I, μ i * b i) := by
    have hm : ∑ i, total i * constraintVariation g x y i d =
        ∑ i : I, total i * constraintVariation g x y i d :=
      Constrained.sum_eq_sum_activeSet (g := φ) (x := y)
        (fun i hi => by rw [htotal0 i hi, zero_mul])
    rw [hm]
    simp only [htotalI, b, mul_neg, Finset.sum_neg_distrib, neg_neg]
  have htotal : total ∈ multiplierSet g A F x y := by
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · by_cases hi : i ∈ I
      · rw [show total i = μ ⟨i, hi⟩ from dite_eq_left hi]
        exact hμ ⟨i, hi⟩
      · rw [htotal0 i hi]
    · change 0 = c + ∑ i, total i • gradient (g i) x
      rw [htotalVec, hμStat]
    · by_cases hi : i ∈ I
      · change g i x + fderiv ℝ (g i) x (y - x) = 0 at hi
        rw [hi, mul_zero]
      · rw [htotal0 i hi, zero_mul]
  have hLag (l : ι → ℝ) : lagrangianVariation g A F x y l d =
      baseVariation A F x y d - ∑ i, l i * constraintVariation g x y i d := by
    simp only [lagrangianVariation, sub_apply, sum_apply, smul_apply, smul_eq_mul]
  have hBound : -(∑ i : I, l₀ i * b i) ≤ inner ℝ c v :=
    linear_le_inner_of_halfspace_multipliers hv (fun i => hl₀.1 i) hstat
  have hBound' := hMin total htotal
  rw [hLag, hLag, hl₀scalar, htotalScalar, ← hEq] at hBound'
  have hVal : inner ℝ c v = -(∑ i : I, l₀ i * b i) :=
    le_antisymm (by linarith only [hBound']) hBound
  refine ⟨v, hfeas ▸ hv, hfeas ▸ hOpt, l₀, hl₀, ?_, hVal.trans hl₀scalar.symm, ?_⟩
  · apply isMaxOn_iff.mpr
    intro l hl
    have he := hMin l hl
    rw [hLag, hLag] at he
    linarith only [he]
  · rwa [hLag, hl₀scalar, ← hVal] at hDeriv

/-- The linearized gap's directional derivative subtracts the attained
primal LP optimum from the fixed-maximizer objective variation. -/
theorem HasMultiplierDerivative.exists_primal_minimizer [FiniteDimensional ℝ E]
    (h : HasMultiplierDerivative g A F x y) {s : E}
    (hs : ∀ i, g i x + fderiv ℝ (g i) x (s - x) < 0) (d : E) :
    ∃ v ∈ directionalPrimalFeasible g x y d,
      IsMinOn (inner ℝ (F x + A (y - x))) (directionalPrimalFeasible g x y d) v ∧
      HasRightLineDerivAt (value g A F)
        (baseVariation A F x y d - inner ℝ (F x + A (y - x)) v) x d := by
  obtain ⟨v, hv, hMin, _, _, _, _, hDeriv⟩ := h.exists_primal_dual_optima hs d
  exact ⟨v, hv, hMin, hDeriv⟩

end LinearizedGap
