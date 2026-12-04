/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Numlib.Optimization.Constrained.Abadie
import Numlib.Optimization.Constrained.ConstantRankFiber
import Numlib.Optimization.Descent

/-!
# The ambient constant-rank condition implies Abadie's condition
-/

open Filter InnerProductSpace Metric Set Topology
open scoped NNReal

namespace Constrained

variable {ι κ ν : Type*} [Finite ι] [Finite κ] [Fintype ν]
local notation "E" => EuclideanSpace ℝ ν

/-- Constant rank for every subset of the equality and active inequality
gradients, in an ambient neighborhood of a feasible point. -/
def IsAmbientCRCQPoint (h : ι → E → ℝ) (g : κ → E → ℝ) (x : E) : Prop :=
  x ∈ feasible h g ∧
    ∀ᶠ y in 𝓝 x, ∀ J : Finset (ι ⊕ κ),
      (∀ j ∈ J, ∀ k, j = Sum.inr k → k ∈ activeSet g x) →
      Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun j : J => gradient (Sum.elim h g j) y)) =
      Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun j : J => gradient (Sum.elim h g j) x))

/-- Ambient CRCQ implies the equality of the true tangent cone and the
linearization cone for a smooth system of equalities and inequalities. -/
theorem IsAmbientCRCQPoint.isAbadiePoint
    {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E}
    (hC : IsAmbientCRCQPoint h g x) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hg : ∀ j, ContDiff ℝ 2 (g j)) :
    IsAbadiePoint h (fun i => fderiv ℝ (h i)) g (fun j => fderiv ℝ (g j)) x := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  refine (isAbadiePoint_iff_linearizationCone_subset hC.1
    (fun i => ((hh i).differentiable (by decide) x).hasFDerivAt)
    (fun j => ((hg j).differentiable (by decide) x).hasFDerivAt)).mpr ?_
  intro d hd
  obtain ⟨heq, hineq⟩ := mem_linearizationCone_iff.mp hd
  let c : ι ⊕ κ → E → ℝ := Sum.elim h g
  let J := Finset.univ.filter (fun j : ι ⊕ κ => match j with
    | .inl _ => True
    | .inr i => i ∈ activeSet g x ∧ fderiv ℝ (g i) x d = 0)
  have hJ (j : ι ⊕ κ) (hj : j ∈ J) (i : κ) (he : j = Sum.inr i) :
      i ∈ activeSet g x := by
    subst j
    exact ((Finset.mem_filter.mp hj).2).1
  have hJd (j : ι ⊕ κ) (hj : j ∈ J) : fderiv ℝ (c j) x d = 0 := by
    rcases j with i | i
    · exact heq i
    · exact ((Finset.mem_filter.mp hj).2).2
  have hr := hC.2.mono fun y hy => hy J hJ
  obtain ⟨γ, hγ₀, hγC, hγD, hlevel⟩ :=
    exists_constraint_fiber_curve_of_constantRank
      (I := (J : Set (ι ⊕ κ))) (g := c) (fun j => Sum.rec hh hg j) hr hJd
  have hγT : Tendsto γ (𝓝 0) (𝓝 x) := by
    simpa only [hγ₀] using hγC.continuousAt.tendsto
  have hγT' : Tendsto γ (𝓝[>] 0) (𝓝 x) := hγT.mono_left nhdsWithin_le_nhds
  have hγEq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, h i (γ t) = 0 := by
    filter_upwards [hlevel.filter_mono nhdsWithin_le_nhds] with t ht
    intro i
    have hj : (Sum.inl i : ι ⊕ κ) ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
    exact (ht (.inl i) hj).trans ((mem_feasible.mp hC.1).1 i)
  have hγIn : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, g i (γ t) ≤ 0 := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ activeSet g x
    · by_cases hdi : fderiv ℝ (g i) x d = 0
      · have hj : (Sum.inr i : ι ⊕ κ) ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hdi⟩
        exact (hlevel.filter_mono nhdsWithin_le_nhds).mono fun t ht =>
          le_of_eq ((ht (.inr i) hj).trans (mem_activeSet.mp hi))
      · have hn : fderiv ℝ (g i) x d < 0 := lt_of_le_of_ne (hineq i hi) hdi
        have hder : HasDerivAt (fun t => g i (γ t)) (fderiv ℝ (g i) x d) 0 := by
          have hh' : HasFDerivAt (g i) (fderiv ℝ (g i) x) (γ 0) := by
            rw [hγ₀]
            exact ((hg i).differentiable (by decide) x).hasFDerivAt
          exact hh'.comp_hasDerivAt 0 hγD
        exact (Descent.eventually_lt_add_mul_of_hasDerivAt_lt hder hn).mono fun t ht =>
          ht.le.trans (by rw [hγ₀, mem_activeSet.mp hi, zero_mul, add_zero])
    · have hn : g i x < 0 := lt_of_le_of_ne ((mem_feasible.mp hC.1).2 i) hi
      exact ((hg i).continuous.continuousAt.tendsto.comp hγT').eventually_le_const hn
  have hγFeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ feasible h g :=
    (hγEq.and hγIn).mono fun t ht => mem_feasible.mpr ht
  let τ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hτ (k : ℕ) : 0 < τ k := by dsimp [τ]; positivity
  have hτ₀ : Tendsto τ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hτ⟩
  have htd : Tendsto (fun k => γ (τ k) - x) atTop (𝓝 0) := by
    change Tendsto (fun k => (γ ∘ τ) k - x) atTop (𝓝 0)
    simpa only [sub_self] using (hγT'.comp hτ₀).sub (tendsto_const_nhds (x := x))
  have hvel : Tendsto (fun k => (τ k)⁻¹ • (γ (τ k) - x)) atTop (𝓝 d) := by
    change Tendsto ((fun t => t⁻¹ • (γ t - x)) ∘ τ) atTop (𝓝 d)
    simpa only [hγ₀, zero_add] using hγD.tendsto_slope_zero_right.comp hτ₀
  exact mem_tangentConeAt_of_seq atTop
    (fun k => (⟨(τ k)⁻¹, inv_nonneg.mpr (hτ k).le⟩ : ℝ≥0)) (fun k => γ (τ k) - x) htd
    ((hτ₀.eventually hγFeas).mono fun k hk => by convert hk using 1; abel) hvel


omit [Finite ι] in
/-- Ambient CRCQ persists at nearby feasible points. -/
theorem IsAmbientCRCQPoint.eventually
    {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E}
    (hC : IsAmbientCRCQPoint h g x) (hg : ∀ j, ContinuousAt (g j) x) :
    ∀ᶠ y in 𝓝 x, y ∈ feasible h g → IsAmbientCRCQPoint h g y := by
  classical
  let _ := Fintype.ofFinite κ
  let P (y : E) (J : Finset (ι ⊕ κ)) :=
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun j : J => gradient (Sum.elim h g j) y))
  let D := {y | ∀ J : Finset (ι ⊕ κ),
    (∀ j ∈ J, ∀ k, j = Sum.inr k → k ∈ activeSet g x) → P y J = P x J}
  have hD : D ∈ 𝓝 x := hC.2
  have hact : ∀ᶠ y in 𝓝 x, activeSet g y ⊆ activeSet g x := by
    change ∀ᶠ y in 𝓝 x, ∀ i, g i y = 0 → g i x = 0
    rw [eventually_all]
    intro i
    by_cases hi : g i x = 0
    · exact Eventually.of_forall fun _ _ => hi
    · exact ((hg i).eventually_ne hi).mono fun y hy hy' => (hy hy').elim
  filter_upwards [interior_mem_nhds.mpr hD, hact] with y hy hactive
  intro hfeas
  refine ⟨hfeas, ?_⟩
  filter_upwards [isOpen_interior.mem_nhds hy] with z hz
  intro J hJ
  have hJ' : ∀ j ∈ J, ∀ k, j = Sum.inr k → k ∈ activeSet g x :=
    fun j hj k he => hactive (hJ j hj k he)
  exact (interior_subset hz J hJ').trans (interior_subset hy J hJ').symm

end Constrained
