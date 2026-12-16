/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Projection
import Numlib.Analysis.Variational.Inequality.CriticalCone
import Numlib.Optimization.Optimality.ClarkeMax

/-!
# Metric regularity for finite convex inequalities

A global distance bound for the maximum residual is equivalent to a
uniform support estimate along projected unit normals. It also gives
the normal cone formula in terms of active constraint subgradients.
-/

open Filter Metric Optimization Set
open scoped InnerProductSpace NNReal Topology

namespace ConvexAnalysis

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

/-- The feasible set of finitely many inequalities. -/
def convexConstraintSet (g : ι → E → ℝ) : Set E := {x | ∀ i, g i x ≤ 0}

private def augmentedConstraints (g : ι → E → ℝ) : Option ι → E → ℝ :=
  fun i ↦ i.elim (fun _ ↦ 0) g

/-- Maximum of zero and the values of the finite constraint family. -/
noncomputable def maxConstraintResidual (g : ι → E → ℝ) (x : E) : ℝ :=
  finitePointwiseMax (augmentedConstraints g) x

/-- Union of the subgradient sets of the active constraints. -/
def activeConstraintSubgradients (g : ι → E → ℝ) (x : E) : Set E :=
  ⋃ i : {i // g i x = 0}, clarkeSubgradient (g i) x

/-- The convex Abadie condition is equality of the normal cone with
the conical hull of the active subgradients. -/
def HasConvexAbadieCQ (g : ι → E → ℝ) (x : E) : Prop :=
  normalCone (innerₗ E) (convexConstraintSet g) x =
    (PointedCone.hull ℝ (activeConstraintSubgradients g x) : Set E)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem augmented_le_residual (g : ι → E → ℝ) (x : E) (i : Option ι) :
    augmentedConstraints g i x ≤ maxConstraintResidual g x :=
  Finset.le_sup' (fun j ↦ augmentedConstraints g j x) (Finset.mem_univ i)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem residual_le_iff (g : ι → E → ℝ) (x : E) {r : ℝ} :
    maxConstraintResidual g x ≤ r ↔ ∀ i : Option ι, augmentedConstraints g i x ≤ r :=
  ⟨fun h i ↦ (augmented_le_residual g x i).trans h,
    fun h ↦ Finset.sup'_le Finset.univ_nonempty _ (fun i _ ↦ h i)⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem residual_nonneg (g : ι → E → ℝ) (x : E) :
    0 ≤ maxConstraintResidual g x := augmented_le_residual g x none

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem residual_zero {g : ι → E → ℝ} {x : E} (hx : x ∈ convexConstraintSet g) :
    maxConstraintResidual g x = 0 := le_antisymm
      ((residual_le_iff g x).mpr (fun i ↦ by
        cases i
        · exact le_rfl
        · exact hx _)) (residual_nonneg g x)

private theorem continuous_of_convex_constraint {g : E → ℝ} (hg : ConvexOn ℝ univ g) :
    Continuous g := continuousOn_univ.mp (hg.locallyLipschitzOn isOpen_univ).continuousOn

omit [Fintype ι] in
/-- A finite system of convex inequalities has a closed feasible set. -/
theorem isClosed_convexConstraintSet {g : ι → E → ℝ} (hg : ∀ i, ConvexOn ℝ univ (g i)) :
    IsClosed (convexConstraintSet g) := by
  rw [show convexConstraintSet g = ⋂ i, {x | g i x ≤ 0} by ext x; simp [convexConstraintSet]]
  exact isClosed_iInter fun i ↦
    isClosed_le (continuous_of_convex_constraint (hg i)) continuous_const

omit [FiniteDimensional ℝ E] [Fintype ι] in
/-- An intersection of convex constraint sublevels is convex. -/
theorem convex_convexConstraintSet {g : ι → E → ℝ} (hg : ∀ i, ConvexOn ℝ univ (g i)) :
    Convex ℝ (convexConstraintSet g) := by
  rw [show convexConstraintSet g = ⋂ i, {x | g i x ≤ 0} by ext x; simp [convexConstraintSet]]
  exact convex_iInter fun i ↦ by simpa using (hg i).convex_le 0

omit [FiniteDimensional ℝ E] in
private theorem convex_maxConstraintResidual {g : ι → E → ℝ}
    (hg : ∀ i, ConvexOn ℝ univ (g i)) : ConvexOn ℝ univ (maxConstraintResidual g) := by
  have haug (i : Option ι) : ConvexOn ℝ univ (augmentedConstraints g i) :=
    by cases i
       · exact convexOn_const _ convex_univ
       · exact hg _
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ (residual_le_iff g _).mpr fun i ↦ ?_⟩
  exact ((haug i).2 hx hy ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left (augmented_le_residual g x i) ha)
      (mul_le_mul_of_nonneg_left (augmented_le_residual g y i) hb))

private theorem inner_le_sub_of_mem_clarkeSubgradient {f : E → ℝ} {x w : E}
    (hf : ConvexOn ℝ univ f) (hw : w ∈ clarkeSubgradient f x) (y : E) :
    inner ℝ (y - x) w ≤ f y - f x := by
  obtain ⟨L, U, hU, hLip⟩ := (hf.locallyLipschitzOn isOpen_univ) (mem_univ x)
  have h := clarkeSubgradient_subset_subdifferential hf (continuous_of_convex_constraint hf)
    (by simpa only [nhdsWithin_univ] using hU) hLip hw y
  have hle : f x + inner ℝ (y - x) w ≤ f y :=
    EReal.coe_le_coe_iff.mp (by simpa only [innerₗ_apply_apply, EReal.coe_add] using h)
  linarith only [hle]

private theorem zero_clarkeSubgradient_subset {a : E} :
    clarkeSubgradient (fun _ : E ↦ (0 : ℝ)) a ⊆ {0} := by
  intro v hv
  have h := inner_le_sub_of_mem_clarkeSubgradient (convexOn_const 0 convex_univ) hv (a + v)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq, sub_self] at h
  have he : ‖v‖ = 0 := by nlinarith only [h, norm_nonneg v]
  exact norm_eq_zero.mp he

private theorem residual_subgradient_subset {g : ι → E → ℝ} (hg : ∀ i, ConvexOn ℝ univ (g i))
    {x : E} (hx : x ∈ convexConstraintSet g) :
    clarkeSubgradient (maxConstraintResidual g) x ⊆
      convexHull ℝ (insert 0 (activeConstraintSubgradients g x)) := by
  have haug (i : Option ι) : ConvexOn ℝ univ (augmentedConstraints g i) :=
    by cases i
       · exact convexOn_const _ convex_univ
       · exact hg _
  have hLip (i : Option ι) :
      ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L (augmentedConstraints g i) U :=
    by simpa only [nhdsWithin_univ] using ((haug i).locallyLipschitzOn isOpen_univ) (mem_univ x)
  refine (clarkeSubgradient_finitePointwiseMax hLip).1.trans (convexHull_mono ?_)
  intro v hv
  obtain ⟨⟨i, hi⟩, hvi⟩ := mem_iUnion.mp hv
  cases i with
  | none => exact mem_insert_iff.mpr (Or.inl (zero_clarkeSubgradient_subset hvi))
  | some i =>
    exact mem_insert_of_mem 0 (mem_iUnion.mpr
      ⟨⟨i, hi.trans (residual_zero hx)⟩, hvi⟩)

private theorem unit_normal_subgradient_of_bound {g : ι → E → ℝ}
    (hg : ∀ i, ConvexOn ℝ univ (g i)) {x u : E} (hx : x ∈ convexConstraintSet g)
    (hu : u ∈ normalCone (innerₗ E) (convexConstraintSet g) x) (hu₁ : ‖u‖ = 1)
    {η : ℝ} (hη : 0 < η)
    (hb : ∀ y, infDist y (convexConstraintSet g) ≤ η * maxConstraintResidual g y) :
    η⁻¹ • u ∈ clarkeSubgradient (maxConstraintResidual g) x := by
  have hS := isClosed_convexConstraintSet hg
  have hmax := convex_maxConstraintResidual hg
  obtain ⟨L, U, hU, hLip⟩ := (hmax.locallyLipschitzOn isOpen_univ) (mem_univ x)
  have hsupport (y : E) : inner ℝ (y - x) (η⁻¹ • u) ≤ maxConstraintResidual g y := by
    obtain ⟨z, hz, hzy⟩ := hS.exists_infDist_eq_dist ⟨x, hx⟩ y
    have hn := (mem_normalCone.mp hu) z hz
    change inner ℝ (z - x) u ≤ 0 at hn
    have h₀ : inner ℝ (y - z) u ≤ dist y z := by
      simpa only [dist_eq_norm, hu₁, mul_one] using real_inner_le_norm (y - z) u
    have hh : inner ℝ (y - x) u ≤ η * maxConstraintResidual g y := by
      rw [show y - x = (y - z) + (z - x) by abel, inner_add_left]
      rw [← hzy] at h₀
      linarith only [hn, h₀, hb y]
    rw [inner_smul_right, ← div_eq_inv_mul]
    exact (div_le_iff₀ hη).mpr (by simpa only [mul_comm] using hh)
  intro d
  apply le_clarkeDerivative_of_eventually_base_quotient_ge
    (by simpa only [nhdsWithin_univ] using hU) hLip
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  have ht' : 0 < t := ht
  have h := hsupport (x + t • d)
  rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm (η⁻¹ • u) d] at h
  rw [residual_zero hx, sub_zero]
  exact (le_div_iff₀ ht').mpr (by simpa only [mul_comm] using h)

omit [Fintype ι] in
private theorem activeSubgradient_subset_normal {g : ι → E → ℝ}
    (hg : ∀ i, ConvexOn ℝ univ (g i)) {x : E} :
    activeConstraintSubgradients g x ⊆ normalCone (innerₗ E) (convexConstraintSet g) x := by
  intro v hv
  obtain ⟨⟨i, hi⟩, hvi⟩ := mem_iUnion.mp hv
  rw [mem_normalCone]
  intro y hy
  have h := inner_le_sub_of_mem_clarkeSubgradient (hg i) hvi y
  rw [hi, sub_zero] at h
  exact h.trans (hy i)

/-- A maximum-residual distance bound implies the convex Abadie condition
and a uniform support lower bound for unit normal vectors. -/
theorem normalCone_eq_hull_and_unit_support_of_metric_bound {g : ι → E → ℝ}
    (hg : ∀ i, ConvexOn ℝ univ (g i)) {η : ℝ} (hη : 0 < η)
    (hb : ∀ y, infDist y (convexConstraintSet g) ≤ η * maxConstraintResidual g y) :
    (∀ x ∈ convexConstraintSet g, HasConvexAbadieCQ g x) ∧
    ∀ x ∈ convexConstraintSet g,
      ∀ u ∈ normalCone (innerₗ E) (convexConstraintSet g) x, ‖u‖ = 1 →
        ∃ w ∈ activeConstraintSubgradients g x, η⁻¹ ≤ inner ℝ w u := by
  have hsub (x : E) (hx : x ∈ convexConstraintSet g) {u : E}
      (hu : u ∈ normalCone (innerₗ E) (convexConstraintSet g) x) (hu₁ : ‖u‖ = 1) :
      η⁻¹ • u ∈ convexHull ℝ (insert 0 (activeConstraintSubgradients g x)) :=
    residual_subgradient_subset hg hx (unit_normal_subgradient_of_bound hg hx hu hu₁ hη hb)
  refine ⟨fun x hx ↦ ?_, fun x hx u hu hu₁ ↦ ?_⟩
  · let C := PointedCone.hull ℝ (activeConstraintSubgradients g x)
    let N := polarPointedCone (innerₗ E) (posTangentConeAt (convexConstraintSet g) x)
    have hN : normalCone (innerₗ E) (convexConstraintSet g) x = (N : Set E) :=
      normalCone_eq_polarCone_posTangentConeAt (convex_convexConstraintSet hg) hx
    change normalCone (innerₗ E) (convexConstraintSet g) x = (C : Set E)
    rw [hN]
    refine subset_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
    · by_cases hv₀ : v = 0
      · subst v
        exact C.zero_mem
      · have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv₀
        let u := ‖v‖⁻¹ • v
        have hu : u ∈ normalCone (innerₗ E) (convexConstraintSet g) x :=
          hN.symm ▸ N.smul_mem (inv_nonneg.mpr hp.le) hv
        have hu₁ : ‖u‖ = 1 := by
          rw [show u = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
            inv_mul_cancel₀ hp.ne']
        have hz : η⁻¹ • u ∈ C := convexHull_min
          (insert_subset_iff.mpr ⟨C.zero_mem, PointedCone.subset_hull⟩) C.convex
          (hsub x hx hu hu₁)
        have hw := C.smul_mem (mul_nonneg hη.le hp.le) hz
        change (η * ‖v‖) • (η⁻¹ • (‖v‖⁻¹ • v)) ∈ C at hw
        rw [smul_smul, smul_smul,
          show η * ‖v‖ * η⁻¹ * ‖v‖⁻¹ = 1 by field_simp, one_smul] at hw
        exact hw
    · exact hN ▸ activeSubgradient_subset_normal hg
  · by_contra! hc
    have hs : insert 0 (activeConstraintSubgradients g x) ⊆
        {w : E | inner ℝ w u < η⁻¹} := by
      intro v hv
      rcases mem_insert_iff.mp hv with rfl | hv
      · rw [mem_ofPred_eq, inner_zero_left]
        exact inv_pos.mpr hη
      · exact hc v hv
    have hcv : Convex ℝ {w : E | inner ℝ w u < η⁻¹} :=
      (convex_Iio _).linear_preimage ((innerₗ E).flip u)
    have hn := convexHull_min hs hcv (hsub x hx hu hu₁)
    change inner ℝ (η⁻¹ • u) u < η⁻¹ at hn
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one] at hn
    exact (lt_irrefl _ hn)

/-- A uniform active-subgradient support bound for the projected unit
normals gives the global maximum-residual distance bound. -/
theorem metric_bound_of_normalCone_unit_support {g : ι → E → ℝ}
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hne : (convexConstraintSet g).Nonempty)
    {η : ℝ} (hη : 0 < η)
    (h : ∀ x ∈ convexConstraintSet g,
      ∀ u ∈ normalCone (innerₗ E) (convexConstraintSet g) x, ‖u‖ = 1 →
        ∃ w ∈ activeConstraintSubgradients g x, η⁻¹ ≤ inner ℝ w u) :
    ∀ y, infDist y (convexConstraintSet g) ≤ η * maxConstraintResidual g y := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let S := convexConstraintSet g
  have hS := isClosed_convexConstraintSet hg
  have hc := convex_convexConstraintSet hg
  intro y
  by_cases hy : y ∈ S
  · rw [infDist_zero_of_mem hy]
    exact mul_nonneg hη.le (residual_nonneg g y)
  · let x := bestApprox S y
    have hp := isBestApprox_bestApprox_of_isClosed hne hS hc y
    have hx : x ∈ S := hp.1
    have hv : y - x ∈ normalCone (innerₗ E) S x :=
      (bestApprox_eq_iff_sub_mem_normalCone hne hS hc hx).mp rfl
    have hv₀ : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he ↦ hy (he ▸ hx)))
    let u := ‖y - x‖⁻¹ • (y - x)
    have hU : u ∈ normalCone (innerₗ E) S x := by
      rw [mem_normalCone] at hv ⊢
      intro z hz
      change inner ℝ (z - x) (‖y - x‖⁻¹ • (y - x)) ≤ 0
      rw [inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hv₀.le) (hv z hz)
    have hu₁ : ‖u‖ = 1 := by
      rw [show u = ‖y - x‖⁻¹ • (y - x) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hv₀.le), inv_mul_cancel₀ hv₀.ne']
    obtain ⟨w, hw, hwu⟩ := h x hx u hU hu₁
    obtain ⟨⟨i, hi⟩, hwi⟩ := mem_iUnion.mp hw
    have hi' := inner_le_sub_of_mem_clarkeSubgradient (hg i) hwi y
    rw [hi, sub_zero, real_inner_comm] at hi'
    have hwu' : ‖y - x‖ / η ≤ inner ℝ w (y - x) := by
      change η⁻¹ ≤ inner ℝ w (‖y - x‖⁻¹ • (y - x)) at hwu
      rw [inner_smul_right, ← div_eq_inv_mul] at hwu
      simpa only [div_eq_mul_inv, mul_comm] using (le_div_iff₀ hv₀).mp hwu
    rw [← hp.norm_sub_eq_infDist]
    exact (div_le_iff₀ hη).mp (hwu'.trans (hi'.trans (augmented_le_residual g y (some i))))
      |> fun h ↦ by simpa only [mul_comm] using h

end ConvexAnalysis
