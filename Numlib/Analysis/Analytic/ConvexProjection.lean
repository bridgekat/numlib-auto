/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Numlib.Analysis.Analytic.LocalSemianalyticGraphs
import Numlib.Analysis.Analytic.SubanalyticClosure
import Numlib.Analysis.InnerProductSpace.Projection.MFCQMultipliers

/-!
# Projectors onto convex sets given by analytic inequalities
-/

open Bornology Constrained InnerProductSpace Metric Set Topology
open scoped Gradient

namespace RealAnalyticGeometry

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

omit [FiniteDimensional ℝ E] in
private theorem analyticOnNhd_gradient [CompleteSpace E] {f : E → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) : AnalyticOnNhd ℝ (gradient f) univ := by
  let R : StrongDual ℝ E →L[ℝ] E :=
    { toFun := (InnerProductSpace.toDual ℝ E).symm
      map_add' := map_add _
      map_smul' := by
        intro r l
        simp
      cont := (InnerProductSpace.toDual ℝ E).symm.continuous }
  change AnalyticOnNhd ℝ (R ∘ fderiv ℝ f) univ
  exact (R.analyticOnNhd univ).comp (hf.fderiv_of_isOpen isOpen_univ) (mapsTo_univ _ _)

private def ProjectionConditions [CompleteSpace E] (g : ι → E → ℝ)
    (z p : E) (l : ι → ℝ) : Prop :=
  (∀ i, g i p ≤ 0 ∧ 0 ≤ l i ∧ l i * g i p = 0) ∧
    ∑ i, l i • gradient (g i) p = z - p

omit [FiniteDimensional ℝ E] in
private theorem isSemianalytic_projectionConditions [CompleteSpace E] {g : ι → E → ℝ}
    (hg : ∀ i, AnalyticOnNhd ℝ (g i) univ) :
    IsSemianalytic {q : (E × E) × (ι → ℝ) | ProjectionConditions g q.1.1 q.1.2 q.2} := by
  let X := (E × E) × (ι → ℝ)
  let P (q : X) := q.1.2
  let Z (q : X) := q.1.1
  let L (i : ι) (q : X) := q.2 i
  let Q (i : ι) (q : X) := g i (P q)
  have hP : AnalyticOnNhd ℝ P univ := analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _)
  have hZ : AnalyticOnNhd ℝ Z univ := analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)
  have hL (i : ι) : AnalyticOnNhd ℝ (L i) univ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).analyticOnNhd univ).comp
      analyticOnNhd_snd (mapsTo_univ _ _)
  have hQ (i : ι) : AnalyticOnNhd ℝ (Q i) univ := (hg i).comp hP (mapsTo_univ _ _)
  have hann (i : ι) : IsSemianalytic {q : X | Q i q ≤ 0 ∧ 0 ≤ L i q ∧ L i q * Q i q = 0} :=
    (isSemianalytic_setOf_le (hQ i) analyticOnNhd_const).inter
      ((isSemianalytic_setOf_le analyticOnNhd_const (hL i)).inter
        (isSemianalytic_setOf_eq ((hL i).mul (hQ i)) analyticOnNhd_const))
  let D (q : X) := (∑ i, L i q • gradient (g i) (P q)) - (Z q - P q)
  have hD : AnalyticOnNhd ℝ D univ :=
    (Finset.analyticOnNhd_fun_sum Finset.univ fun i _ ↦ (hL i).smul
      ((analyticOnNhd_gradient (hg i)).comp hP (mapsTo_univ _ _))).sub (hZ.sub hP)
  have heq := isSemianalytic_setOf_eq
    (analyticOnNhd_norm_sq.comp hD (mapsTo_univ _ _)) (analyticOnNhd_const (v := (0 : ℝ)))
  convert (IsSemianalytic.iInter_finite hann).inter heq using 1
  ext q
  simp only [ProjectionConditions, Q, L, P, Z, D, mem_inter_iff, mem_iInter, mem_ofPred_eq,
    Function.comp_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem projectionConditions_bestApprox [CompleteSpace E] {g : ι → E → ℝ}
    (hg : ∀ i, Differentiable ℝ (g i)) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hne : (inequalityFeasible g).Nonempty) (hcl : IsClosed (inequalityFeasible g))
    (hc : Convex ℝ (inequalityFeasible g))
    {z p : E} {l : ι → ℝ} (h : ProjectionConditions g z p l) :
    bestApprox (inequalityFeasible g) z = p := by
  apply (bestApprox_eq_iff hne hcl hc).2
  refine ⟨fun i ↦ (h.1 i).1, fun w hw ↦ ?_⟩
  rw [← h.2, sum_inner]
  apply Finset.sum_nonpos
  intro i _
  have hi := LinearizedGap.affine_le_of_convexOn (hcv i) (mem_univ p) (mem_univ w)
    ((hg i) p).hasFDerivAt
  have hi' := mul_le_mul_of_nonneg_left hi (h.1 i).2.1
  rw [mul_add, (h.1 i).2.2, zero_add] at hi'
  rw [real_inner_smul_left, inner_gradient_left]
  exact hi'.trans (mul_nonpos_of_nonneg_of_nonpos (h.1 i).2.1 (hw i))

omit [FiniteDimensional ℝ E] in
private theorem projectionConditions_mul_le [CompleteSpace E] {g : ι → E → ℝ}
    (hg : ∀ i, Differentiable ℝ (g i)) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    {w z p : E} {l : ι → ℝ} (h : ProjectionConditions g z p l)
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ i, δ ≤ -g i w) (i : ι) :
    δ * l i ≤ ‖z - p‖ * ‖w - p‖ := by
  classical
  have hin (j : ι) : l j * fderiv ℝ (g j) p (w - p) ≤ -(δ * l j) := by
    have hi := LinearizedGap.affine_le_of_convexOn (hcv j) (mem_univ p) (mem_univ w)
      ((hg j) p).hasFDerivAt
    have hi' := mul_le_mul_of_nonneg_left hi (h.1 j).2.1
    rw [mul_add, (h.1 j).2.2, zero_add] at hi'
    have hbound := mul_le_mul_of_nonneg_left (neg_le_neg_iff.mpr (hm j)) (h.1 j).2.1
    exact hi'.trans (by simpa only [mul_neg, neg_neg, mul_comm (l j) δ] using hbound)
  have hsum : inner ℝ (z - p) (w - p) ≤ -(δ * ∑ j, l j) := by
    rw [← h.2, sum_inner, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa only [real_inner_smul_left, inner_gradient_left] using hin j
  have hiSum : l i ≤ ∑ j, l j := Finset.single_le_sum
    (fun j _ ↦ (h.1 j).2.1) (Finset.mem_univ i)
  calc
    δ * l i ≤ δ * ∑ j, l j := mul_le_mul_of_nonneg_left hiSum hδ.le
    _ ≤ -inner ℝ (z - p) (w - p) := by linarith only [hsum]
    _ ≤ ‖z - p‖ * ‖w - p‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)

omit [Fintype ι] in
/-- The projector of finitely many convex analytic inequalities has a
subanalytic graph if the system has a strictly feasible point. The graph
has a bounded semianalytic KKT witness near each point. -/
theorem isSubanalytic_graph_bestApprox_of_analytic_inequalities [Finite ι] {g : ι → E → ℝ}
    (hg : ∀ i, AnalyticOnNhd ℝ (g i) univ) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    {w : E} (hw : ∀ i, g i w < 0) :
    IsSubanalytic (range (fun z ↦ (z, bestApprox (inequalityFeasible g) z))) := by
  classical
  let := FiniteDimensional.complete ℝ E
  let := Fintype.ofFinite ι
  let K := inequalityFeasible g
  have hD (i : ι) : Differentiable ℝ (g i) := fun x ↦ (hg i x (mem_univ x)).differentiableAt
  have hK : K = ⋂ i, {p | g i p ≤ 0} := by ext p; simp [K, inequalityFeasible]
  have hcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun i ↦ isClosed_le (hD i).continuous continuous_const
  have hc : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun i ↦ by simpa using (hcv i).convex_le 0
  have hn : K.Nonempty := ⟨w, fun i ↦ (hw i).le⟩
  have hpositive : ∀ y ∈ range (fun i ↦ -g i w), 0 < y := by
    rintro _ ⟨i, rfl⟩
    exact neg_pos.mpr (hw i)
  obtain ⟨δ, hδ, hmargin⟩ := (Set.finite_range (fun i ↦ -g i w)).isCompact.exists_forall_le'
    continuousOn_id hpositive
  intro q
  obtain ⟨U, hU, hqU, -, hUb, hUs⟩ := exists_bounded_semianalytic_nhds_subset
    (isOpen_univ : IsOpen (univ : Set (E × E))) (mem_univ q)
  obtain ⟨R₀, hR₀⟩ := hUb.exists_norm_le
  let R := max R₀ 0
  let C := (2 * R * (‖w‖ + R)) / δ
  have hR : 0 ≤ R := le_max_right _ _
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (mul_nonneg zero_le_two hR)
    (add_nonneg (norm_nonneg _) hR)) hδ.le
  let M : Set (ι → ℝ) := ⋂ i, {l | 0 ≤ l i ∧ l i ≤ C}
  have hM : IsSemianalytic M := by
    apply IsSemianalytic.iInter_finite
    intro i
    have he := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).analyticOnNhd univ
    exact (isSemianalytic_setOf_le analyticOnNhd_const he).inter
      (isSemianalytic_setOf_le he analyticOnNhd_const)
  have hMb : IsBounded M := by
    apply (isBounded_closedBall (x := (0 : ι → ℝ)) (r := C)).subset
    intro l hl
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC]
    intro i
    have hi := mem_iInter.mp hl i
    simpa only [Real.norm_eq_abs, abs_of_nonneg hi.1] using hi.2
  let A := (U ×ˢ M) ∩ {z : (E × E) × (ι → ℝ) | ProjectionConditions g z.1.1 z.1.2 z.2}
  have hAs : IsSemianalytic A := (hUs.prod hM).inter (isSemianalytic_projectionConditions hg)
  have hAb : IsBounded A := (hUb.prod hMb).subset inter_subset_left
  have hproj := hAs.isSubanalytic.image_fst_of_isCompact_closure hAb.isCompact_closure
  apply (hproj q).congr_on_open hU hqU
  ext p
  constructor
  · rintro ⟨⟨z, rfl⟩, hpU⟩
    have hFeas : bestApprox K z ∈ K := bestApprox_mem hn hcl hc z
    obtain ⟨l, hl₀, hlactive, hstat⟩ :=
      hasProjectionMultiplier_of_exists_strictlyFeasible hD hcv ⟨w, hw⟩ z
    have hP : ProjectionConditions g z (bestApprox K z) l := by
      refine ⟨fun i ↦ ⟨hFeas i, hl₀ i, ?_⟩, hstat⟩
      by_cases hi : i ∈ activeSet g (bestApprox K z)
      · rw [mem_activeSet.mp hi, mul_zero]
      · rw [hlactive i hi, zero_mul]
    have hbound (i : ι) : l i ≤ C := by
      apply (le_div_iff₀ hδ).2
      rw [mul_comm (l i) δ]
      have hpair : max ‖z‖ ‖bestApprox K z‖ ≤ R := (hR₀ _ hpU).trans (le_max_left _ _)
      have hleft := (max_le_iff.mp hpair).1
      have hright := (max_le_iff.mp hpair).2
      exact (projectionConditions_mul_le hD hcv hP hδ
        (fun j ↦ hmargin _ (mem_range_self j)) i).trans
          (mul_le_mul (by linarith only [norm_sub_le z (bestApprox K z), hleft, hright])
            ((norm_sub_le w (bestApprox K z)).trans (add_le_add_right hright _))
            (norm_nonneg _) (mul_nonneg zero_le_two hR))
    have hlM : l ∈ M := mem_iInter.mpr fun i ↦ ⟨hl₀ i, hbound i⟩
    exact ⟨⟨((z, bestApprox K z), l), ⟨⟨hpU, hlM⟩, hP⟩, rfl⟩, hpU⟩
  · rintro ⟨⟨⟨⟨z, y⟩, l⟩, ⟨⟨hU', _⟩, hk⟩, rfl⟩, _⟩
    have he := projectionConditions_bestApprox hD hcv hn hcl hc hk
    exact ⟨⟨z, Prod.ext rfl he⟩, hU'⟩

end RealAnalyticGeometry
