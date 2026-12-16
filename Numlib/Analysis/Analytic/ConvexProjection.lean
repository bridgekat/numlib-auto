/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Numlib.Analysis.Analytic.LocalSemianalyticGraphs
import Numlib.Analysis.Analytic.SubanalyticGraphOperations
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
private theorem analyticOnNhd_gradient [CompleteSpace E] {f : E → ℝ} {V : Set E}
    (hV : IsOpen V) (hf : AnalyticOnNhd ℝ f V) : AnalyticOnNhd ℝ (gradient f) V := by
  let R : StrongDual ℝ E →L[ℝ] E :=
    { toFun := (InnerProductSpace.toDual ℝ E).symm
      map_add' := map_add _
      map_smul' := by
        intro r l
        simp
      cont := (InnerProductSpace.toDual ℝ E).symm.continuous }
  change AnalyticOnNhd ℝ (R ∘ fderiv ℝ f) V
  exact (R.analyticOnNhd univ).comp (hf.fderiv_of_isOpen hV) (mapsTo_univ _ _)

private def ProjectionConditions [CompleteSpace E] (g : ι → E → ℝ)
    (z p : E) (l : ι → ℝ) : Prop :=
  (∀ i, g i p ≤ 0 ∧ 0 ≤ l i ∧ l i * g i p = 0) ∧
    ∑ i, l i • gradient (g i) p = z - p

omit [FiniteDimensional ℝ E] in
private theorem isSemianalytic_projectionConditions [CompleteSpace E] {g : ι → E → ℝ}
    {V : Set E} (hV : IsOpen V) (hg : ∀ i, AnalyticOnNhd ℝ (g i) V)
    {T : Set ((E × E) × (ι → ℝ))} (hT : IsClosed T) (hs : IsSemianalytic T)
    (hPVT : MapsTo (fun q => q.1.2) T V) :
    IsSemianalytic (T ∩ {q | ProjectionConditions g q.1.1 q.1.2 q.2}) := by
  let X := (E × E) × (ι → ℝ)
  let P (q : X) := q.1.2
  let Z (q : X) := q.1.1
  let L (i : ι) (q : X) := q.2 i
  let Q (i : ι) (q : X) := g i (P q)
  have hP : AnalyticOnNhd ℝ P T :=
    (analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _)).mono (subset_univ _)
  have hZ : AnalyticOnNhd ℝ Z T :=
    (analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)).mono (subset_univ _)
  have hL (i : ι) : AnalyticOnNhd ℝ (L i) T :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).analyticOnNhd univ).comp
      (analyticOnNhd_snd.mono (subset_univ _)) (mapsTo_univ _ _)
  have hQ (i : ι) : AnalyticOnNhd ℝ (Q i) T := (hg i).comp hP hPVT
  have hann (i : ι) :
      IsSemianalytic (T ∩ {q : X | Q i q ≤ 0 ∧ 0 ≤ L i q ∧ L i q * Q i q = 0}) := by
    have h₁ := isSemianalytic_closed_inter_setOf_le hT hs (hQ i)
      (analyticOnNhd_const (v := (0 : ℝ)))
    have h₂ := isSemianalytic_closed_inter_setOf_le hT hs
      (analyticOnNhd_const (v := (0 : ℝ))) (hL i)
    have h₃ := isSemianalytic_closed_inter_setOf_eq hT hs ((hL i).mul (hQ i))
      (analyticOnNhd_const (v := (0 : ℝ)))
    convert h₁.inter (h₂.inter h₃) using 1
    ext q
    constructor
    · rintro ⟨hq, h₁, h₂, h₃⟩
      exact ⟨⟨hq, h₁⟩, ⟨hq, h₂⟩, hq, h₃⟩
    · rintro ⟨⟨hq, h₁⟩, ⟨_, h₂⟩, _, h₃⟩
      exact ⟨hq, h₁, h₂, h₃⟩
  let D (q : X) := (∑ i, L i q • gradient (g i) (P q)) - (Z q - P q)
  have hD : AnalyticOnNhd ℝ D T :=
    (Finset.analyticOnNhd_fun_sum Finset.univ fun i _ ↦ (hL i).smul
      ((analyticOnNhd_gradient hV (hg i)).comp hP hPVT)).sub (hZ.sub hP)
  have heq := isSemianalytic_closed_inter_setOf_eq hT hs
    (analyticOnNhd_norm_sq.comp hD (mapsTo_univ _ _)) (analyticOnNhd_const (v := (0 : ℝ)))
  convert (IsSemianalytic.iInter_finite hann).inter heq using 1
  ext q
  simp only [ProjectionConditions, Q, L, P, Z, D, mem_inter_iff, mem_iInter, mem_ofPred_eq,
    Function.comp_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨hq, hc, hstat⟩
    exact ⟨fun i ↦ ⟨hq, hc i⟩, hq, hstat⟩
  · rintro ⟨hc, hq, hstat⟩
    exact ⟨hq, fun i ↦ (hc i).2, hstat⟩

omit [FiniteDimensional ℝ E] in
private theorem projectionConditions_bestApprox [CompleteSpace E] {g : ι → E → ℝ}
    {V : Set E} (hg : ∀ i p, p ∈ V → DifferentiableAt ℝ (g i) p)
    (hcv : ∀ i, ConvexOn ℝ V (g i)) (hKV : inequalityFeasible g ⊆ V)
    (hne : (inequalityFeasible g).Nonempty) (hcl : IsClosed (inequalityFeasible g))
    (hc : Convex ℝ (inequalityFeasible g))
    {z p : E} {l : ι → ℝ} (h : ProjectionConditions g z p l) :
    bestApprox (inequalityFeasible g) z = p := by
  apply (bestApprox_eq_iff hne hcl hc).2
  have hp : p ∈ inequalityFeasible g := fun i ↦ (h.1 i).1
  refine ⟨hp, fun w hw ↦ ?_⟩
  rw [← h.2, sum_inner]
  apply Finset.sum_nonpos
  intro i _
  have hi := LinearizedGap.affine_le_of_convexOn (hcv i) (hKV hp) (hKV hw)
    (hg i p (hKV hp)).hasFDerivAt
  have hi' := mul_le_mul_of_nonneg_left hi (h.1 i).2.1
  rw [mul_add, (h.1 i).2.2, zero_add] at hi'
  rw [real_inner_smul_left, inner_gradient_left]
  exact hi'.trans (mul_nonpos_of_nonneg_of_nonpos (h.1 i).2.1 (hw i))

omit [FiniteDimensional ℝ E] in
private theorem projectionConditions_mul_le [CompleteSpace E] {g : ι → E → ℝ}
    {V : Set E} (hg : ∀ i p, p ∈ V → DifferentiableAt ℝ (g i) p)
    (hcv : ∀ i, ConvexOn ℝ V (g i)) {w z p : E}
    (hp : p ∈ V) (hw : w ∈ V) {l : ι → ℝ} (h : ProjectionConditions g z p l)
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ i, δ ≤ -g i w) (i : ι) :
    δ * l i ≤ ‖z - p‖ * ‖w - p‖ := by
  classical
  have hin (j : ι) : l j * fderiv ℝ (g j) p (w - p) ≤ -(δ * l j) := by
    have hi := LinearizedGap.affine_le_of_convexOn (hcv j) hp hw
      (hg j p hp).hasFDerivAt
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
/-- Convexity and analyticity on an open neighborhood of a closed feasible
set suffice for the projector graph to be subanalytic under Slater. -/
theorem isSubanalytic_graph_bestApprox_of_analytic_inequalities_on [Finite ι] {g : ι → E → ℝ}
    {V : Set E} (hV : IsOpen V) (hg : ∀ i, AnalyticOnNhd ℝ (g i) V)
    (hcv : ∀ i, ConvexOn ℝ V (g i)) (hKV : inequalityFeasible g ⊆ V)
    (hcl : IsClosed (inequalityFeasible g))
    {w : E} (hw : ∀ i, g i w < 0) :
    IsSubanalytic (range (fun z ↦ (z, bestApprox (inequalityFeasible g) z))) := by
  classical
  let := FiniteDimensional.completeSpace ℝ E
  let := Fintype.ofFinite ι
  let K := inequalityFeasible g
  have hD (i : ι) (x : E) (hx : x ∈ V) : DifferentiableAt ℝ (g i) x :=
    (hg i x hx).differentiableAt
  have hc : Convex ℝ K := by
    intro x hx y hy a b ha hb hab i
    have h := (hcv i).2 (hKV hx) (hKV hy) ha hb hab
    exact h.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy i)))
  have hwK : w ∈ K := fun i ↦ (hw i).le
  have hn : K.Nonempty := ⟨w, hwK⟩
  have hG : range (fun z ↦ (z, bestApprox K z)) = {(x, y) : E × E | bestApprox K x = y} := by
    ext p
    exact ⟨fun ⟨z, hz⟩ => by rw [← hz]; rfl, fun hp => ⟨p.1, Prod.ext rfl hp⟩⟩
  have hGcl : IsClosed (range (fun z ↦ (z, bestApprox K z))) := by
    rw [hG]
    exact isClosed_eq ((lipschitzWith_bestApprox hn hcl hc).continuous.comp continuous_fst)
      continuous_snd
  have hpositive : ∀ y ∈ range (fun i ↦ -g i w), 0 < y := by
    rintro _ ⟨i, rfl⟩
    exact neg_pos.mpr (hw i)
  obtain ⟨δ, hδ, hmargin⟩ := (Set.finite_range (fun i ↦ -g i w)).isCompact.exists_forall_le'
    continuousOn_id hpositive
  apply hGcl.isSubanalytic_iff.mpr
  intro q hq
  have hqV : q.2 ∈ V := by
    obtain ⟨z, hz⟩ := hq
    rw [← hz]
    exact hKV (bestApprox_mem hn hcl hc z)
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV _ hqV
  let U := ball q.1 (r / 2) ×ˢ ball q.2 (r / 2)
  let T := closedBall q.1 (r / 2) ×ˢ closedBall q.2 (r / 2)
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hqU : q ∈ U := ⟨mem_ball_self (half_pos hr), mem_ball_self (half_pos hr)⟩
  have hUT : U ⊆ T := prod_mono ball_subset_closedBall ball_subset_closedBall
  have hTs : IsSemianalytic T :=
    (isSemianalytic_closedBall _ _).prod (isSemianalytic_closedBall _ _)
  have hTb : IsBounded T := isBounded_closedBall.prod isBounded_closedBall
  have hTcl : IsClosed T := isClosed_closedBall.prod isClosed_closedBall
  have hTV : MapsTo Prod.snd T V :=
    fun _ hp ↦ hrV (closedBall_subset_ball (half_lt_self hr) hp.2)
  obtain ⟨R₀, hR₀⟩ := hTb.exists_norm_le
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
  let A := (T ×ˢ M) ∩ {z : (E × E) × (ι → ℝ) | ProjectionConditions g z.1.1 z.1.2 z.2}
  have hMcl : IsClosed M := by
    apply isClosed_iInter
    intro i
    exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  have hAs : IsSemianalytic A := isSemianalytic_projectionConditions hV hg
    (hTcl.prod hMcl) (hTs.prod hM) (fun _ hk => hTV hk.1)
  have hAb : IsBounded A := (hTb.prod hMb).subset inter_subset_left
  have hproj := hAs.isSubanalytic.image_fst_of_isCompact_closure hAb.isCompact_closure
  apply (hproj q).congr_on_open hU hqU
  ext p
  constructor
  · rintro ⟨⟨z, rfl⟩, hpU⟩
    have hFeas : bestApprox K z ∈ K := bestApprox_mem hn hcl hc z
    obtain ⟨l, hl₀, hlactive, hstat⟩ :=
      hasProjectionMultiplier_of_exists_strictlyFeasible_on hD hcv hKV hcl hc ⟨w, hw⟩ z
    have hP : ProjectionConditions g z (bestApprox K z) l := by
      refine ⟨fun i ↦ ⟨hFeas i, hl₀ i, ?_⟩, hstat⟩
      by_cases hi : i ∈ activeSet g (bestApprox K z)
      · rw [mem_activeSet.mp hi, mul_zero]
      · rw [hlactive i hi, zero_mul]
    have hbound (i : ι) : l i ≤ C := by
      apply (le_div_iff₀ hδ).2
      rw [mul_comm (l i) δ]
      have hpair : max ‖z‖ ‖bestApprox K z‖ ≤ R := (hR₀ _ (hUT hpU)).trans (le_max_left _ _)
      have hleft := (max_le_iff.mp hpair).1
      have hright := (max_le_iff.mp hpair).2
      exact (projectionConditions_mul_le hD hcv (hKV hFeas) (hKV hwK) hP hδ
        (fun j ↦ hmargin _ (mem_range_self j)) i).trans
          (mul_le_mul (by linarith only [norm_sub_le z (bestApprox K z), hleft, hright])
            ((norm_sub_le w (bestApprox K z)).trans (add_le_add_right hright _))
            (norm_nonneg _) (mul_nonneg zero_le_two hR))
    have hlM : l ∈ M := mem_iInter.mpr fun i ↦ ⟨hl₀ i, hbound i⟩
    exact ⟨⟨((z, bestApprox K z), l), ⟨⟨hUT hpU, hlM⟩, hP⟩, rfl⟩, hpU⟩
  · rintro ⟨⟨⟨⟨z, y⟩, l⟩, ⟨⟨_, _⟩, hk⟩, rfl⟩, hU'⟩
    have he := projectionConditions_bestApprox hD hcv hKV hn hcl hc hk
    exact ⟨⟨z, Prod.ext rfl he⟩, hU'⟩

omit [Fintype ι] in
/-- The projector of finitely many convex analytic inequalities has a
subanalytic graph if the system has a strictly feasible point. The graph
has a bounded semianalytic KKT witness near each point. -/
theorem isSubanalytic_graph_bestApprox_of_analytic_inequalities [Finite ι] {g : ι → E → ℝ}
    (hg : ∀ i, AnalyticOnNhd ℝ (g i) univ) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    {w : E} (hw : ∀ i, g i w < 0) :
    IsSubanalytic (range (fun z ↦ (z, bestApprox (inequalityFeasible g) z))) := by
  have hK : inequalityFeasible g = ⋂ i, {p | g i p ≤ 0} := by
    ext p
    simp [inequalityFeasible]
  have hcl : IsClosed (inequalityFeasible g) := hK ▸
    isClosed_iInter fun i ↦ isClosed_le (continuousOn_univ.mp (hg i).continuousOn) continuous_const
  exact isSubanalytic_graph_bestApprox_of_analytic_inequalities_on isOpen_univ hg hcv
    (subset_univ _) hcl hw

end RealAnalyticGeometry
