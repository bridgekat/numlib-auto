/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.ConvexProjection

/-!
# Euclidean projection for local convex analytic descriptions
-/

open Constrained Metric Set

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A local convex analytic inequality description with a strictly feasible
point gives subanalyticity of the actual projector graph at the reference
pair. The description and its analytic regularity are confined to an open ball. -/
theorem isSubanalyticAt_graph_bestApprox_of_local_analytic_inequalities
    {S : Set E} (hne : S.Nonempty) (hcl : IsClosed S) (hcv : Convex ℝ S)
    {z : E} {R : ℝ} {ι : Type*} [Finite ι] {g : ι → E → ℝ}
    (hg : ∀ i, AnalyticOnNhd ℝ (g i) (ball (bestApprox S z) R))
    (hcvg : ∀ i, ConvexOn ℝ (ball (bestApprox S z) R) (g i))
    (hdesc : ∀ y ∈ ball (bestApprox S z) R, y ∈ S ↔ ∀ i, g i y ≤ 0)
    (hslater : ∃ w ∈ ball (bestApprox S z) R, ∀ i, g i w < 0) :
    IsSubanalyticAt (range (fun x ↦ (x, bestApprox S x))) (z, bestApprox S z) := by
  let := FiniteDimensional.completeSpace ℝ E
  let p := bestApprox S z
  obtain ⟨w, hw, hstrict⟩ := hslater
  let r := (dist w p + R) / 2
  have hwr : dist w p < r := by
    change dist w p < R at hw
    dsimp [r]
    linarith
  have hrR : r < R := by
    change dist w p < R at hw
    dsimp [r]
    linarith
  have hr : 0 < r := dist_nonneg.trans_lt hwr
  let K := S ∩ closedBall p r
  have hKV : K ⊆ ball p R := inter_subset_right.trans (closedBall_subset_ball hrR)
  have hKcl : IsClosed K := hcl.inter isClosed_closedBall
  have hKcv : Convex ℝ K := hcv.inter (convex_closedBall p r)
  have hp : p ∈ K := ⟨bestApprox_mem hne hcl hcv _, mem_closedBall_self hr.le⟩
  let f : Option ι → E → ℝ
    | none => fun y ↦ ‖y - p‖ ^ 2 - r ^ 2
    | some i => g i
  have hBall (y : E) : f none y ≤ 0 ↔ y ∈ closedBall p r := by
    change ‖y - p‖ ^ 2 - r ^ 2 ≤ 0 ↔ dist y p ≤ r
    rw [sub_nonpos, dist_eq_norm]
    exact sq_le_sq₀ (norm_nonneg _) hr.le
  have hK : inequalityFeasible f = K := by
    ext y
    constructor
    · intro hy
      have hb : y ∈ closedBall p r := (hBall y).mp (hy none)
      exact ⟨(hdesc y (closedBall_subset_ball hrR hb)).mpr (fun i ↦ hy (some i)), hb⟩
    · intro hy i
      cases i with
      | none => exact (hBall y).mpr hy.2
      | some i => exact (hdesc y (hKV hy)).mp hy.1 i
  have hf (i : Option ι) : AnalyticOnNhd ℝ (f i) (ball p R) := by
    cases i with
    | none =>
      have hnorm : AnalyticOnNhd ℝ (fun y : E ↦ ‖y - p‖ ^ 2) univ :=
        analyticOnNhd_norm_sq.comp (analyticOnNhd_id.sub analyticOnNhd_const) (mapsTo_univ _ _)
      exact (hnorm.sub analyticOnNhd_const).mono (subset_univ _)
    | some i => exact hg i
  have hfc (i : Option ι) : ConvexOn ℝ (ball p R) (f i) := by
    cases i with
    | none =>
      have h := (convexOn_dist p (convex_ball p R)).pow (fun x _ ↦ dist_nonneg) 2
      convert h.add_const (-r ^ 2) using 1
      funext y
      simp only [f, Pi.add_apply, Pi.pow_apply, dist_eq_norm, sub_eq_add_neg]
    | some i => exact hcvg i
  have hfs (i : Option ι) : f i w < 0 := by
    cases i with
    | none =>
      change ‖w - p‖ ^ 2 - r ^ 2 < 0
      exact sub_neg.mpr ((sq_lt_sq₀ (norm_nonneg _) hr.le).mpr
        (by simpa only [dist_eq_norm] using hwr))
    | some i => exact hstrict i
  have hGraphK : IsSubanalytic (range (fun x ↦ (x, bestApprox K x))) := by
    rw [← hK]
    exact isSubanalytic_graph_bestApprox_of_analytic_inequalities_on isOpen_ball hf hfc
      (hK.symm ▸ hKV) (hK.symm ▸ hKcl) hfs
  let U := bestApprox S ⁻¹' ball p r
  have hU : IsOpen U := isOpen_ball.preimage (lipschitzWith_bestApprox hne hcl hcv).continuous
  have hzU : z ∈ U := mem_ball_self hr
  have heq (x : E) (hx : x ∈ U) : bestApprox S x = bestApprox K x := by
    apply Eq.symm
    apply (bestApprox_eq_iff ⟨p, hp⟩ hKcl hKcv).mpr
    exact ⟨⟨bestApprox_mem hne hcl hcv _, ball_subset_closedBall hx⟩,
      fun y hy ↦ inner_sub_bestApprox_le_zero hne hcl hcv x y hy.1⟩
  apply (hGraphK (z, p)).congr_on_open (hU.prod isOpen_univ) ⟨hzU, mem_univ _⟩
  ext q
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨⟨x, Prod.ext rfl (heq x hx.1).symm⟩, hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨⟨x, Prod.ext rfl (heq x hx.1)⟩, hx⟩

end RealAnalyticGeometry
