/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Homeomorph.Defs
import Numlib.Analysis.Variational.Inequality.Existence
import Numlib.Analysis.Variational.Inequality.Monotonicity

/-!
# Openness of continuous strictly monotone operators

On a small ball, strict monotonicity gives a positive radial pairing on
the sphere. The compact variational inequality existence theorem then
produces a zero in the interior for each sufficiently small shift.
-/

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {S : Set E} {G : E → E}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem eq_zero_of_interior_solution {K : Set E} {F : E → E} {z : E}
    (hs : IsVariationalInequalitySolution F 0 0 K z) (hz : z ∈ interior K) : F z = 0 := by
  by_contra hn
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let t := r / (2 * ‖F z‖)
  have ht : 0 < t := div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hn))
  have hp : z - t • F z ∈ K := hrK (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    have he : t * ‖F z‖ = r / 2 := by dsimp only [t]; field_simp
    rw [he]
    exact half_lt_self hr)
  have hi := (isVariationalInequalitySolution_zero_zero_iff.mp hs).2 _ hp
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    neg_nonneg] at hi
  exact (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge hi

private theorem eventually_exists_mem_ball_eq
    (hG : ContinuousOn G S) (hm : IsStrictlyMonotoneOn G S)
    {x : E} {r : ℝ} (hr : 0 < r) (hsub : closedBall x r ⊆ S) :
    ∀ᶠ y in 𝓝 (G x), ∃ z ∈ ball x r, G z = y := by
  let q (z : E) := inner ℝ (G z - G x) (z - x)
  have hxs : x ∈ S := hsub (mem_closedBall_self hr.le)
  have hspos (z : E) (hz : z ∈ sphere x r) : 0 < q z := by
    have hz' : z ∈ S := hsub (sphere_subset_closedBall hz)
    have hne : z ≠ x := by
      intro he
      subst z
      exact hr.ne (by simpa only [dist_self] using mem_sphere.mp hz)
    exact hm hz' hxs hne
  have hmin : ∃ μ > (0 : ℝ), ∀ z ∈ sphere x r, μ ≤ q z := by
    rcases (sphere x r).eq_empty_or_nonempty with he | hne
    · refine ⟨1, zero_lt_one, fun z hz => ?_⟩
      simp only [he, mem_empty_iff_false] at hz
    · have hc : ContinuousOn q (sphere x r) :=
        ((hG.mono (sphere_subset_closedBall.trans hsub)).sub continuousOn_const).inner
          (continuousOn_id.sub continuousOn_const)
      obtain ⟨z, hz, hlow⟩ := (isCompact_sphere x r).exists_isMinOn hne hc
      exact ⟨q z, hspos z hz, hlow⟩
  obtain ⟨μ, hμ, hlow⟩ := hmin
  filter_upwards [ball_mem_nhds (G x) (div_pos hμ hr)] with y hy
  have hy' : ‖G x - y‖ < μ / r := by
    rw [mem_ball, dist_comm, dist_eq_norm] at hy
    exact hy
  have hf (z : E) (hz : z ∈ sphere x r) : 0 < inner ℝ (G z - y) (z - x) := by
    have hsz : ‖z - x‖ = r := by rw [← dist_eq_norm, mem_sphere.mp hz]
    have hle := abs_real_inner_le_norm (G x - y) (z - x)
    rw [hsz] at hle
    have hpair : |inner ℝ (G x - y) (z - x)| < μ :=
      hle.trans_lt ((lt_div_iff₀ hr).mp hy')
    rw [show G z - y = (G z - G x) + (G x - y) by abel, inner_add_left]
    change 0 < q z + inner ℝ (G x - y) (z - x)
    linarith only [hlow z hz, neg_lt_of_abs_lt hpair]
  obtain ⟨z, hz⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution
    ⟨x, mem_closedBall_self hr.le⟩ (isCompact_closedBall x r) (convex_closedBall x r)
    ((hG.mono hsub).sub continuousOn_const)).1
  obtain ⟨hzball, hzVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hz
  have hzopen : z ∈ ball x r := by
    apply lt_of_le_of_ne (mem_closedBall.mp hzball)
    intro he
    have hv := hzVI x (mem_closedBall_self hr.le)
    rw [← neg_sub z x, inner_neg_right, neg_nonneg] at hv
    exact (hf z he).not_ge hv
  have hzin : z ∈ interior (closedBall x r) := by
    exact interior_maximal ball_subset_closedBall isOpen_ball hzopen
  change IsVariationalInequalitySolution (fun u => G u - y) 0 0 (closedBall x r) z at hz
  have hzero := eq_zero_of_interior_solution hz hzin
  exact ⟨z, hzopen, sub_eq_zero.mp hzero⟩

/-- A continuous strictly monotone operator on an open subset of a finite-dimensional
real inner-product space is open on that subset. -/
theorem isOpenMap_subtype_of_strictlyMonotoneOn (hS : IsOpen S) (hG : ContinuousOn G S)
    (hm : IsStrictlyMonotoneOn G S) : IsOpenMap (fun x : S => G x) := by
  intro W hW
  obtain ⟨U, hU, hWU⟩ := isOpen_induced_iff.mp hW
  rw [← hWU]
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    ((hS.inter hU).mem_nhds (show x.val ∈ S ∩ U from ⟨x.prop, hx⟩))
  have hball : closedBall x.val (r / 2) ⊆ S ∩ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hsub
  refine (eventually_exists_mem_ball_eq hG hm (half_pos hr)
    (hball.trans inter_subset_left)).mono fun y ⟨z, hz, he⟩ => ?_
  have hz' := hball (ball_subset_closedBall hz)
  exact ⟨⟨z, hz'.1⟩, hz'.2, he⟩

/-- A surjective continuous strictly monotone operator on an open subset
is a homeomorphism onto the entire ambient space. -/
theorem exists_homeomorph_of_strictlyMonotoneOn_of_surjOn
    (hS : IsOpen S) (hG : ContinuousOn G S) (hm : IsStrictlyMonotoneOn G S)
    (honto : SurjOn G S univ) : ∃ e : S ≃ₜ E, ∀ x : S, e x = G x := by
  have hi : Function.Injective (fun x : S => G x) := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    change G x.val = G y.val at he
    have hd := hm x.prop y.prop hn
    rw [he, sub_self, inner_zero_left] at hd
    exact (lt_irrefl _) hd
  have hs : Function.Surjective (fun x : S => G x) := by
    intro y
    obtain ⟨x, hx, he⟩ := honto (mem_univ y)
    exact ⟨⟨x, hx⟩, he⟩
  exact ⟨(Equiv.ofBijective (fun x : S => G x) ⟨hi, hs⟩).toHomeomorphOfContinuousOpen
    hG.domRestrict (isOpenMap_subtype_of_strictlyMonotoneOn hS hG hm), fun _ => rfl⟩
