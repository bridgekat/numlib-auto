/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.ParametricConstraints

/-!
# Local continuity of the parametric convex projector

For continuity at a single projection input, the joint continuity
assumption on the constraints can be confined to a neighborhood of the
reference projection. Convex combinations with feasible approximations
to that point let us test a nearby direction even when a candidate limit
of the perturbed projections lies outside the neighborhood.
-/

open Filter Metric Set Constrained
open scoped Topology ContDiff

section LocalLimits

variable {V X κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [PseudoMetricSpace X]

/-- When the constraints are jointly continuous near the reference projection,
inner convergence at that point suffices for joint continuity of the projector. -/
theorem continuousAt_bestApprox_parametricInequalities_of_local_innerLimit
    (g : κ → V × X → ℝ) (p : X) (z : V)
    (hcl : ∀ q : X, IsClosed {y | ∀ j, g j (y, q) ≤ 0})
    (hcv : ∀ q : X, Convex ℝ {y | ∀ j, g j (y, q) ≤ 0})
    (hp : {y | ∀ j, g j (y, p) ≤ 0}.Nonempty)
    (hin : bestApprox {y | ∀ j, g j (y, p) ≤ 0} z ∈
      Multifunction.innerLimit (fun q => {y | ∀ j, g j (y, q) ≤ 0}) p)
    (hcont : ∀ᶠ y in 𝓝 (bestApprox {y | ∀ j, g j (y, p) ≤ 0} z),
      ∀ j, ContinuousAt (g j) (y, p)) :
    ContinuousAt (fun q : X × V => bestApprox {y | ∀ j, g j (y, q.1) ≤ 0} q.2) (p, z) := by
  have := FiniteDimensional.completeSpace ℝ V
  let K (q : X) : Set V := {y | ∀ j, g j (y, q) ≤ 0}
  let c := bestApprox (K p) z
  have hc : c ∈ K p := bestApprox_mem hp (hcl p) (hcv p) z
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro u hu
  let f (n : ℕ) := bestApprox (K (u n).1) (u n).2
  have hup : Tendsto (fun n => (u n).1) atTop (𝓝 p) :=
    continuous_fst.continuousAt.tendsto.comp hu
  have huz : Tendsto (fun n => (u n).2) atTop (𝓝 z) :=
    continuous_snd.continuousAt.tendsto.comp hu
  obtain ⟨a, ha, haT⟩ := Multifunction.exists_seq_tendsto_of_mem_innerLimit hc hin hup
  have hf : ∀ᶠ n in atTop, f n ∈ K (u n).1 := ha.mono fun n hn =>
    bestApprox_mem ⟨a n, hn⟩ (hcl _) (hcv _) _
  have hcmp : ∀ᶠ n in atTop, dist (u n).2 (f n) ≤ dist (u n).2 (a n) := by
    filter_upwards [ha] with n hn
    have h := (isBestApprox_bestApprox_of_isClosed ⟨a n, hn⟩ (hcl _) (hcv _) (u n).2).2 _ hn
    simpa only [dist_eq_norm] using h
  have hb : ∀ᶠ n in atTop, f n ∈ closedBall z (dist z c + 3) := by
    filter_upwards [hcmp, huz.eventually (ball_mem_nhds z zero_lt_one),
      haT.eventually (ball_mem_nhds c zero_lt_one)] with n hq hz ha₀
    change dist (f n) z ≤ dist z c + 3
    have hz₀ : dist (u n).2 z < 1 := mem_ball.mp hz
    have ha₁ : dist (a n) c < 1 := mem_ball.mp ha₀
    calc
      dist (f n) z ≤ dist (f n) (u n).2 + dist (u n).2 z := dist_triangle ..
      _ ≤ dist z c + 3 := by
        rw [dist_comm (f n) (u n).2]
        linarith only [hq, hz₀, ha₁, dist_triangle (u n).2 z (a n),
          dist_triangle z c (a n), dist_comm c (a n)]
  change Tendsto f atTop (𝓝 c)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨w, -, σ, hσ, hw⟩ :=
    (isCompact_closedBall z (dist z c + 3)).tendsto_subseq' (hns.eventually hb).frequently
  let i (n : ℕ) := ns (σ n)
  have hi : Tendsto i atTop atTop := hns.comp hσ.tendsto_atTop
  have hdist : dist z w ≤ dist z c :=
    le_of_tendsto_of_tendsto ((huz.comp hi).dist hw) ((huz.comp hi).dist (haT.comp hi))
      (hi.eventually hcmp)
  have heq : w = c := by
    by_contra hwc
    have hdsq : ‖z - w‖ ^ 2 ≤ ‖z - c‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa only [dist_eq_norm] using hdist) 2
    have hsub : (z - c) - (w - c) = z - w := by abel
    rw [← hsub, norm_sub_sq_real] at hdsq
    have hPos : 0 < inner ℝ (z - c) (w - c) := by
      have hpos := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwc)) 2
      linarith only [hdsq, hpos]
    let point (t : ℝ) := c + t • (w - c)
    have htc : Tendsto point (𝓝[>] (0 : ℝ)) (𝓝 c) := by
      have hpoint : Continuous point := by unfold point; fun_prop
      simpa only [point, zero_smul, add_zero] using
        (hpoint.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    have htI : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨t, ht, hct⟩ := (htI.and (htc.eventually hcont)).exists
    let v (n : ℕ) := (1 - t) • a (i n) + t • f (i n)
    have hv : ∀ᶠ n in atTop, v n ∈ K (u (i n)).1 := by
      filter_upwards [hi.eventually ha, hi.eventually hf] with n hna hnf
      exact hcv _ hna hnf (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _)
    have hvt : Tendsto v atTop (𝓝 (point t)) := by
      have h := ((haT.comp hi).const_smul (1 - t)).add (hw.const_smul t)
      have he : (1 - t) • c + t • w = point t := by dsimp only [point]; module
      rwa [← he]
    have hmem : point t ∈ K p := by
      intro j
      have hlim := (hct j).tendsto.comp (hvt.prodMk_nhds (hup.comp hi))
      exact (isClosed_Iic (a := (0 : ℝ))).mem_of_tendsto hlim
        (hv.mono fun n hn => hn j)
    have hVI := inner_sub_bestApprox_le_zero hp (hcl p) (hcv p) z (point t) hmem
    change inner ℝ (z - c) (c + t • (w - c) - c) ≤ 0 at hVI
    rw [add_sub_cancel_left, real_inner_smul_right] at hVI
    exact (mul_pos ht.1 hPos).not_ge hVI
  rw [heq] at hw
  exact ⟨σ, hw⟩

end LocalLimits

/-- Local $C^1$ smoothness and MFCQ at a projection onto continuous convex
inequalities give joint continuity at the reference input and parameter. -/
theorem continuousAt_bestApprox_parametricInequalities_of_local_isMFCQPoint
    {V X κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Finite κ]
    {P : Set X} {p : P} {g : κ → V × X → ℝ} {z : V}
    (hcs : ∀ (q : P) (j : κ), Continuous (fun y => g j (y, q)))
    (hcv : ∀ (q : P) (j : κ), ConvexOn ℝ univ (fun y => g j (y, q)))
    (hg : ∀ j, ContDiffAt ℝ 1 (g j) (bestApprox {v | ∀ j, g j (v, p) ≤ 0} z, (p : X)))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, p))
      (bestApprox {v | ∀ j, g j (v, p) ≤ 0} z)) :
    ContinuousAt (fun q : P × V => bestApprox {v | ∀ j, g j (v, q.1) ≤ 0} q.2) (p, z) := by
  let c := bestApprox {v | ∀ j, g j (v, p) ≤ 0} z
  have hc : ∀ j, g j (c, p) ≤ 0 := ((isMFCQPoint_iff_direction.mp hM).1).2
  let G (j : κ) (q : V × P) := g j (q.1, q.2)
  apply continuousAt_bestApprox_parametricInequalities_of_local_innerLimit G p z
  · intro q
    have he : {y | ∀ j, G j (y, q) ≤ 0} = ⋂ j, {y | G j (y, q) ≤ 0} := by ext y; simp
    rw [he]
    exact isClosed_iInter fun j => isClosed_le (hcs q j) continuous_const
  · intro q u hu v hv a b ha hb hab j
    refine ((hcv q j).2 (mem_univ u) (mem_univ v) ha hb hab).trans ?_
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu j))
      (mul_nonpos_of_nonneg_of_nonpos hb (hv j))
  · exact ⟨c, hc⟩
  · intro ε hε
    have hin := mem_innerLimit_of_isMFCQPoint
      (h := fun (i : Fin 0) (_ : V × X) => i.elim0) (fun i => i.elim0) hg hM
    filter_upwards [(continuous_subtypeVal.continuousAt (x := p)).tendsto.eventually (hin ε hε)]
      with q hq
    obtain ⟨y, hy, hb⟩ := hq
    exact ⟨y, hy.2, hb⟩
  · have hpair : Tendsto (fun y => (y, (p : X))) (𝓝 c) (𝓝 (c, (p : X))) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hpair.eventually (eventually_all.mpr fun j => (hg j).eventually (by decide))]
      with y hy j
    have hmap : Continuous (fun w : V × P => (w.1, (w.2 : X))) :=
      continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
    exact (hy j).continuousAt.tendsto.comp (hmap.tendsto (y, p))
