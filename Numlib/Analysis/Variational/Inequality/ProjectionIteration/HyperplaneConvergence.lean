/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.Extragradient
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.HyperplaneStep

/-!
# Convergence estimates for the hyperplane projection method
-/

open Bornology Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E}

/-- The hyperplane correction decreases the distance to a point in the
opposite halfspace. Its length recovers the separating pairing after
multiplication by the norm of the normal. -/
theorem hyperplaneCorrection_bound (x z a : E)
    (hs : 0 ≤ inner ℝ (F z) (x - z)) (ha : 0 ≤ inner ℝ (F z) (z - a)) :
    let w := hyperplaneCorrection F x z
    ‖w - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 - ‖x - w‖ ^ 2 ∧
      inner ℝ (F z) (x - z) = ‖x - w‖ * ‖F z‖ := by
  dsimp only
  let w := hyperplaneCorrection F x z
  let u := F z
  let s := inner ℝ u (x - z)
  let α := s / ‖u‖ ^ 2
  change ‖w - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 - ‖x - w‖ ^ 2 ∧ s = ‖x - w‖ * ‖u‖
  have hα : 0 ≤ α := div_nonneg hs (sq_nonneg _)
  by_cases hu : u = 0
  · have hw : w = x := by
      change x - α • u = x
      rw [hu, smul_zero, sub_zero]
    have hsz : s = 0 := by
      change inner ℝ u (x - z) = 0
      rw [hu, inner_zero_left]
    simp only [hw, hsz, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      sub_zero, le_refl, zero_mul, and_self]
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have he : x - w = α • u := sub_sub_cancel _ _
  have hendes : ‖x - w‖ = α * ‖u‖ := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
  have hrel : s = ‖x - w‖ * ‖u‖ := by
    rw [hendes]
    dsimp only [α]
    field_simp
  have hl : s ≤ inner ℝ u (x - a) := by
    change inner ℝ u (x - z) ≤ _
    rw [show x - a = (x - z) + (z - a) by abel, inner_add_right]
    exact le_add_of_nonneg_right ha
  have hn : ‖x - w‖ ^ 2 = α * s := by
    rw [hrel, hendes]
    ring
  have hw : w - a = (x - a) - α • u := by
    change x - α • u - a = _
    abel
  refine ⟨?_, hrel⟩
  rw [hw, norm_sub_sq_real, real_inner_smul_right, real_inner_comm u (x - a), ← he, hn]
  linarith only [mul_le_mul_of_nonneg_left hl hα]

/-- The hyperplane iteration is Fejér monotone about the solution set.
The separation pairings go to zero. -/
theorem IsHyperplaneProjectionIteration.fejer_and_tendsto_separation [FiniteDimensional ℝ E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hP : IsPseudoMonotoneOnSolutions F K) {τ σ : ℝ} {x : ℕ → E} {i : ℕ → ℕ}
    (h : IsHyperplaneProjectionIteration K F τ σ x i) :
    let y (k : ℕ) := bestApprox K (x k - τ • F (x k))
    let z (k : ℕ) := hyperplaneTrial (x k) (y k) ((1 / 2 : ℝ) ^ i k)
    (∀ a, IsVariationalInequalitySolution F 0 0 K a → Antitone (fun k => dist (x k) a)) ∧
      IsBounded (range x) ∧ Tendsto (fun k => inner ℝ (F (z k)) (x k - z k)) atTop (𝓝 0) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let y (k : ℕ) := bestApprox K (x k - τ • F (x k))
  let z (k : ℕ) := hyperplaneTrial (x k) (y k) ((1 / 2 : ℝ) ^ i k)
  let w (k : ℕ) := hyperplaneCorrection F (x k) (z k)
  let s (k : ℕ) := inner ℝ (F (z k)) (x k - z k)
  have hne : K.Nonempty := ⟨x 0, h.1⟩
  have hstep (k : ℕ) : x (k + 1) = bestApprox K (w k) := (h.2.2.2 k).2.2
  have hxK (k : ℕ) : x k ∈ K := by
    cases k with
    | zero => exact h.1
    | succ j =>
      rw [hstep]
      exact bestApprox_mem hne hcl hK _
  have hyK (k : ℕ) : y k ∈ K := bestApprox_mem hne hcl hK _
  have ht (k : ℕ) : (1 / 2 : ℝ) ^ i k ∈ Icc 0 1 :=
    ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hzK (k : ℕ) : z k ∈ K := hyperplaneTrial_mem hK (hxK k) (hyK k) (ht k)
  have hsep (k : ℕ) : (1 / 2 : ℝ) ^ i k * (σ / τ * ‖x k - y k‖ ^ 2) ≤ s k := by
    have he : x k - z k = ((1 / 2 : ℝ) ^ i k) • (x k - y k) := by
      dsimp only [z, hyperplaneTrial]
      module
    change _ ≤ inner ℝ (F (z k)) (x k - z k)
    rw [he, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (h.2.2.2 k).1 (ht k).1
  have hs (k : ℕ) : 0 ≤ s k :=
    (mul_nonneg (ht k).1 (mul_nonneg (div_nonneg h.2.2.1.1.le h.2.1.le) (sq_nonneg _))).trans
      (hsep k)
  have hdesc (a : E) (ha : IsVariationalInequalitySolution F 0 0 K a) (k : ℕ) :
      ‖x (k + 1) - a‖ ^ 2 ≤ ‖x k - a‖ ^ 2 - ‖x k - w k‖ ^ 2 := by
    have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
    have hproj := norm_bestApprox_sub_bestApprox_le hne hcl hK (w k) a
    rw [bestApprox_eq_self_of_mem hK haK, ← hstep k] at hproj
    have h := (hyperplaneCorrection_bound (x k) (z k) a (hs k) (hP.2 a ha _ (hzK k))).1
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hproj).trans h
  have hfej (a : E) (ha : IsVariationalInequalitySolution F 0 0 K a) :
      Antitone (fun k => dist (x k) a) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((hdesc a ha k).trans (sub_le_self _ (sq_nonneg _)))
  obtain ⟨a, ha⟩ := hP.1
  have hbounded : IsBounded (range x) := (isBounded_iff_subset_closedBall a).mpr
    ⟨dist (x 0) a, by
      rintro _ ⟨k, rfl⟩
      exact mem_closedBall.mpr (hfej a ha (Nat.zero_le k))⟩
  refine ⟨hfej, hbounded, ?_⟩
  let D (k : ℕ) := ‖x k - a‖ ^ 2
  have hDb : BddBelow (range D) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact sq_nonneg _
  have hw : Tendsto (fun k => ‖x k - w k‖) atTop (𝓝 0) :=
    tendsto_zero_of_le_sub_sq zero_lt_one hDb (fun _ => norm_nonneg _)
      (by simpa only [one_mul] using hdesc a ha)
  let Y (v : E) := bestApprox K (v - τ • F v)
  have hY : ContinuousOn Y K :=
    (lipschitzWith_bestApprox hne hcl hK).continuous.comp_continuousOn
      (continuousOn_id.sub (continuousOn_const.smul hF))
  have hxcl : closure (range x) ⊆ K := closure_minimal (range_subset_iff.mpr hxK) hcl
  have hyb : IsBounded (range y) :=
    (hbounded.isCompact_closure.image_of_continuousOn (hY.mono hxcl)).isBounded.subset
      (by rintro _ ⟨k, rfl⟩; exact ⟨x k, subset_closure (mem_range_self k), rfl⟩)
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall a).mp (hbounded.union hyb)
  let C := K ∩ closedBall a R
  have hzc (k : ℕ) : z k ∈ C := ⟨hzK k, hyperplaneTrial_mem (convex_closedBall _ _)
    (hR (Or.inl (mem_range_self k))) (hR (Or.inr (mem_range_self k))) (ht k)⟩
  have hCc : IsCompact C := (isCompact_closedBall _ _).inter_left hcl
  obtain ⟨B, hB⟩ := (hCc.image_of_continuousOn (hF.mono inter_subset_left)).isBounded.exists_norm_le
  have hFs (k : ℕ) : s k ≤ ‖x k - w k‖ * B := by
    have he := (hyperplaneCorrection_bound (x k) (z k) a (hs k) (hP.2 a ha _ (hzK k))).2
    change s k = ‖x k - w k‖ * ‖F (z k)‖ at he
    rw [he]
    exact mul_le_mul_of_nonneg_left (hB _ (mem_image_of_mem F (hzc k))) (norm_nonneg _)
  exact squeeze_zero hs hFs (by simpa only [zero_mul] using hw.mul_const B)

/-- The hyperplane projection iteration converges to a VI solution.
Along any converging subsequence, either the accepted steps have a
positive subsequential limit or the preceding dyadic trials fail in
the limit, which in both cases forces the predictor displacement to vanish. -/
theorem IsHyperplaneProjectionIteration.exists_tendsto_solution [FiniteDimensional ℝ E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hP : IsPseudoMonotoneOnSolutions F K) {τ σ : ℝ} {x : ℕ → E} {i : ℕ → ℕ}
    (h : IsHyperplaneProjectionIteration K F τ σ x i) :
    ∃ a, IsVariationalInequalitySolution F 0 0 K a ∧ Tendsto x atTop (𝓝 a) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let S := {a | IsVariationalInequalitySolution F 0 0 K a}
  let Y (v : E) := bestApprox K (v - τ • F v)
  let t (k : ℕ) := (1 / 2 : ℝ) ^ i k
  let z (k : ℕ) := hyperplaneTrial (x k) (Y (x k)) (t k)
  let s (k : ℕ) := inner ℝ (F (z k)) (x k - z k)
  have hne : K.Nonempty := ⟨x 0, h.1⟩
  obtain ⟨hfej, _, hslim⟩ := h.fejer_and_tendsto_separation hcl hK hF hP
  have hsep : Tendsto s atTop (𝓝 0) := hslim
  have hxK (k : ℕ) : x k ∈ K := by
    cases k with
    | zero => exact h.1
    | succ j =>
      rw [(h.2.2.2 j).2.2]
      exact bestApprox_mem hne hcl hK _
  have hyK (k : ℕ) : Y (x k) ∈ K := bestApprox_mem hne hcl hK _
  have htK (k : ℕ) : t k ∈ Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hY : ContinuousOn Y K :=
    (lipschitzWith_bestApprox hne hcl hK).continuous.comp_continuousOn
      (continuousOn_id.sub (continuousOn_const.smul hF))
  have hacc (k : ℕ) : (σ / τ) * ‖x k - Y (x k)‖ ^ 2 ≤ inner ℝ (F (z k)) (x k - Y (x k)) :=
    (h.2.2.2 k).1
  have hs (k : ℕ) : t k * (σ / τ * ‖x k - Y (x k)‖ ^ 2) ≤ s k := by
    have he : x k - z k = t k • (x k - Y (x k)) := by
      dsimp only [z, hyperplaneTrial]
      module
    change _ ≤ inner ℝ (F (z k)) (x k - z k)
    rw [he, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hacc k) (htK k).1
  refine tendsto_mem_of_dist_antitone_of_subseq_mem (S := S) hP.1 hfej ?_
  intro p φ hφ hp
  obtain ⟨t₀, ht₀, ψ, hψ, hψlim⟩ := isCompact_Icc.tendsto_subseq (fun k => htK (φ k))
  let j := φ ∘ ψ
  have hj : StrictMono j := hφ.comp hψ
  have hxt : Tendsto (fun k => x (j k)) atTop (𝓝 p) := hp.comp hψ.tendsto_atTop
  have hpK : p ∈ K := hcl.mem_of_tendsto hxt (Eventually.of_forall fun k => hxK (j k))
  have hyt : Tendsto (fun k => Y (x (j k))) atTop (𝓝 (Y p)) :=
    (hY p hpK).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxt
        (Eventually.of_forall fun k => hxK (j k)))
  have hpt : Tendsto (fun k => t (j k)) atTop (𝓝 t₀) := hψlim
  have hdr : Tendsto (fun k => ‖x (j k) - Y (x (j k))‖ ^ 2) atTop (𝓝 (‖p - Y p‖ ^ 2)) :=
    (hxt.sub hyt).norm.pow 2
  suffices he : p - Y p = 0 from
    (isVariationalInequalitySolution_iff_scaledNaturalMap_eq_zero hne hcl hK h.2.1).mpr he
  by_contra hno
  have hpos : 0 < ‖p - Y p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hno)
  have hpos' : 0 < σ / τ := div_pos h.2.2.1.1 h.2.1
  by_cases htpos : 0 < t₀
  · have hle : t₀ * (σ / τ * ‖p - Y p‖ ^ 2) ≤ 0 :=
      le_of_tendsto_of_tendsto (hpt.mul (hdr.const_mul (σ / τ))) (hsep.comp hj.tendsto_atTop)
        (Eventually.of_forall fun k => hs (j k))
    exact (mul_pos htpos (mul_pos hpos' hpos)).not_ge hle
  have htzero : t₀ = 0 := le_antisymm (le_of_not_gt htpos) ht₀.1
  have htlt : ∀ᶠ k in atTop, t (j k) < 1 := hpt.eventually (Iio_mem_nhds (by rw [htzero]; norm_num))
  let zprev (k : ℕ) := hyperplaneTrial (x (j k)) (Y (x (j k))) (2 * t (j k))
  have hpast (k : ℕ) (hk : t (j k) < 1) :
      i (j k) - 1 < i (j k) ∧ (1 / 2 : ℝ) ^ (i (j k) - 1) = 2 * t (j k) := by
    have hi : 0 < i (j k) := by
      by_contra! he
      have hi0 : i (j k) = 0 := Nat.eq_zero_of_le_zero he
      have ht1 : t (j k) = 1 := by simp only [t, hi0, pow_zero]
      exact (lt_irrefl (1 : ℝ)) (ht1 ▸ hk)
    refine ⟨Nat.sub_lt hi Nat.zero_lt_one, ?_⟩
    calc
      (1 / 2 : ℝ) ^ (i (j k) - 1) = 2 * (1 / 2 : ℝ) ^ ((i (j k) - 1) + 1) := by
        rw [pow_succ]
        ring
      _ = 2 * t (j k) := by rw [Nat.sub_add_cancel hi]
  have hprevK : ∀ᶠ k in atTop, zprev k ∈ K := htlt.mono fun k hk => by
    refine hyperplaneTrial_mem hK (hxK (j k)) (hyK (j k)) ?_
    rw [← (hpast k hk).2]
    exact ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hprev : Tendsto zprev atTop (𝓝 p) := by
    simpa only [zprev, hyperplaneTrial, htzero, mul_zero, zero_smul, add_zero] using
      hxt.add ((hpt.const_mul 2).smul (hyt.sub hxt))
  have hFprev : Tendsto (fun k => F (zprev k)) atTop (𝓝 (F p)) :=
    (hF p hpK).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hprev hprevK)
  have hlimineq : inner ℝ (F p) (p - Y p) ≤ σ / τ * ‖p - Y p‖ ^ 2 := by
    apply le_of_tendsto_of_tendsto (hFprev.inner (hxt.sub hyt)) (hdr.const_mul (σ / τ))
    filter_upwards [htlt] with k hk
    have hn := (h.2.2.2 (j k)).2.1 (i (j k) - 1) (hpast k hk).1
    dsimp only [HyperplaneProjectionAccepts] at hn
    rw [(hpast k hk).2] at hn
    exact le_of_not_ge hn
  have hpair := norm_sub_bestApprox_sq_le_inner_sub hcl hK hpK (p - τ • F p)
  rw [sub_sub_cancel, real_inner_smul_right, real_inner_comm (F p) (p - bestApprox K (p - τ • F p))]
    at hpair
  change ‖p - Y p‖ ^ 2 ≤ τ * inner ℝ (F p) (p - Y p) at hpair
  have hle := hpair.trans (mul_le_mul_of_nonneg_left hlimineq h.2.1.le)
  have he : τ * (σ / τ * ‖p - Y p‖ ^ 2) = σ * ‖p - Y p‖ ^ 2 := by
    field_simp [h.2.1.ne']
  rw [he] at hle
  exact (mul_lt_of_lt_one_left hpos h.2.2.1.2).not_ge hle
