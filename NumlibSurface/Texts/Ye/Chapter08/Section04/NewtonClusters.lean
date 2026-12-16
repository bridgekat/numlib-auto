/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section04.NewtonIteration
import NumlibSurface.Texts.Ye.Chapter08.Section04.Infeasibility

/-!
# Ye, Section 8.4.4: Cluster points of the homogeneous MCP iteration

The positive Newton iterates stay bounded, and every subsequential limit
is a maximal homogeneous complementary solution with the support of
every asymptotically feasible pair [ye1997interior]. The two last
coordinates recover a solution or a strong-infeasibility certificate
under the respective alternatives of Theorem 8.25.

## Deviations from the source

* **Paragraph after Theorem 8.29** (reading). The source says that the method generates a
  maximal solution; the results concern every cluster point of the iterates. See
  `Ye.IsHomogeneousMcpRunClusterPoint.maximal`.
* **Paragraph after Theorem 8.29** (correction). The source says that the maximal solution is a
  solution or an infeasibility certificate. This holds for asymptotically solvable and strongly
  infeasible problems, and fails for a weakly infeasible one, see
  `Ye.exists_scaledLipschitz_weaklyInfeasibleMcp_cluster`. See
  `Ye.IsHomogeneousMcpRunClusterPoint.solution_or_certificate`.
-/

open Set Filter Bornology Complementarity Complementarity.InteriorPoint
open scoped Topology RealInnerProductSpace

namespace Ye

variable {n : Type*} [Fintype n]

local notation "V" => EuclideanSpace ℝ n
local notation "W" => EuclideanSpace ℝ (n ⊕ Unit)
local notation "W₊" => interior (nonnegOrthant (n ⊕ Unit))
local notation "N" => (Fintype.card (n ⊕ Unit) : ℝ)
local notation "e" => homogeneousMcpOnes

private theorem run_pairing_initial_residual {f : V → V} {z : W × W} {θ : ℝ}
    (hθ : θ ≠ 0) (hμ : homogeneousMcpMean z = θ)
    (hr : homogeneousMcpResidual f z = θ • homogeneousMcpResidual f (e, e)) :
    ⟪z.1, homogeneousMcpResidual f (e, e)⟫ = N := by
  apply mul_left_cancel₀ hθ
  calc
    _ = ⟪z.1, homogeneousMcpResidual f z⟫ := by rw [hr, real_inner_smul_right]
    _ = ⟪z.1, z.2⟫ := by
      change ⟪z.1, z.2 - homogeneousMcpField f z.1⟫ = _
      rw [inner_sub_right, theorem_8_25_i_inner, sub_zero]
    _ = _ := by rw [← homogeneousMcp_card_mul_mean z, hμ, mul_comm]

/-- The homogeneous Newton run is bounded. -/
theorem IsHomogeneousMcpRun.isBounded {f : V → V} {v : ℝ → ℝ} {p : ℕ → W × W}
    (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    IsBounded (range p) := by
  refine isBounded_iff_forall_norm_le.mpr
    ⟨‖(WithLp.toLp 2 (fun _ : n ⊕ Unit => (2 * N) / 1) : W)‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  let z := p k
  let θ := homogeneousMcpRunRate n v ^ k
  have hrate := homogeneousMcpRunRate_bounds hv
  have hθ : 0 < θ := pow_pos hrate.1 _
  have hθ₁ : θ ≤ 1 := pow_le_one₀ hrate.1.le hrate.2.le
  have hpos := (hr.mem_neighborhood hv hmono k).1
  obtain ⟨hμ, hres⟩ := hr.geometric hf hv hmono k
  have hz := run_pairing_initial_residual hθ.ne' hμ hres
  have he : ⟪(e : W), homogeneousMcpResidual f (e, e)⟫ = N := by
    change ⟪(e : W), e - homogeneousMcpField f e⟫ = N
    rw [inner_sub_right, theorem_8_25_i_inner, sub_zero, homogeneousMcp_initial_gap]
  have hepos : (e : W) ∈ W₊ := mem_interior_nonnegOrthant_iff.mpr fun _ => one_pos
  have h := theorem_8_25_ii hmono hpos.1 hepos
  have hh : homogeneousMcpField f z.1 = z.2 - θ • homogeneousMcpResidual f (e, e) := by
    change z.2 - homogeneousMcpField f z.1 = _ at hres
    rw [← hres, sub_sub_cancel]
  have hcross : ⟪z.1, (e : W)⟫ + ⟪z.2, (e : W)⟫ ≤ (1 + θ) * N := by
    simp only [inner_sub_left, inner_sub_right, theorem_8_25_i_inner, zero_sub, sub_zero] at h
    change 0 ≤ -⟪(e : W), homogeneousMcpField f z.1⟫ - ⟪z.1, homogeneousMcpField f e⟫ at h
    rw [hh, inner_sub_right, real_inner_smul_right, he, real_inner_comm z.2 (e : W)] at h
    change ⟪z.1, (e : W) - homogeneousMcpField f e⟫ = N at hz
    rw [inner_sub_right] at hz
    linarith only [h, hz]
  have hbound : (1 + θ) * N ≤ 2 * N := by
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have hle := mul_le_mul_of_nonneg_right hθ₁ hN
    linarith only [hle]
  exact norm_pair_le_of_nonneg_cross_bound (interior_subset hpos.1) (interior_subset hpos.2)
    one_pos (a := e) (b := e) (fun _ => le_rfl) (fun _ => le_rfl) (hcross.trans hbound)

/-- A cluster point of the iteration is the limit along a strict
subsequence of the iterates. -/
def IsHomogeneousMcpRunClusterPoint (p : ℕ → W × W) (z : W × W) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (p ∘ σ) atTop (𝓝 z)

/-- The bounded homogeneous Newton run has a cluster point. -/
theorem IsHomogeneousMcpRun.exists_clusterPoint {f : V → V} {v : ℝ → ℝ}
    {p : ℕ → W × W} (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    ∃ z, IsHomogeneousMcpRunClusterPoint p z := by
  obtain ⟨z, _, σ, hσ, hz⟩ := tendsto_subseq_of_bounded (hr.isBounded hf hv hmono)
    (fun k => mem_range_self k)
  exact ⟨z, σ, hσ, hz⟩

/-- Each cluster point of the run is asymptotically feasible for the
homogeneous problem. -/
theorem IsHomogeneousMcpRunClusterPoint.asymptoticallyFeasible
    {f : V → V} {v : ℝ → ℝ} {p : ℕ → W × W} {z : W × W}
    (hz : IsHomogeneousMcpRunClusterPoint p z) (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) z := by
  obtain ⟨σ, hσ, hlim⟩ := hz
  refine ⟨p ∘ σ, fun k => (hr.mem_neighborhood hv hmono (σ k)).1, hlim, ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.2
  exact (hr.tendsto_errors_zero hf hv hmono).2.comp hσ.tendsto_atTop

private theorem run_cross_le_of_residual {f : V → V}
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {z u : W × W} (hu : IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) u)
    (hz : z.1 ∈ W₊) {θ : ℝ}
    (hr : homogeneousMcpResidual f z = θ • homogeneousMcpResidual f (e, e)) :
    ⟪z.1, u.2⟫ + ⟪u.1, z.2⟫ ≤ θ * ⟪u.1, homogeneousMcpResidual f (e, e)⟫ := by
  have h := hu.monotone_comparison (fun _ hx _ hy => theorem_8_25_ii hmono hx hy) hz
  have he : homogeneousMcpField f z.1 = z.2 - θ • homogeneousMcpResidual f (e, e) := by
    change z.2 - homogeneousMcpField f z.1 = _ at hr
    rw [← hr, sub_sub_cancel]
  simp only [inner_sub_left, inner_sub_right, theorem_8_25_i_inner,
    theorem_8_25_iv_complementary hu, sub_zero, zero_sub] at h
  rw [he, inner_sub_right, real_inner_smul_right] at h
  linarith only [h]

/-- A positive coordinate of a comparison solution gives a uniform
positive lower bound for the corresponding coordinate of the run. -/
theorem IsHomogeneousMcpRun.support_bound {f : V → V} {v : ℝ → ℝ} {p : ℕ → W × W}
    (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) {u : W × W}
    (hu : IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) u) (k : ℕ) (i : n ⊕ Unit) :
    let C := max 1 ⟪u.1, homogeneousMcpResidual f (e, e)⟫ /
      (1 - homogeneousMcpNeighborhoodRadius v)
    u.1 i ≤ C * (p k).1 i ∧ u.2 i ≤ C * (p k).2 i := by
  let z := p k
  let θ := homogeneousMcpRunRate n v ^ k
  let β := homogeneousMcpNeighborhoodRadius v
  let M := max 1 ⟪u.1, homogeneousMcpResidual f (e, e)⟫
  let C := M / (1 - β)
  change u.1 i ≤ C * z.1 i ∧ u.2 i ≤ C * z.2 i
  have hnear := hr.mem_neighborhood hv hmono k
  obtain ⟨hμ, hres⟩ := hr.geometric hf hv hmono k
  have hx := mem_interior_nonnegOrthant_iff.mp hnear.1.1
  have hs := mem_interior_nonnegOrthant_iff.mp hnear.1.2
  have hβ₁ : 0 < 1 - β := by
    have h := (homogeneousMcpRun_radius_bounds hv).2
    change β ≤ 1 / 3 at h
    linarith only [h]
  have hθ : 0 < θ := pow_pos (homogeneousMcpRunRate_bounds hv).1 _
  have hcross := (run_cross_le_of_residual hmono hu hnear.1.1 hres).trans
    (mul_le_mul_of_nonneg_left (le_max_right 1 _) hθ.le)
  change ⟪z.1, u.2⟫ + ⟪u.1, z.2⟫ ≤ θ * M at hcross
  have hlo : (1 - β) * θ ≤ z.1 i * z.2 i := by
    have h := (PiLp.norm_apply_le
      (coordProduct z.1 z.2 - homogeneousMcpMean z • e) i).trans hnear.2
    change ‖z.1 i * z.2 i - homogeneousMcpMean z * (e : W) i‖ ≤ β * homogeneousMcpMean z at h
    change homogeneousMcpMean z = θ at hμ
    rw [Real.norm_eq_abs, homogeneousMcpOnes_apply, mul_one, hμ] at h
    linarith only [(abs_le.mp h).1]
  have hC : 0 ≤ C := div_nonneg (zero_le_one.trans (le_max_left _ _)) hβ₁.le
  have hscale : θ * M ≤ C * (z.1 i * z.2 i) := by
    calc
      _ = C * ((1 - β) * θ) := by
        dsimp only [C]
        rw [← mul_assoc, div_mul_cancel₀ _ hβ₁.ne', mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hC
  have hn := hu.nonneg
  have hnonneg₁ (j : n ⊕ Unit) : 0 ≤ z.1 j * u.2 j := mul_nonneg (hx j).le (hn.2 j)
  have hnonneg₂ (j : n ⊕ Unit) : 0 ≤ u.1 j * z.2 j := mul_nonneg (hn.1 j) (hs j).le
  rw [inner_eq_sum_coordProduct, inner_eq_sum_coordProduct] at hcross
  constructor
  · apply le_of_mul_le_mul_right _ (hs i)
    calc
      _ ≤ ∑ j, u.1 j * z.2 j :=
        Finset.single_le_sum (fun j _ => hnonneg₂ j) (Finset.mem_univ i)
      _ ≤ θ * M :=
        (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hnonneg₁ j)).trans hcross
      _ ≤ C * (z.1 i * z.2 i) := hscale
      _ = _ := by rw [mul_assoc]
  · apply le_of_mul_le_mul_right _ (hx i)
    calc
      _ = z.1 i * u.2 i := mul_comm _ _
      _ ≤ ∑ j, z.1 j * u.2 j :=
        Finset.single_le_sum (fun j _ => hnonneg₁ j) (Finset.mem_univ i)
      _ ≤ θ * M :=
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hnonneg₂ j)).trans hcross
      _ ≤ C * (z.1 i * z.2 i) := hscale
      _ = _ := by rw [mul_assoc, mul_comm (z.2 i)]

/-- Every cluster point of the iteration contains the support of every
asymptotically feasible pair for the homogeneous problem. -/
theorem IsHomogeneousMcpRunClusterPoint.support_superset {f : V → V} {v : ℝ → ℝ}
    {p : ℕ → W × W} {z u : W × W}
    (hz : IsHomogeneousMcpRunClusterPoint p z) (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) (hu : IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) u) :
    homogeneousMcpSupport u ⊆ homogeneousMcpSupport z := by
  obtain ⟨σ, _, hlim⟩ := hz
  let β := homogeneousMcpNeighborhoodRadius v
  let C := max 1 ⟪u.1, homogeneousMcpResidual f (e, e)⟫ / (1 - β)
  have hβ₁ : 0 < 1 - β := by
    have h := (homogeneousMcpRun_radius_bounds hv).2
    change β ≤ 1 / 3 at h
    linarith only [h]
  have hC : 0 ≤ C := div_nonneg (zero_le_one.trans (le_max_left _ _)) hβ₁.le
  have hbound (k : ℕ) (i : n ⊕ Unit) :
      u.1 i ≤ C * (p (σ k)).1 i ∧ u.2 i ≤ C * (p (σ k)).2 i :=
    hr.support_bound hf hv hmono hu (σ k) i
  intro j hj
  rcases j with i | i
  · have hc : Continuous (fun x : W => x i) := by fun_prop
    have ht := (tendsto_const_nhds (x := C)).mul (hc.continuousAt.tendsto.comp hlim.fst_nhds)
    have h := ge_of_tendsto' ht fun k => (hbound k i).1
    rw [mem_homogeneousMcpSupport_inl] at hj ⊢
    exact pos_of_mul_pos_right (hj.trans_le h) hC
  · have hc : Continuous (fun x : W => x i) := by fun_prop
    have ht := (tendsto_const_nhds (x := C)).mul (hc.continuousAt.tendsto.comp hlim.snd_nhds)
    have h := ge_of_tendsto' ht fun k => (hbound k i).2
    rw [mem_homogeneousMcpSupport_inr] at hj ⊢
    exact pos_of_mul_pos_right (hj.trans_le h) hC

/-- Every cluster point of the homogeneous Newton iteration is a maximal
complementary solution.

**Reading.** The paragraph after Theorem 8.29 of [ye1997interior] says that the algorithm
generates a maximal solution. The iterates need not converge to a single point; the statement
concerns each cluster point. -/
theorem IsHomogeneousMcpRunClusterPoint.maximal {f : V → V} {v : ℝ → ℝ}
    {p : ℕ → W × W} {z : W × W}
    (hz : IsHomogeneousMcpRunClusterPoint p z) (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    IsHomogeneousMcpMaximalSolution f z := by
  have hfeas := hz.asymptoticallyFeasible hr hf hv hmono
  exact ⟨hfeas, theorem_8_25_iv_complementary hfeas,
    fun _ hu => Finset.card_le_card (hz.support_superset hr hf hv hmono hu)⟩

/-- **Section 8.4.4** of [ye1997interior], recovery after Theorem 8.29. Let $f$ be
differentiable and monotone on the positive orthant, with scaled Lipschitz homogeneous field,
and let $z$ be a cluster point of a run of the homogeneous method. Then the original problem is
asymptotically solvable if and only if the last primal coordinate $\tau$ of $z$ is positive, and
it is strongly infeasible if and only if the last slack coordinate $\kappa$ of $z$ is positive.

**Correction.** The source says that the generated maximal solution is either a solution or a
certificate of infeasibility. A weakly infeasible problem satisfies the hypotheses and has a
cluster point with $\tau=\kappa=0$, see `Ye.exists_scaledLipschitz_weaklyInfeasibleMcp_cluster`.
The two equivalences hold in general. -/
theorem IsHomogeneousMcpRunClusterPoint.solution_or_certificate {f : V → V} {v : ℝ → ℝ}
    {p : ℕ → W × W} {z : W × W}
    (hz : IsHomogeneousMcpRunClusterPoint p z) (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    (IsAsymptoticallySolvable f ↔ 0 < (homogeneousMcpBlocks z.1).2) ∧
      (IsStronglyInfeasible f ↔ 0 < (homogeneousMcpBlocks z.2).2) := by
  have hmax := hz.maximal hr hf hv hmono
  have hc : ContinuousOn f (interior (nonnegOrthant n)) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  exact ⟨theorem_8_25_v_of_maximal hc hmono hmax, theorem_8_25_vi_of_maximal hc hmono hmax⟩


/-- A cluster point of a solvable original problem yields a complementary
solution after normalization by its last primal coordinate. -/
theorem IsHomogeneousMcpRunClusterPoint.dehomogenize {f : V → V} {v : ℝ → ℝ}
    {p : ℕ → W × W} {z : W × W}
    (hz : IsHomogeneousMcpRunClusterPoint p z) (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) (hs : IsAsymptoticallySolvable f) :
    IsAsymptoticallyFeasiblePoint f (homogeneousMcpDehomogenize z) ∧
      ⟪(homogeneousMcpDehomogenize z).1, (homogeneousMcpDehomogenize z).2⟫ = 0 :=
  theorem_8_25_v_dehomogenize (hz.asymptoticallyFeasible hr hf hv hmono)
    ((hz.solution_or_certificate hr hf hv hmono).1.mp hs)

/-- A cluster point of a strongly infeasible original problem yields
the normalized certificate pair of Theorem 8.25(vi). -/
theorem IsHomogeneousMcpRunClusterPoint.infeasibility_certificate {f : V → V} {v : ℝ → ℝ}
    {p : ℕ → W × W} {z : W × W}
    (hz : IsHomogeneousMcpRunClusterPoint p z) (hr : IsHomogeneousMcpRun f v p)
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) (hi : IsStronglyInfeasible f) :
    let c := homogeneousMcpInfeasibilityCertificate z
    c ∈ nonnegPairs n ∧ ⟪c.1, c.2⟫ = 0 ∧
      ∀ r ∈ positiveResidualRange f, 1 ≤ ⟪c.1, r⟫ :=
  theorem_8_25_vi_certificate_pair hmono (hz.asymptoticallyFeasible hr hf hv hmono)
    ((hz.solution_or_certificate hr hf hv hmono).2.mp hi)

end Ye
