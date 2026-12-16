/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.FiberErrorBound
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section02.KKTErrors

/-!
# The local error bound for the primal variable and its KKT multipliers

The slack residual adjusts a multiplier candidate to the base-point sign cone.
Hoffman's estimate on the linear multiplier fiber then bounds its distance
from the exact multipliers.
-/

open Set Filter Metric Constrained ConvexAnalysis InnerProductSpace ContinuousLinearMap
open scoped Topology

namespace FacchineiPang.Chapter06

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]

local notation "M" => EuclideanSpace ℝ (ι ⊕ κ)
local notation "Pairs" => (ι → ℝ) × (κ → ℝ)

/-- The KKT multipliers at a point, in the Euclidean coordinates used by
the residual of Proposition 6.2.7 of [facchinei2003finite]. -/
def kktMultiplierSet_6_2 (F : E → E) (h : ι → E → ℝ) (g : κ → E → ℝ) (a : E) : Set M :=
  {p | IsVIKKTPoint F h g a (fun i => p (.inl i)) (fun j => p (.inr j))}

private noncomputable def splitMultipliers : M ≃L[ℝ] Pairs :=
  ((WithLp.linearEquiv 2 ℝ ((ι ⊕ κ) → ℝ)).trans
    (LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ)).toContinuousLinearEquiv

private noncomputable def multiplierLinearPart (h : ι → E → ℝ) (g : κ → E → ℝ) (x : E) :
    M →L[ℝ] E :=
  (∑ i, (PiLp.proj 2 (fun _ : ι ⊕ κ => ℝ) (.inl i)).smulRight (gradient (h i) x)) +
    ∑ j, (PiLp.proj 2 (fun _ : ι ⊕ κ => ℝ) (.inr j)).smulRight (gradient (g j) x)

omit [FiniteDimensional ℝ E] in
private theorem multiplierLinearPart_apply (h : ι → E → ℝ) (g : κ → E → ℝ) (x : E) (p : M) :
    multiplierLinearPart h g x p =
      (∑ i, p (.inl i) • gradient (h i) x) + ∑ j, p (.inr j) • gradient (g j) x := by
  simp only [multiplierLinearPart, add_apply, sum_apply, smulRight_apply]
  rfl

private theorem differentiableAt_multiplierLinearPart {h : ι → E → ℝ} {g : κ → E → ℝ} {a : E}
    (hh : ∀ i, ContDiffAt ℝ 2 (h i) a) (hg : ∀ j, ContDiffAt ℝ 2 (g j) a) :
    DifferentiableAt ℝ (multiplierLinearPart h g) a := by
  have hgrad (f : E → ℝ) (hf : ContDiffAt ℝ 2 f a) : DifferentiableAt ℝ (gradient f) a :=
    (toDual ℝ E).symm.toContinuousLinearMap.differentiableAt.comp a
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one)
  have hrow (f : E → ℝ) (hf : ContDiffAt ℝ 2 f a) (i : ι ⊕ κ) :
      DifferentiableAt ℝ (fun x => (PiLp.proj 2 (fun _ : ι ⊕ κ => ℝ) i).smulRight
        (gradient f x)) a :=
    ((smulRightL ℝ ℝ ℝ M E) (PiLp.proj 2 (fun _ : ι ⊕ κ => ℝ) i)).differentiableAt.comp a
      (hgrad f hf)
  change DifferentiableAt ℝ (fun x : E =>
    (∑ i, ((PiLp.proj 2 (fun _ : ι ⊕ κ => ℝ) (.inl i)).smulRight
      (gradient (h i) x) : M →L[ℝ] E)) +
    ∑ j, (PiLp.proj 2 (fun _ : ι ⊕ κ => ℝ) (.inr j)).smulRight (gradient (g j) x)) a
  apply DifferentiableAt.fun_add
  · exact DifferentiableAt.fun_sum fun i _ => hrow (h i) (hh i) (.inl i)
  · exact DifferentiableAt.fun_sum fun j _ => hrow (g j) (hg j) (.inr j)

private def euclideanSignCone (g : κ → E → ℝ) (a : E) : Set M :=
  {p | (∀ j, 0 ≤ p (.inr j)) ∧ ∀ j, j ∉ activeSet g a → p (.inr j) = 0}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ] in
private theorem polyhedral_euclideanSignCone [Finite κ] (g : κ → E → ℝ) (a : E) :
    Polyhedral (euclideanSignCone (ι := ι) g a) := by
  classical
  let I := {j : κ // j ∉ activeSet g a}
  let A (j : κ) : M →ₗ[ℝ] ℝ := PiLp.projₗ 2 (𝕜 := ℝ) (β := fun _ : ι ⊕ κ => ℝ) (.inr j)
  have he : euclideanSignCone (ι := ι) g a =
      (⋂ j : κ, {p : M | - A j p ≤ 0}) ∩ ⋂ j : I, A j.1 ⁻¹' ({0} : Set ℝ) := by
    ext p
    constructor
    · intro hp
      refine ⟨Set.mem_iInter.mpr (fun j => neg_nonpos.mpr (hp.1 j)), ?_⟩
      exact Set.mem_iInter.mpr (fun j => hp.2 j.1 j.2)
    · rintro ⟨hn, hz⟩
      exact ⟨fun j => neg_nonpos.mp (Set.mem_iInter.mp hn j),
        fun j hj => Set.mem_iInter.mp hz ⟨j, hj⟩⟩
  rw [he]
  exact (polyhedral_iInter fun j => polyhedral_halfSpace (-A j) 0).inter
    (polyhedral_iInter fun j => (polyhedral_singleton 0).comap (A j.1))

omit [FiniteDimensional ℝ E] in
private theorem kktMultiplierSet_eq_fiber {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    {a : E} (ha : a ∈ feasible h g) :
    kktMultiplierSet_6_2 F h g a =
      {p ∈ euclideanSignCone g a | multiplierLinearPart h g a p = -F a} := by
  ext p
  have hp : multiplierLinearPart h g a p =
      multiplierGradient h g a (splitMultipliers p) := by
    rw [multiplierLinearPart_apply, multiplierGradient_apply]
    rfl
  rw [show p ∈ kktMultiplierSet_6_2 F h g a ↔
    IsVIKKTPoint F h g a (splitMultipliers p).1 (splitMultipliers p).2 from Iff.rfl]
  rw [isVIKKTPoint_iff_multiplierGradient ha]
  simp only [Set.mem_ofPred_eq, hp]
  rfl

/-- The multiplier set at a feasible point is a polyhedral fiber of the
linear stationarity map. -/
theorem polyhedral_kktMultiplierSet_6_2 {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    {a : E} (ha : a ∈ feasible h g) : Polyhedral (kktMultiplierSet_6_2 F h g a) := by
  rw [kktMultiplierSet_eq_fiber ha]
  exact (polyhedral_euclideanSignCone g a).inter
    ((polyhedral_singleton (-F a)).comap (multiplierLinearPart h g a).toLinearMap)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [Fintype ι] [Fintype κ] in
private theorem exists_pos_inactive_margin [Finite κ] {h : ι → E → ℝ} {g : κ → E → ℝ} {a : E}
    (ha : a ∈ feasible h g) (hg : ∀ j, ContinuousAt (g j) a) :
    ∃ τ > (0 : ℝ), ∀ x r, ‖x - a‖ < τ → |r| < τ →
      ∀ j ∉ activeSet g a, r < -g j x := by
  have he : ∀ᶠ z : E × ℝ in 𝓝 (a, 0), ∀ j ∉ activeSet g a, z.2 < -g j z.1 := by
    refine eventually_all.mpr fun j => eventually_imp_distrib_left.mpr fun hj => ?_
    have hj₀ : g j a < 0 := lt_of_le_of_ne (ha.2 j) (fun he => hj (mem_activeSet.mpr he))
    have hc : ContinuousAt (fun z : E × ℝ => -g j z.1) (a, 0) :=
      ((hg j).comp' (continuousAt_fst (p := (a, (0 : ℝ))))).neg
    exact continuousAt_snd.eventually_lt hc (neg_pos.mpr hj₀)
  obtain ⟨τ, hτ, h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨τ, hτ, fun x r hx hr => h (y := (x, r)) ?_⟩
  rw [Prod.dist_eq, dist_eq_norm, dist_zero_right, Real.norm_eq_abs, max_lt_iff]
  exact ⟨hx, hr⟩

omit [FiniteDimensional ℝ E] in
private theorem exists_signCorrection {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    {a x : E} (p : M)
    (hs : ∀ j ∉ activeSet g a, kktResidual_6_2 F h g x p < -g j x) :
    ∃ q ∈ euclideanSignCone g a, ‖q - p‖ ≤ kktResidual_6_2 F h g x p := by
  let r (j : κ) := min (p (.inr j)) (-g j x)
  let v : EuclideanSpace ℝ κ := WithLp.toLp 2 r
  let w : M := WithLp.toLp 2 (Sum.elim (fun _ => 0) r)
  let q := p - w
  have hv : ‖v‖ ≤ kktResidual_6_2 F h g x p := by
    unfold kktResidual_6_2
    exact le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨q, ⟨fun j => ?_, fun j hj => ?_⟩, ?_⟩
  · change 0 ≤ p (.inr j) - r j
    exact sub_nonneg.mpr (min_le_left _ _)
  · change p (.inr j) - r j = 0
    have hr : r j ≤ kktResidual_6_2 F h g x p :=
      (le_abs_self (r j)).trans ((PiLp.norm_apply_le v j).trans hv)
    have hmin : r j = p (.inr j) :=
      (min_choice _ _).resolve_right ((hr.trans_lt (hs j hj)).ne)
    rw [hmin, sub_self]
  · have hwv : ‖w‖ = ‖v‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [w, v]
    simpa only [q, sub_sub_cancel_left, norm_neg, hwv] using hv

set_option maxHeartbeats 2000000 in
-- Combine the local derivative estimates and the multiplier fiber estimates.
/-- The full local KKT error bound of Proposition 6.2.7 of [facchinei2003finite].
The primal error and the Euclidean distance to the base-point multiplier set
are controlled by the same residual. -/
theorem proposition_6_2_7 {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {a : E}
    (hKKT : ∃ μ lam, IsVIKKTPoint F h g a μ lam)
    (hq : IsMFCQPoint h g a)
    (hF : DifferentiableAt ℝ F a) (hh : ∀ i, ContDiffAt ℝ 2 (h i) a)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) a)
    (hR : ∀ μ lam, IsVIKKTPoint F h g a μ lam →
      ∀ d, IsVariationalInequalitySolution (fderiv ℝ (fun y => vectorLagrangian F h g y μ lam) a)
        0 0 (criticalConeAt (feasible h g) a (-F a)) d → d = 0) :
    ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x p,
      ‖x - a‖ + infDist p (kktMultiplierSet_6_2 F h g a) ≤ ε →
        ‖x - a‖ + infDist p (kktMultiplierSet_6_2 F h g a) ≤ c * kktResidual_6_2 F h g x p := by
  classical
  let A := multiplierLinearPart h g
  let D := kktMultiplierSet_6_2 F h g a
  let S := euclideanSignCone (ι := ι) g a
  have hD : D = {p ∈ S | A a p = -F a} := kktMultiplierSet_eq_fiber hq.1
  have hDne : D.Nonempty := by
    obtain ⟨μ, lam, hp⟩ := hKKT
    exact ⟨splitMultipliers.symm (μ, lam), by
      change IsVIKKTPoint F h g a (splitMultipliers (splitMultipliers.symm (μ, lam))).1
        (splitMultipliers (splitMultipliers.symm (μ, lam))).2
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp⟩
  have hh₁ (i : ι) : ContDiffAt ℝ 1 (h i) a := (hh i).of_le (by norm_num)
  have hg₁ (j : κ) : ContDiffAt ℝ 1 (g j) a := (hg j).of_le (by norm_num)
  have hAb := hq.isAbadiePoint (fun i => (hh₁ i).hasStrictFDerivAt_fderiv one_ne_zero)
    (fun j => (hg₁ j).differentiableAt one_ne_zero)
  obtain ⟨B₀, hB₀, hmult⟩ := hq.eventually_mfcq_and_kktMultiplierSet_bounded hh₁ hg₁
    hF.continuousAt.continuousWithinAt
  let B := ‖(splitMultipliers (ι := ι) (κ := κ)).symm.toContinuousLinearMap‖ * B₀ + 2
  have hB : 0 < B := by dsimp only [B]; positivity
  have hbounded : ∀ p ∈ D, ‖p‖ ≤ B - 2 := by
    intro p hp
    have hp' : IsVIKKTPoint F h g a (splitMultipliers p).1 (splitMultipliers p).2 := hp
    have hpB := hmult.self_of_nhds.2.2 (splitMultipliers p) hp'
    have he := (splitMultipliers (ι := ι) (κ := κ)).symm.toContinuousLinearMap.le_opNorm
      (splitMultipliers p)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at he
    have := he.trans (mul_le_mul_of_nonneg_left hpB (norm_nonneg _))
    dsimp only [B]
    linarith only [this]
  obtain ⟨c₀, hc₀, δ, hδ, hprimal⟩ := proposition_6_2_7_primal hq.1 hAb hF hh hg hR B
  obtain ⟨L, hL, hHoffman⟩ :=
    Polyhedral.exists_pos_exists_mem_fiber_dist_le (polyhedral_euclideanSignCone g a) (A a)
  obtain ⟨τ, hτ, hInactive⟩ := exists_pos_inactive_margin hq.1 (fun j => (hg j).continuousAt)
  obtain ⟨C_F, hC_F, hFn⟩ := hF.isBigO_sub.exists_pos
  obtain ⟨C_A, hC_A, hAn⟩ := (differentiableAt_multiplierLinearPart hh hg).isBigO_sub.exists_pos
  obtain ⟨ρ, hρ, hlocal⟩ := Metric.eventually_nhds_iff.mp (hFn.bound.and hAn.bound)
  let ε := min (1 / 2) (min (δ / 2) (min (τ / 2) (ρ / 2)))
  have hε₁ : ε ≤ 1 / 2 := min_le_left _ _
  have hεδ : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hετ : ε ≤ τ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hερ : ε ≤ ρ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let c := 1 + c₀ + L * (1 + ‖A a‖ + (C_F + C_A * B) * c₀)
  have hc : 1 ≤ c := by
    have hterm : 0 ≤ L * (1 + ‖A a‖ + (C_F + C_A * B) * c₀) := by positivity
    dsimp only [c]
    linarith only [hterm, hc₀]
  refine ⟨c, zero_lt_one.trans_le hc, ε, by dsimp only [ε]; positivity, fun x p hclose => ?_⟩
  change ‖x - a‖ + infDist p D ≤ ε at hclose
  change ‖x - a‖ + infDist p D ≤ c * kktResidual_6_2 F h g x p
  let r := kktResidual_6_2 F h g x p
  have hr : 0 ≤ r := by dsimp only [r, kktResidual_6_2]; positivity
  change ‖x - a‖ + infDist p D ≤ c * r
  have hxε : ‖x - a‖ ≤ ε := le_trans (le_add_of_nonneg_right infDist_nonneg) hclose
  have hxδ : ‖x - a‖ ≤ δ := (hxε.trans hεδ).trans (half_le_self hδ.le)
  by_cases hsmall : r < τ
  · obtain ⟨q, hqS, hqp⟩ := exists_signCorrection p
      (hInactive x r ((hxε.trans hετ).trans_lt (half_lt_self hτ))
        (by simpa only [abs_of_nonneg hr] using hsmall))
    have hpB : ‖p‖ ≤ B := by
      have hdist : infDist p D < 1 := by linarith only [norm_nonneg (x - a), hclose, hε₁]
      obtain ⟨v, hv, hdistv⟩ := (infDist_lt_iff hDne).mp hdist
      rw [dist_eq_norm] at hdistv
      have hn := norm_add_le (p - v) v
      rw [sub_add_cancel] at hn
      linarith only [hn, hdistv, hbounded v hv]
    have hpr := hprimal x p hxδ hpB
    obtain ⟨hFx, hAx⟩ := hlocal (y := x) (by
      rw [dist_eq_norm]
      exact (hxε.trans hερ).trans_lt (half_lt_self hρ))
    change ‖F x - F a‖ ≤ C_F * ‖x - a‖ at hFx
    change ‖A x - A a‖ ≤ C_A * ‖x - a‖ at hAx
    have hstat : ‖F x + A x p‖ ≤ r := by
      have he : F x + A x p =
          vectorLagrangian F h g x (fun i => p (.inl i)) (fun j => p (.inr j)) := by
        simp only [A, multiplierLinearPart_apply, vectorLagrangian, add_assoc]
      rw [he]
      dsimp only [r, kktResidual_6_2]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
    have h₁ : ‖(A a - A x) p‖ ≤ C_A * ‖x - a‖ * B := by
      apply (le_opNorm _ _).trans
      rw [norm_sub_rev]
      exact mul_le_mul hAx hpB (norm_nonneg _) (mul_nonneg hC_A.le (norm_nonneg _))
    have h₂ : ‖A a (q - p)‖ ≤ ‖A a‖ * r :=
      (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hqp (norm_nonneg _))
    have hLq : ‖A a q - -F a‖ ≤ (1 + ‖A a‖) * r + (C_F + C_A * B) * ‖x - a‖ := by
      have hid : A a q - -F a =
          (F x + A x p) + (F a - F x) + (A a - A x) p + A a (q - p) := by
        rw [sub_apply, map_sub]
        abel
      have hFx' : ‖F a - F x‖ ≤ C_F * ‖x - a‖ := by rwa [norm_sub_rev]
      rw [hid]
      calc
        _ ≤ ‖F x + A x p‖ + ‖F a - F x‖ + ‖(A a - A x) p‖ + ‖A a (q - p)‖ :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        _ ≤ _ := by nlinarith only [hstat, hFx', h₁, h₂]
    obtain ⟨v, hv, hstatv, hdist⟩ := hHoffman (-F a) (hD ▸ hDne) q hqS
    have hvD : v ∈ D := hD.symm ▸ (show v ∈ {p ∈ S | A a p = -F a} from ⟨hv, hstatv⟩)
    have hdist' : infDist p D ≤ r + L * ‖A a q - -F a‖ := by
      apply (infDist_le_dist_of_mem hvD).trans ((dist_triangle p q v).trans ?_)
      rw [dist_eq_norm p q, norm_sub_rev]
      exact add_le_add hqp hdist
    have hx := hpr
    change ‖x - a‖ ≤ c₀ * r at hx
    have hmul : (C_F + C_A * B) * ‖x - a‖ ≤ (C_F + C_A * B) * (c₀ * r) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    have hb := mul_le_mul_of_nonneg_left (hLq.trans (add_le_add le_rfl hmul)) hL.le
    dsimp only [c]
    nlinarith only [hx, hdist', hb]
  · have hτr := le_of_not_gt hsmall
    exact hclose.trans ((hετ.trans ((half_le_self hτ.le).trans hτr)).trans
      (le_mul_of_one_le_left hr hc))

end FacchineiPang.Chapter06
