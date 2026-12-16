/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ConstraintQualification

/-!
# Stability of variational inequality multipliers

The Mangasarian–Fromovitz qualification excludes nonzero homogeneous multiplier
directions. A lower bound on normalized multipliers persists locally and yields
uniform bounds on the nearby KKT multipliers.
-/

open Set Filter InnerProductSpace
open scoped BigOperators Topology

namespace Constrained

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]

local notation "Multipliers" => ((ι → ℝ) × (κ → ℝ))

/-- The continuous linear map from a multiplier pair to its weighted combination of
the constraint gradients. -/
noncomputable def multiplierGradient (h : ι → E → ℝ) (g : κ → E → ℝ) (x : E) :
    Multipliers →L[ℝ] E :=
  (∑ i, ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))).smulRight
    (gradient (h i) x)) +
  ∑ j, ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))).smulRight
    (gradient (g j) x)

omit [FiniteDimensional ℝ E] in
/-- The multiplier gradient map evaluates to the sums of the weighted gradients. -/
theorem multiplierGradient_apply (h : ι → E → ℝ) (g : κ → E → ℝ) (x : E) (p : Multipliers) :
    multiplierGradient h g x p = (∑ i, p.1 i • gradient (h i) x) +
      ∑ j, p.2 j • gradient (g j) x := by
  simp only [multiplierGradient, add_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rfl

/-- The sign cone for multipliers has free equality coordinates, nonnegative inequality
coordinates, and zero coordinates for inactive inequalities. -/
def multiplierSignCone (g : κ → E → ℝ) (x : E) : Set Multipliers :=
  {p | (∀ j, 0 ≤ p.2 j) ∧ ∀ j, j ∉ activeSet g x → p.2 j = 0}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [Fintype ι] [Fintype κ] in
/-- The multiplier sign cone is closed. -/
theorem isClosed_multiplierSignCone (g : κ → E → ℝ) (x : E) :
    IsClosed (multiplierSignCone (ι := ι) g x) := by
  have he : multiplierSignCone (ι := ι) g x =
      ((⋂ j, {p : Multipliers | 0 ≤ p.2 j}) ∩
        ⋂ j ∉ activeSet g x, {p : Multipliers | p.2 j = 0}) := by
    ext p
    simp [multiplierSignCone]
  rw [he]
  have hc (j : κ) : Continuous (fun p : Multipliers => p.2 j) :=
    (continuous_apply j).comp continuous_snd
  exact (isClosed_iInter fun j => isClosed_le continuous_const (hc j)).inter
    (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (hc j) continuous_const)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [Fintype ι] [Fintype κ] in
/-- Nonnegative scalar multiples of sign-compatible pairs are sign-compatible. -/
theorem smul_mem_multiplierSignCone {g : κ → E → ℝ} {x : E} {p : Multipliers} {t : ℝ}
    (hp : p ∈ multiplierSignCone g x) (ht : 0 ≤ t) : t • p ∈ multiplierSignCone g x :=
  ⟨fun j => mul_nonneg ht (hp.1 j), fun j hj => by change t * p.2 j = 0; rw [hp.2 j hj, mul_zero]⟩

omit [FiniteDimensional ℝ E] in
/-- At a feasible point, KKT multipliers are the sign-compatible pairs with zero vector
Lagrangian. -/
theorem isVIKKTPoint_iff_multiplierGradient {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    {x : E} {p : Multipliers} (hx : x ∈ feasible h g) :
    IsVIKKTPoint F h g x p.1 p.2 ↔
      p ∈ multiplierSignCone g x ∧ multiplierGradient h g x p = - F x := by
  constructor
  · intro hk
    refine ⟨⟨hk.nonneg, fun _ => hk.eq_zero_of_notMem_activeSet⟩, ?_⟩
    have hs := (isVIKKTPoint_iff.mp hk).2.1
    rw [multiplierGradient_apply]
    exact eq_neg_of_add_eq_zero_left
      (by simpa only [vectorLagrangian, add_assoc, add_comm, add_left_comm] using hs)
  · rintro ⟨hp, hstat⟩
    refine isVIKKTPoint_iff.mpr ⟨hx, ?_, hp.1, fun j => ?_⟩
    · rw [vectorLagrangian, add_assoc, ← multiplierGradient_apply, hstat, add_neg_cancel]
    · by_cases hj : j ∈ activeSet g x
      · rw [mem_activeSet.mp hj, mul_zero]
      · rw [hp.2 j hj, zero_mul]

/-- Mangasarian–Fromovitz at a feasible point rules out nonzero sign-compatible pairs
with zero multiplier gradient, and conversely. -/
theorem isMFCQPoint_iff_multiplierGradient {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E}
    (hx : x ∈ feasible h g) :
    IsMFCQPoint h g x ↔
      ∀ p ∈ multiplierSignCone g x, multiplierGradient h g x p = 0 → p = (0 : Multipliers) := by
  classical
  let := Fintype.ofFinite (activeSet g x)
  change IsSMFCQPoint h g x 0 ↔ _
  rw [isSMFCQPoint_iff hx (lam := 0) (by simp) (by simp)]
  constructor
  · intro hq p hp hzero
    let c : ι ⊕ activeSet g x → ℝ := Sum.elim p.1 (fun j => p.2 j)
    have hs : ∑ i, c i • activeGradientFamily h g x i = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [c, activeGradientFamily, Sum.elim_inl, Sum.elim_inr]
      rw [← sum_eq_sum_activeSet (F := fun j => p.2 j • gradient (g j) x)
        (fun j hj => by rw [hp.2 j hj, zero_smul]), ← multiplierGradient_apply, hzero]
    have hsign : ∀ i ∈ zeroMultiplierIndices (0 : κ → ℝ), 0 ≤ c i := by
      rintro (i | j) hi
      · exact hi.elim
      · exact hp.1 j
    have hz := hq c hsign hs
    refine Prod.ext (funext fun i => hz (.inl i)) (funext fun j => ?_)
    by_cases hj : j ∈ activeSet g x
    · exact hz (.inr ⟨j, hj⟩)
    · exact hp.2 j hj
  · intro hq c hc hs
    let p : Multipliers := (fun i => c (.inl i),
      Function.extend Subtype.val (fun j : activeSet g x => c (.inr j)) 0)
    have hactive (j : activeSet g x) : p.2 j = c (.inr j) := by
      change Function.extend Subtype.val (fun j : activeSet g x => c (.inr j)) 0 j = _
      exact Subtype.val_injective.extend_apply _ _ j
    have hinactive (j : κ) (hj : j ∉ activeSet g x) : p.2 j = 0 := by
      change Function.extend Subtype.val (fun j : activeSet g x => c (.inr j)) 0 j = 0
      rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨j', hj'⟩, rfl⟩; exact hj hj')]
      rfl
    have hsign : p ∈ multiplierSignCone g x := by
      refine ⟨fun j => ?_, hinactive⟩
      by_cases hj : j ∈ activeSet g x
      · rw [hactive ⟨j, hj⟩]
        exact hc (.inr ⟨j, hj⟩) rfl
      · rw [hinactive j hj]
    have hzero : multiplierGradient h g x p = 0 := by
      rw [multiplierGradient_apply]
      change (∑ i, c (.inl i) • gradient (h i) x) +
        ∑ j, Function.extend Subtype.val (fun j : activeSet g x => c (.inr j)) 0 j •
          gradient (g j) x = 0
      rw [sum_extend_activeSet_smul]
      simpa only [Fintype.sum_sum_type, activeGradientFamily, Sum.elim_inl, Sum.elim_inr] using hs
    have hz := hq p hsign hzero
    rintro (i | j)
    · exact congrFun (congrArg Prod.fst hz) i
    · rw [← hactive j]
      exact congrFun (congrArg Prod.snd hz) j.1

/-- If the derivative gradients are continuous at an MFCQ point, the multiplier gradient
has a uniform lower bound on the sign cone fixed at that point, for nearby primal
vectors. Compactness of the normalized sign cone gives a uniform positive margin. -/
theorem IsMFCQPoint.eventually_multiplierGradient_lower_bound
    {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E} (hq : IsMFCQPoint h g x)
    (hh : ∀ i, ContinuousAt (gradient (h i)) x) (hg : ∀ j, ContinuousAt (gradient (g j)) x) :
    ∃ ε > 0, ∀ᶠ y in 𝓝 x, ∀ p ∈ multiplierSignCone g x,
      ε * ‖p‖ ≤ ‖multiplierGradient h g y p‖ := by
  let C := multiplierSignCone (ι := ι) g x
  let U := Metric.sphere (0 : Multipliers) 1 ∩ C
  have hU : IsCompact U := (isCompact_sphere (0 : Multipliers) 1).inter_right
    (isClosed_multiplierSignCone g x)
  have hUpos (p : Multipliers) (hp : p ∈ U) : 0 < ‖multiplierGradient h g x p‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hp0 := (isMFCQPoint_iff_multiplierGradient hq.1).mp hq p hp.2 hz
    have hp1 : ‖p‖ = 1 := by simpa using hp.1
    simp [hp0] at hp1
  have hcont (p : Multipliers) :
      ContinuousAt (fun q : E × Multipliers => ‖multiplierGradient h g q.1 q.2‖) (x, p) := by
    simp only [multiplierGradient_apply]
    have hc (i : ι) : Continuous (fun q : E × Multipliers => q.2.1 i) := by fun_prop
    have hd (j : κ) : Continuous (fun q : E × Multipliers => q.2.2 j) := by fun_prop
    have hfst : ContinuousAt (fun q : E × Multipliers => q.1) (x, p) := continuousAt_fst
    have hs1 : Tendsto (fun q : E × Multipliers => ∑ i, q.2.1 i • gradient (h i) q.1) (𝓝 (x, p))
        (𝓝 (∑ i, p.1 i • gradient (h i) x)) :=
      tendsto_finsetSum (f := fun i (q : E × Multipliers) => q.2.1 i • gradient (h i) q.1)
        Finset.univ fun i _ => ((hc i).continuousAt.smul
          (ContinuousAt.comp (g := gradient (h i)) (f := fun q : E × Multipliers => q.1)
            (x := (x, p)) (hh i) hfst)).tendsto
    have hs2 : Tendsto (fun q : E × Multipliers => ∑ j, q.2.2 j • gradient (g j) q.1) (𝓝 (x, p))
        (𝓝 (∑ j, p.2 j • gradient (g j) x)) :=
      tendsto_finsetSum (f := fun j (q : E × Multipliers) => q.2.2 j • gradient (g j) q.1)
        Finset.univ fun j _ => ((hd j).continuousAt.smul
          (ContinuousAt.comp (g := gradient (g j)) (f := fun q : E × Multipliers => q.1)
            (x := (x, p)) (hg j) hfst)).tendsto
    exact (hs1.add hs2).norm
  obtain ⟨ε, hε, hb⟩ : ∃ ε > 0, ∀ p ∈ U, ε < ‖multiplierGradient h g x p‖ := by
    by_cases hn : U.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hU.exists_isMinOn hn
        (multiplierGradient h g x).continuous.norm.continuousOn
      refine ⟨‖multiplierGradient h g x p‖ / 2, div_pos (hUpos p hp) (by norm_num), fun q hq => ?_⟩
      exact (half_lt_self (hUpos p hp)).trans_le (hmin hq)
    · exact ⟨1, zero_lt_one, fun p hp => (hn ⟨p, hp⟩).elim⟩
  have hev := hU.eventually_forall_of_forall_eventually (P := fun y p =>
    ε < ‖multiplierGradient h g y p‖) (fun p hp =>
      continuousAt_const.eventually_lt (hcont p) (hb p hp))
  refine ⟨ε, hε, hev.mono fun y hy p hp => ?_⟩
  by_cases hp0 : p = 0
  · simp [hp0]
  have hu : (‖p‖⁻¹ : ℝ) • p ∈ U := by
    refine ⟨?_, smul_mem_multiplierSignCone hp (inv_nonneg.mpr (norm_nonneg _))⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0)]
  have hle := (hy _ hu).le
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    ← div_eq_inv_mul] at hle
  exact (le_div_iff₀ (norm_pos_iff.mpr hp0)).mp hle

/-- Near an MFCQ point, the active constraint set can only shrink. The derivative
lower bound gives MFCQ at nearby feasible points and a bound on all the nearby
multipliers of variational inequality solutions. -/
theorem IsMFCQPoint.eventually_mfcq_and_kktMultiplierSet_bounded
    {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E} (hq : IsMFCQPoint h g x)
    (hh : ∀ i, ContDiffAt ℝ 1 (h i) x) (hg : ∀ j, ContDiffAt ℝ 1 (g j) x)
    (hF : ContinuousWithinAt F (feasible h g) x) :
    ∃ c > 0, ∀ᶠ y in 𝓝 x, (y ∈ feasible h g → IsMFCQPoint h g y) ∧
      (IsVariationalInequalitySolution F 0 0 (feasible h g) y →
        ∃ (p : Multipliers), IsVIKKTPoint F h g y p.1 p.2) ∧
      ∀ p : Multipliers, IsVIKKTPoint F h g y p.1 p.2 → ‖p‖ ≤ c := by
  have hgrad (f : E → ℝ) (hf : ContDiffAt ℝ 1 f x) : ContinuousAt (gradient f) x :=
    (toDual ℝ E).symm.continuous.continuousAt.comp (hf.continuousAt_fderiv one_ne_zero)
  obtain ⟨ε, hε, hbound⟩ := hq.eventually_multiplierGradient_lower_bound
    (fun i => hgrad _ (hh i)) (fun j => hgrad _ (hg j))
  have hactive : ∀ᶠ y in 𝓝 x, activeSet g y ⊆ activeSet g x := by
    have hinactive : ∀ᶠ y in 𝓝 x, ∀ j, j ∉ activeSet g x → g j y < 0 := by
      refine eventually_all.mpr (fun j => eventually_imp_distrib_left.mpr ?_)
      intro hji
      exact (hg j).continuousAt.eventually_lt continuousAt_const (lt_of_le_of_ne (hq.1.2 j) hji)
    exact hinactive.mono fun y hy j hj =>
      not_not.mp fun hj' => (hy j hj').ne (mem_activeSet.mp hj)
  have hnorm : ∀ᶠ y in 𝓝 x, y ∈ feasible h g → ‖F y‖ < ‖F x‖ + 1 := by
    exact eventually_nhdsWithin_iff.mp (hF.norm.tendsto.eventually_lt_const (by linarith))
  have hhnear : ∀ᶠ y in 𝓝 x, ∀ i, ContDiffAt ℝ 1 (h i) y :=
    eventually_all.mpr fun i => (hh i).eventually (by decide)
  have hgnear : ∀ᶠ y in 𝓝 x, ∀ j, ContDiffAt ℝ 1 (g j) y :=
    eventually_all.mpr fun j => (hg j).eventually (by decide)
  refine ⟨(‖F x‖ + 1) / ε, by positivity, ?_⟩
  filter_upwards [hactive, hbound, hnorm, hhnear, hgnear] with y hy hby hny hhy hgy
  have hC (p : Multipliers) (hp : p ∈ multiplierSignCone g y) :
      p ∈ multiplierSignCone g x := ⟨hp.1, fun j hj => hp.2 j fun hj' => hj (hy hj')⟩
  have hmq (hyfeas : y ∈ feasible h g) : IsMFCQPoint h g y := by
    apply (isMFCQPoint_iff_multiplierGradient hyfeas).mpr
    intro p hp hz
    have hpε := hby p (hC p hp)
    rw [hz, norm_zero] at hpε
    by_contra hp0
    exact (not_lt_of_ge hpε) (mul_pos hε (norm_pos_iff.mpr hp0))
  refine ⟨hmq, fun hsol => ?_, fun p hp => ?_⟩
  · have hyfeas := (isVariationalInequalitySolution_zero_zero_iff.mp hsol).1
    obtain ⟨μ, lam, hkl⟩ := exists_viKKTPoint_of_isAbadiePoint hsol
      ((hmq hyfeas).isAbadiePoint
        (fun i => (hhy i).hasStrictFDerivAt_fderiv one_ne_zero)
        (fun j => (hgy j).differentiableAt one_ne_zero))
    exact ⟨(μ, lam), hkl⟩
  · have ⟨hpc, hstat⟩ := (isVIKKTPoint_iff_multiplierGradient hp.mem_feasible).mp hp
    have hle := hby p (hC p hpc)
    rw [hstat, norm_neg] at hle
    exact (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hle.trans (hny hp.mem_feasible).le)

/-- At a variational inequality solution, Mangasarian–Fromovitz is equivalent to
existence and boundedness of the multiplier set. -/
theorem isMFCQPoint_iff_kktMultiplierSet_nonempty_bounded
    {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E}
    (hs : IsVariationalInequalitySolution F 0 0 (feasible h g) x)
    (hh : ∀ i, ContDiffAt ℝ 1 (h i) x) (hg : ∀ j, ContDiffAt ℝ 1 (g j) x)
    (hF : ContinuousWithinAt F (feasible h g) x) :
    let M := {p : Multipliers | IsVIKKTPoint F h g x p.1 p.2}
    IsMFCQPoint h g x ↔ M.Nonempty ∧ Bornology.IsBounded M := by
  dsimp only
  refine ⟨fun hq => ?_, fun ⟨⟨p, hp⟩, hb⟩ => ?_⟩
  · obtain ⟨c, _, he⟩ := hq.eventually_mfcq_and_kktMultiplierSet_bounded hh hg hF
    have he' := he.self_of_nhds
    exact ⟨he'.2.1 hs, isBounded_iff_forall_norm_le.mpr ⟨c, he'.2.2⟩⟩
  · have hx := (isVariationalInequalitySolution_zero_zero_iff.mp hs).1
    apply (isMFCQPoint_iff_multiplierGradient hx).mpr
    intro d hd hd0
    by_contra hne
    have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hne
    obtain ⟨R, hR, hRbound⟩ := hb.exists_pos_norm_le
    let t := (R + ‖p‖ + 1) / ‖d‖
    have ht : 0 ≤ t := by dsimp only [t]; positivity
    have ⟨hpc, hps⟩ := (isVIKKTPoint_iff_multiplierGradient hx).mp hp
    have htc := smul_mem_multiplierSignCone hd ht
    have hp' : IsVIKKTPoint F h g x (p + t • d).1 (p + t • d).2 := by
      apply (isVIKKTPoint_iff_multiplierGradient hx).mpr
      refine ⟨⟨fun j => add_nonneg (hpc.1 j) (htc.1 j), fun j hj => ?_⟩, ?_⟩
      · change p.2 j + (t • d).2 j = 0
        rw [hpc.2 j hj, htc.2 j hj, add_zero]
      · rw [map_add, map_smul, hd0, smul_zero, add_zero, hps]
    have hub := norm_sub_le (p + t • d) p
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hub
    dsimp only [t] at hub
    rw [div_mul_cancel₀ _ hnorm.ne'] at hub
    have hR' := hRbound (p + t • d) hp'
    linarith

end Constrained
