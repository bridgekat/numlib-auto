/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Set.RelativeInterior.CoordinateFace
import Numlib.Analysis.SpecialFunctions.Log.CenteredPotential
import Numlib.Optimization.InteriorPoint.AffineScaling.Convergence
import NumlibSurface.Texts.Ye.Chapter04.Section06

/-!
# Ye, Section 4.6: Convergence of affine scaling

In [ye1997interior], for a long-step fraction at most $2/3$, the primal affine-scaling limit belongs
to the relative interior of the primal optimal face. The proof uses the zero-support logarithmic
potential and the objective-error bound on the normalized scaled residual.

## Main results

* Theorem 4.25, `Ye.theorem_4_25`, gives a strict eventual decrease of the potential if the limit
  lies outside the relative interior of the optimal face.
* Theorem 4.26, `Ye.theorem_4_26`, uses the gap-ratio bound to rule out that alternative.
-/

open Matrix Filter Set Topology

namespace Ye

open InteriorPoint

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem mem_intrinsicInterior_primalOptimal_of_strictlyComplementary
    (P : LinearProgram m n) {x : n → ℝ} {y : m → ℝ}
    (hbar : x ∈ P.primalFeasible)
    (hfit : ∀ i, 0 < x i → (P.Aᵀ *ᵥ y) i = P.c i)
    (hpos : ∀ i, x i = 0 → (P.Aᵀ *ᵥ y) i < P.c i) :
    x ∈ intrinsicInterior ℝ P.primalOptimal := by
  let s := P.c - P.Aᵀ *ᵥ y
  have hs0 (i : n) (hi : 0 < x i) : s i = 0 := by simp [s, Pi.sub_apply, hfit i hi]
  have hspos (i : n) (hi : x i = 0) : 0 < s i := sub_pos.mpr (hpos i hi)
  have hxs (i : n) : x i = 0 ∨ 0 < x i := (eq_or_lt_of_le (hbar.2 i)).imp Eq.symm id
  have hpair : P.strictlyComplementary x (y, s) := by
    refine ⟨hbar, P.mem_dualFeasible.mpr ⟨add_sub_cancel _ _, fun i => ?_⟩, ?_, ?_⟩
    · rcases hxs i with hi | hi
      · exact (hspos i hi).le
      · simp [hs0 i hi]
    · intro i
      rcases hxs i with hi | hi
      · simp [hi]
      · simp [hs0 i hi]
    · intro i
      rcases hxs i with hi | hi
      · simpa only [hi, zero_add] using hspos i hi
      · simpa only [hs0 i hi, add_zero] using hi
  let L : AffineSubspace ℝ (n → ℝ) :=
    { carrier := {u | P.A *ᵥ u = P.b}
      smul_vsub_vadd_mem' := by
        intro a p q r hp hq hr
        change P.A *ᵥ p = P.b at hp
        change P.A *ᵥ q = P.b at hq
        change P.A *ᵥ r = P.b at hr
        change P.A *ᵥ (a • (p - q) + r) = P.b
        rw [mulVec_add, mulVec_smul, mulVec_sub, hp, hq, hr, sub_self, smul_zero, zero_add] }
  have hset : {u ∈ (L : Set (n → ℝ)) | 0 ≤ u ∧ ∀ i, x i = 0 → u i = 0} =
      P.primalOptimalFace {i | 0 < s i} := by
    ext u
    change (P.A *ᵥ u = P.b ∧ 0 ≤ u ∧ ∀ i, x i = 0 → u i = 0) ↔
      (u ∈ P.primalFeasible ∧ ∀ i, 0 < s i → u i = 0)
    rw [P.mem_primalFeasible, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun hu i hi => ?_, fun hu i hi => hu i (hspos i hi)⟩
    rcases hxs i with hzero | hpositive
    · exact hu i hzero
    · exact (lt_irrefl (0 : ℝ) (hs0 i hpositive ▸ hi)).elim
  rw [P.primalOptimal_eq_face_of_strictlyComplementary hpair, ← hset]
  exact L.mem_intrinsicInterior_nonnegative_support hbar.1 hbar.2

private theorem affineScalingStep_potential_change [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (Z : Finset n) (α : ℝ) (x xbar : n → ℝ)
    (hx : ∀ i, 0 < x i) (hα : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ⨆ i, affineScalingResidual P.A P.c x i)
    (hgap : 0 < P.c ⬝ᵥ (x - xbar))
    (hgapNext : 0 < P.c ⬝ᵥ (affineScalingStep P.A P.c α x - xbar)) :
    let p := affineScalingResidual P.A P.c x
    let ρ := ⨆ i, p i
    let h := P.c ⬝ᵥ (x - xbar)
    let v := normalizedAffineScalingResidual P.A P.c x xbar
    let scale := α / (ρ / h)
    let b := scale * ∑ i, v i ^ 2
    let t := fun i => scale * v i
    b < 1 ∧ (∀ i, t i ≤ α) ∧
      definition_4_1 P Z (affineScalingStep P.A P.c α x) (P.primalObjective xbar) -
          definition_4_1 P Z x (P.primalObjective xbar) =
        (Z.card : ℝ) * Real.log (1 - b) - ∑ i ∈ Z, Real.log (1 - t i) := by
  let p := affineScalingResidual P.A P.c x
  let ρ := ⨆ i, p i
  let h := P.c ⬝ᵥ (x - xbar)
  let v := normalizedAffineScalingResidual P.A P.c x xbar
  let scale := α / (ρ / h)
  let b := scale * ∑ i, v i ^ 2
  let t := fun i => scale * v i
  let xNext := affineScalingStep P.A P.c α x
  have hρ₀ : ρ ≠ 0 := hρ.ne'
  have hh₀ : h ≠ 0 := hgap.ne'
  have ht (i : n) : t i = α / ρ * p i := by
    change α / (ρ / h) * (p i / h) = _
    field_simp [hρ₀, hh₀]
  have htα (i : n) : t i ≤ α := by
    rw [ht]
    calc
      α / ρ * p i ≤ α / ρ * ρ :=
        mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range p).bddAbove i)
          (div_nonneg hα.le hρ.le)
      _ = α := div_mul_cancel₀ _ hρ.ne'
  have hcoord (i : n) : xNext i = x i * (1 - t i) := by
    dsimp only [xNext, affineScalingStep, affineScalingDirection]
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, ht]
    ring
  have hb : h * b = α / ρ * ‖WithLp.toLp 2 p‖ ^ 2 := by
    change h * (α / (ρ / h) * ∑ i, (p i / h) ^ 2) = _
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div]
    field_simp [hρ₀, hh₀]
  have hupdate : P.c ⬝ᵥ (xNext - xbar) = h * (1 - b) := by
    change P.c ⬝ᵥ ((x - (α / ρ) • affineScalingDirection P.A P.c x) - xbar) = _
    rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_affineScalingDirection, mul_sub, mul_one, hb]
    dsimp only [h, p]
    rw [dotProduct_sub]
    ring
  have hb₁ : b < 1 := sub_pos.mp <|
    pos_of_mul_pos_right (hupdate ▸ hgapNext) hgap.le
  have ht₁ (i : n) : 0 < 1 - t i := sub_pos.mpr ((htα i).trans_lt hα₁)
  have hcoordlog (i : n) : Real.log (xNext i) = Real.log (x i) + Real.log (1 - t i) := by
    rw [hcoord, Real.log_mul (hx i).ne' (ht₁ i).ne']
  have hgaplog : Real.log (P.primalObjective xNext - P.primalObjective xbar) =
      Real.log (P.primalObjective x - P.primalObjective xbar) + Real.log (1 - b) := by
    simp only [LinearProgram.primalObjective, ← dotProduct_sub]
    rw [hupdate, Real.log_mul hgap.ne' (sub_pos.mpr hb₁).ne']
  refine ⟨hb₁, htα, ?_⟩
  change definition_4_1 P Z xNext (P.primalObjective xbar) -
    definition_4_1 P Z x (P.primalObjective xbar) =
      (Z.card : ℝ) * Real.log (1 - b) - ∑ i ∈ Z, Real.log (1 - t i)
  unfold definition_4_1
  rw [hgaplog]
  simp_rw [hcoordlog]
  rw [Finset.sum_add_distrib]
  ring

/-- **Theorem 4.25** of [ye1997interior]. If the limit of the long-step run is outside the
relative interior of the primal optimal face and the step fraction is at most $2/3$,
the zero-support potential decreases by at least a fixed positive amount at every
sufficiently late step. -/
theorem theorem_4_25 [DecidableEq m] [DecidableEq n] [Nonempty n]
    (P : LinearProgram m n) {α : ℝ} (hα : 0 < α) (hα₂ : α ≤ 2 / 3)
    (hP : assumption_4_1 P) {x₀ xbar : n → ℝ} (hx₀ : x₀ ∈ P.primalInterior)
    (hlim : Tendsto (fun k => WithLp.toLp 2 (affineScalingRun P α x₀ k))
      atTop (𝓝 (WithLp.toLp 2 xbar)))
    (hbad : xbar ∉ intrinsicInterior ℝ P.primalOptimal) :
    let x := affineScalingRun P α x₀
    let Z := Finset.univ.filter fun i => xbar i = 0
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℕ, ∀ k ≥ K,
      definition_4_1 P Z (x (k + 1)) (P.primalObjective xbar) -
        definition_4_1 P Z (x k) (P.primalObjective xbar) < -δ := by
  classical
  let x := affineScalingRun P α x₀
  let Z := Finset.univ.filter fun i => xbar i = 0
  let I := {i : n // xbar i = 0}
  let N : ℝ := Fintype.card I
  let h : ℕ → ℝ := fun k => P.c ⬝ᵥ (x k - xbar)
  let p : ℕ → n → ℝ := fun k => affineScalingResidual P.A P.c (x k)
  let ρ : ℕ → ℝ := fun k => ⨆ i, p k i
  let v : ℕ → n → ℝ := fun k => normalizedAffineScalingResidual P.A P.c (x k) xbar
  let r : ℕ → ℝ := fun k => ρ k / h k
  let t : ℕ → n → ℝ := fun k i => α / r k * v k i
  let a : ℕ → ℝ := fun k => (∑ i : I, t k i) / N
  let b : ℕ → ℝ := fun k => α / r k * ∑ i, v k i ^ 2
  let Δ : ℕ → ℝ := fun k => definition_4_1 P Z (x (k + 1)) (P.primalObjective xbar) -
    definition_4_1 P Z (x k) (P.primalObjective xbar)
  let G : ℕ → ℝ := fun k => -N * ((b k - a k) / (1 - a k)) +
    (∑ i : I, (t k i - a k) ^ 2) / (2 * (1 - α) * (1 - a k))
  have hα₁ : α < 1 := hα₂.trans_lt (by norm_num)
  obtain ⟨M, hM, hproof⟩ := theorem_4_22 P
  obtain ⟨_, x', hx', hx'lim, hdist⟩ := hproof hα hα₁ hP hx₀
  have heq : x' = xbar := WithLp.toLp_injective 2 (tendsto_nhds_unique hx'lim hlim)
  subst x'
  have hbar : xbar ∈ P.primalFeasible := hx'
  have hnonconst : ∃ u w, P.A *ᵥ u = P.b ∧ 0 ≤ u ∧ P.A *ᵥ w = P.b ∧ 0 ≤ w ∧
      P.c ⬝ᵥ u ≠ P.c ⬝ᵥ w := by
    obtain ⟨u, hu, w, hw, hne⟩ := hP.2
    exact ⟨u, w, hu.1, hu.2, hw.1, hw.2, hne⟩
  obtain ⟨hstrictFeasible, hanti, _⟩ := proposition_4_21 P hα hα₁ hP hx₀
  have hx (k : ℕ) : P.A *ᵥ x k = P.b ∧ ∀ i, 0 < x k i :=
    P.mem_primalInterior.mp (hstrictFeasible k)
  have hxlim : Tendsto x atTop (𝓝 xbar) := tendsto_pi_nhds.mpr fun i =>
    (PiLp.continuous_apply 2 (fun _ : n => ℝ) i).continuousAt.tendsto.comp hlim
  have hobjcont : Continuous P.primalObjective := by
    change Continuous (fun z : n → ℝ => ∑ i, P.c i * z i)
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hobjeq (k : ℕ) : h k = P.primalObjective (x k) - P.primalObjective xbar :=
    dotProduct_sub _ _ _
  have hgap (k : ℕ) : 0 < h k := by
    have hbound :
        P.primalObjective xbar ≤ P.primalObjective (x (k + 1)) :=
      le_of_tendsto (hobjcont.continuousAt.tendsto.comp hxlim) <|
        eventually_atTop.mpr ⟨k + 1, fun j hj => hanti.1.antitone hj⟩
    rw [hobjeq]
    exact sub_pos.mpr (hbound.trans_lt (hanti.1 (Nat.lt_succ_self k)))
  have hpbound (k : ℕ) : α * ‖WithLp.toLp 2 (p k)‖ ≤ h k := by
    have hstep := (affineScalingStep_properties hα hα₁ (hx k).1 (hx k).2 hnonconst hP.1).2.2.2
    have hsucc : x (k + 1) = affineScalingStep P.A P.c α (x k) :=
      affineScalingRun_succ P α x₀ k
    change α * ‖WithLp.toLp 2 (p k)‖ ≤
      P.primalObjective (x k) - P.primalObjective (affineScalingStep P.A P.c α (x k)) at hstep
    rw [← hsucc] at hstep
    linarith only [hstep, hgap (k + 1), hobjeq k, hobjeq (k + 1)]
  have hvbound (k : ℕ) (i : n) : |v k i| ≤ 1 / α := by
    have hnorm : |p k i| ≤ ‖WithLp.toLp 2 (p k)‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 (p k)) i
    change |p k i / h k| ≤ 1 / α
    rw [abs_div, abs_of_pos (hgap k), div_le_div_iff₀ (hgap k) hα, one_mul]
    exact (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hnorm hα.le :
      |p k i| * α ≤ α * ‖WithLp.toLp 2 (p k)‖).trans (hpbound k)
  have hρ (k : ℕ) : 0 < ρ k :=
    affineScalingResidual_iSup_pos (hx k).1 (hx k).2 hnonconst hP.1
  have hr (k : ℕ) : 0 < r k := div_pos (hρ k) (hgap k)
  have hrbound (k : ℕ) : r k ≤ 1 / α := by
    change ρ k / h k ≤ 1 / α
    apply (div_le_div_iff₀ (hgap k) hα).mpr
    rw [one_mul]
    apply le_trans _ (hpbound k)
    have hρnorm : ρ k ≤ ‖WithLp.toLp 2 (p k)‖ := ciSup_le fun i =>
      (le_abs_self _).trans (PiLp.norm_apply_le (WithLp.toLp 2 (p k)) i)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hρnorm hα.le
  have hvr (k : ℕ) (i : n) : v k i ≤ r k :=
    div_le_div_of_nonneg_right (le_ciSup (Set.finite_range (p k)).bddAbove i) (hgap k).le
  have hdistZ (k : ℕ) (i : n) (hi : xbar i = 0) : x k i ≤ M * h k := by
    have hi' := PiLp.norm_apply_le (WithLp.toLp 2 (x k - xbar)) i
    change |x k i - xbar i| ≤ ‖WithLp.toLp 2 (x k - xbar)‖ at hi'
    rw [hi, sub_zero, abs_of_pos ((hx k).2 i)] at hi'
    rw [hobjeq]
    exact hi'.trans (hdist k)
  obtain ⟨ybar, sbar, hdual, hcomp⟩ :=
    affineScaling_limit_exists_complementarySlacks P hα hα₁ hP hx₀ hbar hlim
  have hfit : ∃ ybar : m → ℝ, ∀ i, 0 < xbar i → (P.Aᵀ *ᵥ ybar) i = P.c i := by
    refine ⟨ybar, fun i hi => ?_⟩
    have hs := (mul_eq_zero.mp (hcomp i)).resolve_left hi.ne'
    have he := congrFun hdual i
    simpa only [Pi.add_apply, hs, add_zero] using he
  obtain ⟨_, _, hruns⟩ := lemma_4_24 P
  obtain ⟨x', _, hx'lim, hZ', _⟩ := hruns hα hα₁ hP hx₀
  have heq' : x' = xbar := WithLp.toLp_injective 2 (tendsto_nhds_unique hx'lim hlim)
  subst x'
  have hZ : Z.Nonempty := hZ'
  let : Nonempty I := by
    obtain ⟨i, hi⟩ := hZ
    exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩⟩
  have hN : 0 < N := by
    change 0 < (Fintype.card I : ℝ)
    exact_mod_cast Fintype.card_pos (α := I)
  have hN' : (Z.card : ℝ) = N :=
    congrArg Nat.cast (Fintype.card_subtype (fun i => xbar i = 0)).symm
  have hsum (f : n → ℝ) : (∑ i : I, f i) = ∑ i ∈ Z, f i := by
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  have hmean (k : ℕ) : (∑ i : I, t k i) = N * a k :=
    (mul_div_cancel₀ _ hN.ne').symm
  have hchange (k : ℕ) : b k < 1 ∧ (∀ i, t k i ≤ α) ∧
      Δ k = N * Real.log (1 - b k) - ∑ i : I, Real.log (1 - t k i) := by
    have hsucc : x (k + 1) = affineScalingStep P.A P.c α (x k) :=
      affineScalingRun_succ P α x₀ k
    have hgNext : 0 < P.c ⬝ᵥ (affineScalingStep P.A P.c α (x k) - xbar) := by
      rw [← hsucc]
      exact hgap (k + 1)
    obtain ⟨hb, ht, hΔ⟩ := affineScalingStep_potential_change
      P Z α (x k) xbar (hx k).2 hα hα₁ (hρ k) (hgap k) hgNext
    rw [← hsucc, hN', ← hsum (fun i => Real.log (1 - t k i))] at hΔ
    exact ⟨hb, ht, hΔ⟩
  have ha (k : ℕ) : a k ≤ α := by
    have hle := Finset.sum_le_sum (s := Finset.univ)
      (fun i : I => fun _ => (hchange k).2.1 i)
    rw [hmean, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hle
    exact le_of_mul_le_mul_left hle hN
  have hΔle (k : ℕ) : Δ k ≤ G k := by
    rw [(hchange k).2.2]
    exact Real.logPotential_step_le_centered (fun i : I => t k i)
      (ha k) (fun i => (hchange k).2.1 i) hα₁ (hchange k).1 (hmean k)
  change ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℕ, ∀ k ≥ K, Δ k < -δ
  by_contra! hnot
  choose j hindex hj using fun l : ℕ => hnot (1 / ((l : ℝ) + 1)) (by positivity) l
  let w : ℕ → (n → ℝ) × ℝ := fun l => (v (j l), r (j l))
  have hw (l : ℕ) : w l ∈ Metric.closedBall (0 : (n → ℝ) × ℝ) (1 / α) := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr
      (fun i => hvbound (j l) i), ?_⟩
    change |r (j l)| ≤ _
    rw [abs_of_pos (hr (j l))]
    exact hrbound (j l)
  obtain ⟨⟨vbar, rbar⟩, _, φ, hφ, hwlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hw
  let k : ℕ → ℕ := j ∘ φ
  have hklim : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun l => hindex (φ l)) hφ.tendsto_atTop
  have hvlim : Tendsto (v ∘ k) atTop (𝓝 vbar) := continuous_fst.continuousAt.tendsto.comp hwlim
  have hrlim : Tendsto (r ∘ k) atTop (𝓝 rbar) := continuous_snd.continuousAt.tendsto.comp hwlim
  obtain ⟨hzero, htotal⟩ := normalizedAffineScalingResidual_cluster P.A P.c xbar P.b
    (x ∘ k) vbar (fun l => hx (k l)) hbar.1 hbar.2 hfit
    (fun l => (hgap (k l)).ne') (hxlim.comp hklim) hvlim
  have htotal' : (∑ i : I, vbar i) = 1 := (hsum vbar).trans htotal
  have hvrbar (i : n) : vbar i ≤ rbar :=
    le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hvlim i) hrlim <|
      Eventually.of_forall fun l => hvr (k l) i
  have hrbar : 0 < rbar := by
    have hle := Finset.sum_le_sum (s := Finset.univ)
      (fun i : I => fun _ => hvrbar i)
    rw [htotal', Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hle
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hle) hN.le
  have hnu : ∃ i : I, vbar i ≠ 1 / N := by
    by_contra! huniform
    obtain ⟨y, hEq, hLt⟩ := exists_strictlyComplementary_slack_of_normalizedResidual_positive
      P.A P.c xbar (x ∘ k) vbar hM
      (fun l => (hx (k l)).2) hfit (fun l => hgap (k l))
      (fun l => hdistZ (k l)) (hxlim.comp hklim) hvlim
      (fun i hi => by rw [huniform (⟨i, hi⟩ : I)]; positivity)
    exact hbad (mem_intrinsicInterior_primalOptimal_of_strictlyComplementary P hbar hEq hLt)
  let tbar : n → ℝ := fun i => α / rbar * vbar i
  let abar := (α / rbar) / N
  let bbar := α / rbar * ∑ i : I, vbar i ^ 2
  have htl (i : n) : Tendsto (fun l => t (k l) i) atTop (𝓝 (tbar i)) :=
    ((tendsto_const_nhds (x := α)).div hrlim hrbar.ne').mul (tendsto_pi_nhds.mp hvlim i)
  have hal : Tendsto (a ∘ k) atTop (𝓝 abar) := by
    have hts : ∑ i : I, tbar i = α / rbar := by
      dsimp only [tbar]
      rw [← Finset.mul_sum, htotal', mul_one]
    have hh := (tendsto_finsetSum Finset.univ (fun i : I => fun _ => htl i)).div_const N
    change Tendsto (a ∘ k) atTop (𝓝 ((∑ i : I, tbar i) / N)) at hh
    simpa only [hts] using hh
  have habr : abar ≤ α := le_of_tendsto hal (Eventually.of_forall fun l => ha (k l))
  have hsq : (∑ i : n, vbar i ^ 2) = ∑ i : I, vbar i ^ 2 := by
    rw [hsum (fun i => vbar i ^ 2), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : xbar i = 0
    · rw [ite_eq_left hi]
    · simp only [ite_eq_right hi, hzero i (lt_of_le_of_ne (hbar.2 i) (Ne.symm hi)),
        zero_pow (by decide : 2 ≠ 0)]
  have hbl : Tendsto (b ∘ k) atTop (𝓝 bbar) := by
    have hsqLim := tendsto_finsetSum Finset.univ
      (fun i : n => fun _ => (tendsto_pi_nhds.mp hvlim i).pow 2)
    have hh := ((tendsto_const_nhds (x := α)).div hrlim hrbar.ne').mul hsqLim
    change Tendsto (b ∘ k) atTop (𝓝 (α / rbar * ∑ i, vbar i ^ 2)) at hh
    simpa only [hsq] using hh
  have hag : 0 < 1 - abar := sub_pos.mpr (habr.trans_lt hα₁)
  have hαg : 0 < 1 - α := sub_pos.mpr hα₁
  have hGl : Tendsto (G ∘ k) atTop
      (𝓝 (-N * ((bbar - abar) / (1 - abar)) +
        (∑ i : I, (tbar i - abar) ^ 2) / (2 * (1 - α) * (1 - abar)))) := by
    have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub hal
    exact (((hbl.sub hal).div hd hag.ne').const_mul (-N)).add <|
      (tendsto_finsetSum Finset.univ (fun i : I => fun _ => ((htl i).sub hal).pow 2)).div
        (hd.const_mul (2 * (1 - α))) (mul_ne_zero (by positivity) hag.ne')
  have hnegative := Real.logPotential_centered_affineScaling_bound_neg
    (fun i : I => vbar i) hrbar (fun i => hvrbar i) hα hα₂ htotal' hnu
  have hsmall : Tendsto (fun l : ℕ => -(1 / ((φ l : ℝ) + 1))) atTop (𝓝 0) := by
    have hReal : Tendsto (fun l : ℕ => (φ l : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop)
    simpa only [one_div, Pi.inv_def, neg_zero] using hReal.inv_tendsto_atTop.neg
  have hnonneg := le_of_tendsto_of_tendsto hsmall hGl <|
    Eventually.of_forall fun l => (hj (φ l)).trans (hΔle (k l))
  exact (not_lt_of_ge hnonneg hnegative)


/-- **Theorem 4.26** of [ye1997interior]. For a long-step affine-scaling fraction at most $2/3$,
the primal iterates converge to a point in the relative interior of the optimal face. -/
theorem theorem_4_26 [DecidableEq m] [DecidableEq n] [Nonempty n]
    (P : LinearProgram m n) {α : ℝ} (hα : 0 < α) (hα₂ : α ≤ 2 / 3)
    (hP : assumption_4_1 P) {x₀ : n → ℝ} (hx₀ : x₀ ∈ P.primalInterior) :
    ∃ xbar ∈ intrinsicInterior ℝ P.primalOptimal,
      Tendsto (fun k => WithLp.toLp 2 (affineScalingRun P α x₀ k))
        atTop (𝓝 (WithLp.toLp 2 xbar)) := by
  classical
  have hα₁ : α < 1 := hα₂.trans_lt (by norm_num)
  obtain ⟨M, hM, hruns⟩ := lemma_4_24 P
  obtain ⟨xbar, _, hlim, hZ, hratio⟩ := hruns hα hα₁ hP hx₀
  refine ⟨xbar, ?_, hlim⟩
  by_contra hbad
  obtain ⟨δ, hδ, K, hdesc⟩ := theorem_4_25 P hα hα₂ hP hx₀ hlim hbad
  let x := affineScalingRun P α x₀
  let Z := Finset.univ.filter fun i => xbar i = 0
  let N : ℝ := Z.card
  let C := 1 / (Real.sqrt N * M)
  let h := fun k => P.primalObjective (x k) - P.primalObjective xbar
  let Q := fun k => definition_4_1 P Z (x k) (P.primalObjective xbar)
  let L := N * Real.log C + N * Real.log N
  have hN : 0 < N := by
    change 0 < (Z.card : ℝ)
    exact_mod_cast hZ.card_pos
  have hC : 0 < C := one_div_pos.mpr (mul_pos (Real.sqrt_pos.mpr hN) hM)
  have hx := (proposition_4_21 P hα hα₁ hP hx₀).1
  have hL (k : ℕ) : L ≤ Q k := by
    have hpos (i : n) (_ : i ∈ Z) : 0 < x k i :=
      (P.mem_primalInterior.mp (hx k)).2 i
    let s := ∑ i ∈ Z, x k i
    have hs : 0 < s := Finset.sum_pos hpos hZ
    have hr : C ≤ h k / s := hratio k
    have hh : 0 < h k := (div_pos_iff_of_pos_right hs).mp (hC.trans_le hr)
    have hlog := Real.log_le_log hC hr
    rw [Real.log_div hh.ne' hs.ne'] at hlog
    have hmean := Real.sum_log_le_card_mul_log_mean Z hZ (x k) hpos
    change (∑ i ∈ Z, Real.log (x k i)) ≤ N * Real.log (s / N) at hmean
    rw [Real.log_div hs.ne' hN.ne', mul_sub] at hmean
    have hlog' := mul_le_mul_of_nonneg_left hlog hN.le
    rw [mul_sub] at hlog'
    change L ≤ N * Real.log (h k) - _
    dsimp only [L]
    linarith
  have hbound (j : ℕ) : Q (K + j) ≤ Q K - (j : ℝ) * δ := by
    induction j with
    | zero => simp
    | succ j IH =>
      have hd : Q (K + j + 1) - Q (K + j) < -δ :=
        hdesc _ (Nat.le_add_right K j)
      push_cast
      change Q (K + j + 1) ≤ _
      linarith only [IH, hd]
  obtain ⟨j, hj⟩ := exists_nat_gt ((Q K - L) / δ)
  have hj' := (div_lt_iff₀ hδ).mp hj
  linarith only [hL (K + j), hbound j, hj']

end Ye
