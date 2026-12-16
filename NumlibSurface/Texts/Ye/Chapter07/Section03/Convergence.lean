/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section04
import NumlibSurface.Texts.Ye.Chapter07.Section03.DirectionBound
import NumlibSurface.Texts.Ye.Chapter07.Section03.Run

/-!
# Ye, Section 7.3.3: Quadratic convergence for the monotone LCP

For the predictor–corrector algorithm of §7.3.1 of [ye1997interior] on a monotone linear
complementarity problem $s=Mx+q$, the gap contracts by a fixed factor per iteration, which gives
the $O(\sqrt n\log(g_0/\epsilon))$ iteration bound. Under Assumption 7.1 the direction bounds of
Theorem 7.12 make the next gap quadratic in the current one.

## Main definitions

* `Ye.lcpQuarterPredictorCorrectorRun`: the run with $\eta=\tau=1/4$.

## Main results

* `Ye.lcpQuarterPredictorCorrectorRun_reaches_gap`: the run reaches gap $\epsilon$ within
  $\lceil 4\sqrt n\log(g_0/\epsilon)\rceil_+$ iterations.
* Equation (7.18), `Ye.IsLCPPredictorCorrectorStep.gap_le_sq_of_direction_bound`: a direction
  bound linear in the mean gives a quadratic bound for the next gap.
* `Ye.lcpQuarterPredictorCorrectorRun_convergesQuadratically`: under Assumption 7.1 the gap
  converges to zero quadratically, the analogue of Theorem 7.6 for the monotone LCP.

## Deviations from the source

* **§7.3.3, quadratic convergence** (reading). A run that reaches an exact complementary
  solution stays there; quadratic convergence includes this case. See
  `Ye.lcpQuarterPredictorCorrectorRun_convergesQuadratically`.
-/

open Filter Matrix Set
open scoped Matrix BigOperators Topology

namespace Ye

variable {n : Type*} [Fintype n] [Nonempty n] {M : Matrix n n ℝ} {q : n → ℝ}

/-- The predictor–corrector run with the usual quarter-neighborhood and
quarter predictor allowance. -/
noncomputable def lcpQuarterPredictorCorrectorRun (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    (a : LCPPredictorCorrectorState M q (1 / 4)) : ℕ → LCPPredictorCorrectorState M q (1 / 4) :=
  lcpPredictorCorrectorRun hM (by norm_num) le_rfl (τ := 1 / 4) (by norm_num) le_rfl a

private theorem lcp_quarter_step_lower (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    (a : LCPPathFollowingState M q) (ha : a ∈ lcpCentralNeighborhoodTwo (1 / 4))
    {d : PrimalDualAnalyticNewtonDirections PEmpty n} (hd : IsLCPNewtonDirection M a.x a.s 0 d)
    {θ : ℝ} (hθ : IsGreatest (lcpPredictorDomain a d ((1 / 4 : ℝ) + 1 / 4)) θ) :
    1 / (2 * Real.sqrt (Fintype.card n : ℝ)) ≤ θ := by
  let N : ℝ := Fintype.card n
  let r := Real.sqrt N
  let R := ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hr : 1 ≤ r := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hR : R ≤ Real.sqrt 2 / 4 * (N * a.mean) := by
    rw [← a.gap_eq_card_mul_mean]
    exact (lcpPredictor_product_bounds a hM hd).2
  have hp : 4 * R / ((1 / 4) * a.mean) ≤ 4 * Real.sqrt 2 * N := by
    apply (div_le_iff₀ (mul_pos (by norm_num) a.mean_pos)).mpr
    nlinarith only [hR]
  have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have hS : 1 + 4 * R / ((1 / 4) * a.mean) ≤ 9 * N := by
    have hh := mul_le_mul_of_nonneg_right h2 hN₀
    linarith only [hp, hh, hN]
  have hS' := Real.sqrt_le_sqrt hS
  have h9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), h9] at hS'
  have hden : 1 + Real.sqrt (1 + 4 * R / ((1 / 4) * a.mean)) ≤ 4 * r := by
    linarith only [hS', hr]
  have hroot :
      1 / (2 * r) ≤ predictorCorrectorStepBound (1 / 4) a.mean R := by
    have hr₀ : 0 < r := zero_lt_one.trans_le hr
    rw [show 1 / (2 * r) = 2 / (4 * r) by
      field_simp [hr₀.ne']
      ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  exact hroot.trans (lemma_7_7 a hd hM (by norm_num) (by norm_num) ha hθ)

/-- At the quarter parameters, each predictor–corrector iteration contracts
the gap by at least $1/(4\sqrt n)$ of the preceding gap. -/
theorem IsLCPPredictorCorrectorStep.quarter_gap_contracts {hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w}
    {a b : LCPPredictorCorrectorState M q (1 / 4)}
    (hstep : IsLCPPredictorCorrectorStep hM (1 / 4) a b) :
    b.gap ≤ (1 - 1 / (4 * Real.sqrt (Fintype.card n : ℝ))) * a.gap := by
  cases a with
  | solution x s h =>
    change b = .solution x s h at hstep
    subst b
    simp only [LCPPredictorCorrectorState.gap, mul_zero, le_refl]
  | interior a ha =>
    let N : ℝ := Fintype.card n
    let r := Real.sqrt N
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM a.primal_pos a.slack_pos 0
    have hd : IsLCPNewtonDirection M a.x a.s 0 d :=
      lcpNewtonDirection_spec M hM a.primal_pos a.slack_pos 0
    obtain ⟨θ, hθ, hbound⟩ := hstep.gap_bound hM (by norm_num) le_rfl (by norm_num) le_rfl
    have hlow : 1 / (2 * r) ≤ θ := lcp_quarter_step_lower hM a ha hd hθ
    have ht := hθ.1.1
    have hθ₂ : θ ^ 2 ≤ θ := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have hP := (lcpPredictor_product_bounds a hM hd).1
    have hθQ := mul_le_mul_of_nonneg_left hP (sq_nonneg θ)
    have hθG := mul_le_mul_of_nonneg_right hθ₂ (div_nonneg a.gap_pos.le (by norm_num : 0 ≤ (4 : ℝ)))
    have hstep' : (1 - θ) * a.gap + θ ^ 2 * (d.primal ⬝ᵥ d.slack) ≤
        (1 - 3 * θ / 4) * a.gap := by
      linarith only [hθQ, hθG]
    have hN : 1 ≤ N := by
      change (1 : ℝ) ≤ (Fintype.card n : ℝ)
      exact_mod_cast Fintype.card_pos (α := n)
    have hr : 1 ≤ r := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
    have hrp : 0 < r := zero_lt_one.trans_le hr
    have hr2 : r ^ 2 = N := Real.sq_sqrt (zero_le_one.trans hN)
    have hrN : r ≤ N := (le_self_pow₀ hr (by norm_num)).trans_eq hr2
    let c := 1 / (8 * N)
    let p := 3 / (8 * r)
    let δ := 1 / (4 * r)
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    have hp : 0 ≤ p := by dsimp only [p]; positivity
    have h1 : 1 - 3 * θ / 4 ≤ 1 - p := by
      have he : p = (3 / 4) * (1 / (2 * r)) := by dsimp only [p]; ring
      rw [he]
      linarith only [hlow]
    have hc' : c ≤ 1 / (8 * r) := by
      dsimp only [c]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hrN (by norm_num))
    have hpδ : p = δ + 1 / (8 * r) := by
      dsimp only [p, δ]
      field_simp [hrp.ne']
      ring
    have hmul : (1 + c) * (1 - p) ≤ 1 - δ := by
      have hcp := mul_nonneg hc hp
      nlinarith only [hc', hpδ, hcp]
    change b.gap ≤ (1 - δ) * a.gap
    calc
      _ ≤ (1 + c) * ((1 - θ) * a.gap + θ ^ 2 * (d.primal ⬝ᵥ d.slack)) := hbound
      _ ≤ (1 + c) * ((1 - p) * a.gap) := mul_le_mul_of_nonneg_left
        (hstep'.trans (mul_le_mul_of_nonneg_right h1 a.gap_pos.le)) (by positivity)
      _ = ((1 + c) * (1 - p)) * a.gap := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmul a.gap_pos.le

/-- The usual monotone LCP predictor–corrector run has a geometric gap bound. -/
theorem lcpQuarterPredictorCorrectorRun_gap_le (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    (a : LCPPredictorCorrectorState M q (1 / 4)) (k : ℕ) :
    (lcpQuarterPredictorCorrectorRun hM a k).gap ≤
      (1 - 1 / (4 * Real.sqrt (Fintype.card n : ℝ))) ^ k * a.gap := by
  let run := lcpQuarterPredictorCorrectorRun hM a
  let r := Real.sqrt (Fintype.card n : ℝ)
  let δ := 1 / (4 * r)
  have hr : 1 ≤ r := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast Fintype.card_pos (α := n)
  have hδ : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hr])
  have hstep (j : ℕ) : (run (j + 1)).gap ≤ (1 - δ) * (run j).gap :=
    (lcpPredictorCorrectorRun_succ_step hM (by norm_num) le_rfl (by norm_num) le_rfl a j)
      |>.quarter_gap_contracts
  induction k with
  | zero => simp [lcpQuarterPredictorCorrectorRun]
  | succ k ih =>
    change (run (k + 1)).gap ≤ (1 - δ) ^ (k + 1) * a.gap
    calc
      _ ≤ (1 - δ) * (run k).gap := hstep k
      _ ≤ (1 - δ) * ((1 - δ) ^ k * a.gap) := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hδ)
      _ = _ := by rw [pow_succ]; ring

/-- **§7.3.1** of [ye1997interior]. At the usual quarter parameters the run
reaches the requested positive gap tolerance in at most
$\lceil 4\sqrt n\log(g_0/\epsilon)\rceil_+$ iterations. -/
theorem lcpQuarterPredictorCorrectorRun_reaches_gap (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    (a : LCPPredictorCorrectorState M q (1 / 4)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≤ ⌈4 * Real.sqrt (Fintype.card n : ℝ) * Real.log (a.gap / ε)⌉₊,
      (lcpQuarterPredictorCorrectorRun hM a k).gap ≤ ε := by
  by_cases h0 : a.gap ≤ ε
  · exact ⟨0, Nat.zero_le _, by simpa only [lcpQuarterPredictorCorrectorRun,
      lcpPredictorCorrectorRun_zero] using h0⟩
  have hg : 0 < a.gap := hε.trans (lt_of_not_ge h0)
  let r := Real.sqrt (Fintype.card n : ℝ)
  let δ := 1 / (4 * r)
  let C := 4 * r * Real.log (a.gap / ε)
  let k : ℕ := ⌈C⌉₊
  have hr : 1 ≤ r := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast Fintype.card_pos (α := n)
  have hδpos : 0 < δ := div_pos (by norm_num) (mul_pos (by norm_num) (zero_lt_one.trans_le hr))
  have hδ : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hr])
  have hK : C ≤ (k : ℝ) := Nat.le_ceil _
  have hK' : Real.log (a.gap / ε) ≤ (k : ℝ) * δ := by
    have he : C * δ = Real.log (a.gap / ε) := by
      have hr₀ : 0 < r := zero_lt_one.trans_le hr
      dsimp only [C, δ]
      field_simp
    exact he ▸ mul_le_mul_of_nonneg_right hK hδpos.le
  refine ⟨k, le_rfl, ?_⟩
  have hgeo := lcpQuarterPredictorCorrectorRun_gap_le hM a k
  have hexp : (1 - δ) ^ k ≤ Real.exp (-(k : ℝ) * δ) := by
    rw [neg_mul, ← mul_neg, Real.exp_natCast_mul]
    apply pow_le_pow_left₀ (sub_nonneg.mpr hδ)
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-δ)
  have hle : Real.exp (-(k : ℝ) * δ) ≤ ε / a.gap := by
    rw [← Real.exp_log (div_pos hε hg)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_div hε.ne' hg.ne']
    rw [Real.log_div hg.ne' hε.ne'] at hK'
    linarith only [hK']
  exact hgeo.trans ((mul_le_mul_of_nonneg_right (hexp.trans hle) hg.le).trans_eq
    (div_mul_cancel₀ _ hg.ne'))

omit [Nonempty n] in
private theorem lcp_norm_coordinateProduct_le (u v : n → ℝ) :
    ‖WithLp.toLp 2 (fun j ↦ u j * v j)‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow]
  conv_rhs =>
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (WithLp.toLp 2 v) j) 2) (sq_nonneg _)

/-- **Equation (7.18)** of [ye1997interior]. A bound linear in the current
mean for both predictor directions gives a quadratic bound for the next gap. -/
theorem IsLCPPredictorCorrectorStep.gap_le_sq_of_direction_bound
    {hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w} {η τ : ℝ}
    {a : LCPPathFollowingState M q} {ha : a ∈ lcpCentralNeighborhoodTwo η}
    {b : LCPPredictorCorrectorState M q η}
    (hη : 0 < η) (hη₁ : η ≤ 1 / 4) (hτ : 0 < τ) (hτ₁ : τ ≤ η)
    (hstep : IsLCPPredictorCorrectorStep hM τ (.interior a ha) b) {K : ℝ} (hK : 0 ≤ K) :
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM a.primal_pos a.slack_pos 0
    ‖WithLp.toLp 2 d.primal‖ ≤ K * a.mean → ‖WithLp.toLp 2 d.slack‖ ≤ K * a.mean →
      b.gap ≤ (1 + 1 / (8 * (Fintype.card n : ℝ))) *
        ((Fintype.card n : ℝ) / τ + 1) * K ^ 2 * a.gap ^ 2 := by
  intro d hdx hds
  let N : ℝ := Fintype.card n
  let R := ‖WithLp.toLp 2 (fun j ↦ d.primal j * d.slack j)‖
  let E := d.primal ⬝ᵥ d.slack
  have hd : IsLCPNewtonDirection M a.x a.s 0 d :=
    lcpNewtonDirection_spec M hM a.primal_pos a.slack_pos 0
  have hMdot : 0 ≤ E := hd.dot_nonneg hM
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hgap : a.gap = N * a.mean := a.gap_eq_card_mul_mean
  have hmugap : a.mean ≤ a.gap := by
    calc
      _ = 1 * a.mean := (one_mul _).symm
      _ ≤ N * a.mean := mul_le_mul_of_nonneg_right hN a.mean_pos.le
      _ = _ := hgap.symm
  have hR : R ≤ K ^ 2 * a.mean ^ 2 :=
    (lcp_norm_coordinateProduct_le _ _).trans
      ((mul_le_mul hdx hds (norm_nonneg _) (mul_nonneg hK a.mean_pos.le)).trans_eq (by ring))
  have hE : E ≤ K ^ 2 * a.mean ^ 2 := by
    have hnorm := PiLp.norm_dotProduct_le (p := 2) (q := 2) d.primal d.slack
    have he : E ≤ ‖d.primal ⬝ᵥ d.slack‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    exact (he.trans hnorm).trans
      ((mul_le_mul hdx hds (norm_nonneg _) (mul_nonneg hK a.mean_pos.le)).trans_eq (by ring))
  obtain ⟨θ, hθ, hbound⟩ := hstep.gap_bound hM hη hη₁ hτ hτ₁
  have hdef : 1 - θ ≤ R / (τ * a.mean) := lcpPredictor_step_deficit a hd hM hη.le hτ ha hθ
  have hθ₂ : θ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hθ.1.1.1 hθ.1.1.2 2
  have hdefb : (1 - θ) * a.gap ≤ (N / τ) * R := by
    apply (mul_le_mul_of_nonneg_right hdef a.gap_pos.le).trans
    rw [hgap]
    field_simp [hτ.ne', a.mean_pos.ne']
    exact le_rfl
  have hfirst := hdefb.trans (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ N / τ))
  have hsecond : θ ^ 2 * E ≤ K ^ 2 * a.mean ^ 2 :=
    (mul_le_mul_of_nonneg_right hθ₂ hMdot).trans ((one_mul E).trans_le hE)
  let c := 1 + 1 / (8 * N)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  change b.gap ≤ c * (N / τ + 1) * K ^ 2 * a.gap ^ 2
  calc
    _ ≤ c * ((1 - θ) * a.gap + θ ^ 2 * E) := hbound
    _ ≤ c * (((N / τ) * (K ^ 2 * a.mean ^ 2)) + K ^ 2 * a.mean ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hc
    _ = c * (N / τ + 1) * K ^ 2 * a.mean ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.mean_pos.le hmugap 2) (by positivity)

/-- **§7.3.3** of [ye1997interior]. The actual quarter-neighborhood predictor–
corrector run has quadratic gap convergence under Assumption 7.1, including
runs that attain exact complementarity in finitely many iterations.

**Reading.** As in `Ye.IsLCPPredictorCorrectorStep`, a run that reaches an exact solution
stays there with zero gap; quadratic convergence is stated for the whole gap sequence,
including this case. -/
theorem lcpQuarterPredictorCorrectorRun_convergesQuadratically
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) (hs : assumption_7_1 M q)
    (a : LCPPathFollowingState M q) (ha : a ∈ lcpCentralNeighborhoodTwo (1 / 4)) :
    ConvergesQuadratically
      (fun k ↦ (lcpQuarterPredictorCorrectorRun hM (.interior a ha) k).gap) := by
  classical
  let seed : LCPPredictorCorrectorState M q (1 / 4) := .interior a ha
  let run := lcpQuarterPredictorCorrectorRun hM seed
  let N : ℝ := Fintype.card n
  let r := Real.sqrt N
  let δ := 1 / (4 * r)
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hr : 1 ≤ r := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hδpos : 0 < δ := div_pos (by norm_num) (mul_pos (by norm_num) (zero_lt_one.trans_le hr))
  have hδ : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hr])
  have hrate : 1 - δ < 1 := sub_lt_self _ hδpos
  have hgeom (k : ℕ) : (run k).gap ≤ (1 - δ) ^ k * a.gap :=
    lcpQuarterPredictorCorrectorRun_gap_le hM seed k
  have hlimit : Tendsto (fun k ↦ (run k).gap) atTop (𝓝 0) := by
    have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ) hrate).mul_const a.gap
    rw [zero_mul] at hg
    exact squeeze_zero (fun k ↦ (run k).gap_nonneg) hgeom hg
  have hG (k : ℕ) : (run k).gap ≤ a.gap :=
    (hgeom k).trans (mul_le_of_le_one_left a.gap_pos.le
      (pow_le_one₀ (sub_nonneg.mpr hδ) (sub_le_self _ hδpos.le)))
  obtain ⟨xs, ss, hstar⟩ := hs
  let I := ({j | 0 < xs j} : Set n).toFinite.toFinset
  have hI : (↑I : Set n) = {j | 0 < xs j} := Set.Finite.coe_toFinset _
  obtain ⟨K, hK, hdir⟩ := theorem_7_12 hM a hstar (by norm_num : 0 ≤ (1 / 4 : ℝ))
    (by norm_num) a.gap_pos.le I hI
  let C := (1 + 1 / (8 * N)) * (N / (1 / 4) + 1) * K ^ 2
  have hCn : 0 ≤ C := by dsimp only [C]; positivity
  have hquadratic (k : ℕ) : (run (k + 1)).gap ≤ C * (run k).gap ^ 2 := by
    have hk := lcpPredictorCorrectorRun_succ_step hM (by norm_num : 0 < (1 / 4 : ℝ))
      le_rfl (by norm_num) (τ := 1 / 4) le_rfl seed k
    change IsLCPPredictorCorrectorStep hM (1 / 4) (run k) (run (k + 1)) at hk
    have hGk := hG k
    cases he : run k with
    | solution x s h =>
      rw [he] at hk
      change run (k + 1) = .solution x s h at hk
      rw [hk]
      simp only [LCPPredictorCorrectorState.gap, zero_pow (by decide : (2 : ℕ) ≠ 0),
        mul_zero, le_refl]
    | interior p hp =>
      rw [he] at hk hGk
      let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
        lcpNewtonDirection M hM p.primal_pos p.slack_pos 0
      have hd : IsLCPNewtonDirection M p.x p.s 0 d :=
        lcpNewtonDirection_spec M hM p.primal_pos p.slack_pos 0
      obtain ⟨hx, hs⟩ := hdir p hp hGk d hd
      exact hk.gap_le_sq_of_direction_bound (by norm_num) le_rfl (by norm_num) le_rfl hK.le hx hs
  change ConvergesQuadratically (fun k ↦ (run k).gap)
  rw [convergesQuadratically_iff_convergesWithOrder]
  refine ⟨hlimit, C + 1, by positivity, Filter.Eventually.of_forall fun k ↦ ?_⟩
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (run k).gap_nonneg,
    abs_of_nonneg (run (k + 1)).gap_nonneg, Real.rpow_two]
  exact (hquadratic k).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

end Ye
