/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section04
import NumlibSurface.Texts.Ye.Chapter07.Section02.Convergence

/-!
# Ye, Section 7.2: Uncapped predictor–corrector convergence

Without an imposed positive stopping tolerance, the line search chooses the
greatest predictor parameter on the full neighborhood segment [ye1997interior].
An endpoint with zero gap gives a complementary solution, so that case needs
no strict-interior corrector.

## Main results

* `Ye.predictorCorrector_fullStep_solution` proves feasibility and zero gap when
  the full predictor parameter is admissible.
* `Ye.uncappedPredictorCorrectorRun_convergesQuadratically` proves quadratic
  convergence of the gap to zero, as in Theorem 7.6(iii).
-/

open Filter Matrix Set
open scoped BigOperators Matrix Topology

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n] [DecidableEq m] [DecidableEq n]

omit [Nonempty n] in
private theorem predictorCorrectorDomain_of_zero {P : LinearProgram m n}
    {q : PrimalDualPotentialState P} {t ε : ℝ}
    (ht : t ∈ predictorCorrectorDomain q 0) (hcap : t ≤ 1 - ε / q.gap) :
    t ∈ predictorCorrectorDomain q ε :=
  ⟨⟨ht.1.1, hcap⟩, ht.2⟩

private theorem predictorCorrectorDomain_zero_of {P : LinearProgram m n}
    {q : PrimalDualPotentialState P} {t ε : ℝ}
    (ht : t ∈ predictorCorrectorDomain q ε) (hε : 0 ≤ ε) :
    t ∈ predictorCorrectorDomain q 0 := by
  refine ⟨⟨ht.1.1, ?_⟩, ht.2⟩
  simp only [zero_div, sub_zero]
  exact ht.1.2.trans (sub_le_self _ (div_nonneg hε q.gap_pos.le))

/-- A full uncapped predictor step reaches a feasible complementary pair.
Positive points on the preceding segment guarantee feasibility at its endpoint. -/
theorem predictorCorrector_fullStep_solution {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (q : PrimalDualPotentialState P)
    (h1 : 1 ∈ predictorCorrectorDomain q 0) :
    let u := pathFollowingRay q (predictorCorrectorPredictor q) 1
    u.1 ∈ P.primalFeasible ∧ u.2 ∈ P.dualFeasible ∧ P.dualityGap u.1 u.2 = 0 := by
  intro u
  let d := predictorCorrectorPredictor q
  let ray := pathFollowingRay q d
  have hray : Continuous ray := by
    change Continuous (fun θ : ℝ ↦
      (q.x + θ • d.primal, q.ys.1 + θ • d.multiplier, q.ys.2 + θ • d.slack))
    fun_prop
  let F : Set ℝ := {θ | ray θ ∈ P.primalFeasible ×ˢ P.dualFeasible}
  have hclosed : IsClosed F :=
    ((primalFeasible_isClosed P).prod (dualFeasible_isClosed P)).preimage hray
  have hsub : Ico (0 : ℝ) 1 ⊆ F := by
    intro θ hθ
    let ε := (1 - θ) * q.gap
    have hε : 0 < ε := mul_pos (sub_pos.mpr hθ.2) q.gap_pos
    have hcap : 1 - ε / q.gap = θ := by
      dsimp only [ε]
      rw [mul_div_cancel_right₀ _ q.gap_pos.ne', sub_sub_cancel]
    have hzero : θ ∈ predictorCorrectorDomain q 0 :=
      ⟨⟨hθ.1, by simp [hθ.2.le]⟩, fun a ha ↦ h1.2 a ⟨ha.1, ha.2.trans hθ.2.le⟩⟩
    have hp := predictorCorrectorPredictor_spec hA q hε (predictorCorrectorDomain_of_zero hzero
      hcap.ge)
    exact ⟨hp.1.1, hp.2.1.1⟩
  have hm : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨hx, hy⟩ := closure_minimal hsub hclosed hm
  refine ⟨hx, hy, ?_⟩
  rw [P.dualityGap_eq_dotProduct hx hy]
  have hd : IsSymmetricNewtonDirection P.A q.x q.ys.2 0 d :=
    symmetricNewtonDirection_spec P.A hA q.primalInterior.2 q.dualInterior.2 0
  change (q.x + (1 : ℝ) • d.primal) ⬝ᵥ (q.ys.2 + (1 : ℝ) • d.slack) = 0
  rw [hd.damped_dotProduct]
  ring

/-- An uncapped predictor–corrector iterate is either a strictly feasible
centered state or an attained complementary solution. -/
inductive UncappedPredictorCorrectorState (P : LinearProgram m n)
  | interior (q : PrimalDualPotentialState P) (hq : q ∈ centralNeighborhoodTwo P (1 / 4))
  | solution (x : n → ℝ) (ys : (m → ℝ) × (n → ℝ))
    (hx : x ∈ P.primalFeasible) (hy : ys ∈ P.dualFeasible) (hzero : P.dualityGap x ys = 0)

/-- The gap of the uncapped iteration, with value zero at a terminal solution. -/
def UncappedPredictorCorrectorState.gap {P : LinearProgram m n} :
    UncappedPredictorCorrectorState P → ℝ
  | .interior q _ => q.gap
  | .solution _ _ _ _ _ => 0

omit [DecidableEq m] [DecidableEq n] in
/-- All gaps of the uncapped iteration are nonnegative. -/
theorem UncappedPredictorCorrectorState.gap_nonneg {P : LinearProgram m n}
    (state : UncappedPredictorCorrectorState P) : 0 ≤ state.gap := by
  cases state with
  | interior q hq => exact q.gap_pos.le
  | solution x ys hx hy hzero => exact le_rfl

/-- The uncapped predictor uses the greatest feasible parameter with zero cap.
When this parameter is one it produces an exact solution. Otherwise it is
also the greatest parameter of a positive-tolerance search whose cap is
strictly larger than that parameter, and the usual corrector applies. -/
def IsUncappedPredictorCorrectorIteration {P : LinearProgram m n} :
    UncappedPredictorCorrectorState P → UncappedPredictorCorrectorState P → Prop
  | .solution x ys hx hy hz, next => next = .solution x ys hx hy hz
  | .interior q _, next =>
    ∃ θ, IsGreatest (predictorCorrectorDomain q 0) θ ∧
      ((θ = 1 ∧ let u := pathFollowingRay q (predictorCorrectorPredictor q) 1
          ∃ (hx : u.1 ∈ P.primalFeasible) (hy : u.2 ∈ P.dualFeasible)
            (hz : P.dualityGap u.1 u.2 = 0), next = .solution u.1 u.2 hx hy hz) ∨
        (θ < 1 ∧ ∃ (qn : PrimalDualPotentialState P)
          (hn : qn ∈ centralNeighborhoodTwo P (1 / 4)), next = .interior qn hn ∧
            qn.gap = (1 - θ) * q.gap ∧
            IsPredictorCorrectorIteration P ((1 - θ) * q.gap / 2) q qn))

/-- The uncapped trajectory has a successor at every state. -/
theorem exists_uncappedPredictorCorrectorIteration {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (state : UncappedPredictorCorrectorState P) :
    ∃ next, IsUncappedPredictorCorrectorIteration state next := by
  cases state with
  | solution x ys hx hy hz => exact ⟨_, rfl⟩
  | interior q hq =>
    obtain ⟨θ, hθ⟩ := predictorCorrectorDomain_exists_isGreatest q hq q.gap_pos
    have hθle : θ ≤ 1 := by simpa using hθ.1.1.2
    rcases hθle.lt_or_eq with hlt | rfl
    · let ε := (1 - θ) * q.gap / 2
      have hε : 0 < ε := div_pos (mul_pos (sub_pos.mpr hlt) q.gap_pos) (by norm_num)
      have he : ε / q.gap = (1 - θ) / 2 := by
        dsimp only [ε]
        field_simp [q.gap_pos.ne']
      have hcap : θ ≤ 1 - ε / q.gap := by rw [he]; linarith only [hlt]
      have hmax : IsGreatest (predictorCorrectorDomain q ε) θ :=
        ⟨predictorCorrectorDomain_of_zero hθ.1 hcap,
          fun t ht ↦ hθ.2 (predictorCorrectorDomain_zero_of ht hε.le)⟩
      have hstep := predictorCorrectorPredictor_spec hA q hε hmax.1
      let u := pathFollowingRay q (predictorCorrectorPredictor q) θ
      let p : PrimalDualPotentialState P := ⟨u.1, u.2, hstep.1, hstep.2.1⟩
      have hp : p ∈ centralNeighborhoodTwo P (1 / 2) := hstep.2.2.2
      have hcor := predictorCorrectorCorrection_spec hA p hp
      let v := predictorCorrectorCorrection p
      let qn : PrimalDualPotentialState P := ⟨v.1, v.2, hcor.1, hcor.2.1⟩
      have hn : qn ∈ centralNeighborhoodTwo P (1 / 4) := hcor.2.2.2
      have hgap : qn.gap = (1 - θ) * q.gap := by
        rw [qn.gap_eq_dotProduct]
        have hpg : p.gap = (1 - θ) * q.gap := p.gap_eq_dotProduct.trans hstep.2.2.1
        exact hcor.2.2.1.trans hpg
      have hbefore : ε < q.gap := by
        have hθ₀ := hθ.1.1.1
        dsimp only [ε]
        nlinarith only [mul_nonneg hθ₀ q.gap_pos.le, q.gap_pos]
      have hi : IsPredictorCorrectorIteration P ε q qn :=
        Or.inr ⟨hbefore, θ, hmax, p, hp, rfl, rfl, rfl, rfl⟩
      exact ⟨.interior qn hn, θ, hθ, Or.inr ⟨hlt, qn, hn, rfl, hgap, hi⟩⟩
    · have h := predictorCorrector_fullStep_solution hA q hθ.1
      exact ⟨.solution _ _ h.1 h.2.1 h.2.2, 1, hθ, Or.inl ⟨rfl, h.1, h.2.1, h.2.2, rfl⟩⟩

/-- The uncapped predictor–corrector run, continuing with gap zero if it attains
a complementary solution in a full predictor step. -/
noncomputable def uncappedPredictorCorrectorRun {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (state : UncappedPredictorCorrectorState P) :
    ℕ → UncappedPredictorCorrectorState P :=
  fun k ↦ Nat.rec state
    (fun _ p ↦ Classical.choose (exists_uncappedPredictorCorrectorIteration hA p)) k

/-- Successors of the uncapped trajectory obey the exact or corrected step rule. -/
theorem uncappedPredictorCorrectorRun_succ_iteration {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (state : UncappedPredictorCorrectorState P) (k : ℕ) :
    IsUncappedPredictorCorrectorIteration (uncappedPredictorCorrectorRun hA state k)
      (uncappedPredictorCorrectorRun hA state (k + 1)) :=
  Classical.choose_spec (exists_uncappedPredictorCorrectorIteration hA _)

private theorem IsUncappedPredictorCorrectorIteration.gap_bounds {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {p next : UncappedPredictorCorrectorState P}
    (h : IsUncappedPredictorCorrectorIteration p next) {g C : ℝ} (hC : 0 ≤ C)
    (hp : p.gap ≤ g) (hprod : ∀ q : PrimalDualPotentialState P,
      q ∈ centralNeighborhoodTwo P (1 / 4) → q.gap ≤ g →
        predictorCorrectorDirectionProduct q ≤ C * q.gap ^ 2) :
    let κ := predictorCorrectorUniformStep (Fintype.card n)
    next.gap ≤ max (1 / 2) (1 - κ) * p.gap ∧
      next.gap ≤ (4 * (Fintype.card n : ℝ) * C) * p.gap ^ 2 := by
  intro κ
  have hzero : 0 ≤ max (1 / 2) (1 - κ) * p.gap ∧
      0 ≤ (4 * (Fintype.card n : ℝ) * C) * p.gap ^ 2 :=
    ⟨mul_nonneg (le_trans (by norm_num) (le_max_left _ _)) p.gap_nonneg,
      mul_nonneg (mul_nonneg (by positivity) hC) (sq_nonneg _)⟩
  cases p with
  | solution x ys hx hy hz =>
    have he : next = .solution x ys hx hy hz := h
    rw [he]
    exact hzero
  | interior q hq =>
    obtain ⟨θ, hθ, hfull | hpartial⟩ := h
    · obtain ⟨_, hx, hy, hz, hnext⟩ := hfull
      rw [hnext]
      exact hzero
    · obtain ⟨hlt, qn, hqn, rfl, hgap, hstep⟩ := hpartial
      let ε := (1 - θ) * q.gap / 2
      have hε : 0 < ε := div_pos (mul_pos (sub_pos.mpr hlt) q.gap_pos) (by norm_num)
      have hhalf : ε < qn.gap := by dsimp only [ε] at hε ⊢; linarith only [hε, hgap]
      change qn.gap ≤ max (1 / 2) (1 - κ) * q.gap ∧
        qn.gap ≤ (4 * (Fintype.card n : ℝ) * C) * q.gap ^ 2
      have hlin := hstep.gap_contracts hA hε hq hhalf
      have hquad := hstep.gap_le_max_directionProduct hA hε hq
      have hquad' := (le_max_iff.mp hquad).resolve_left (not_le.mpr hhalf)
      refine ⟨hlin.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) q.gap_pos.le), ?_⟩
      calc
        qn.gap ≤ (4 * (Fintype.card n : ℝ)) * predictorCorrectorDirectionProduct q := hquad'
        _ ≤ (4 * (Fintype.card n : ℝ)) * (C * q.gap ^ 2) :=
          mul_le_mul_of_nonneg_left (hprod q hq hp) (by positivity)
        _ = _ := by ring

/-- **Theorem 7.6(iii)** of [ye1997interior] without an imposed positive stopping
tolerance. The gap converges quadratically to zero. If a full predictor reaches
zero gap, the run retains that complementary solution. -/
theorem uncappedPredictorCorrectorRun_convergesQuadratically {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) :
    ConvergesQuadratically
      (fun k ↦ (uncappedPredictorCorrectorRun hA (.interior q₀ hq₀) k).gap) := by
  let p₀ := UncappedPredictorCorrectorState.interior q₀ hq₀
  let q := uncappedPredictorCorrectorRun hA p₀
  let g := fun k ↦ (q k).gap
  let κ := predictorCorrectorUniformStep (Fintype.card n)
  let β := max (1 / 2) (1 - κ)
  have hκ : 0 < κ := by dsimp [κ, predictorCorrectorUniformStep]; positivity
  have hβ : β < 1 := max_lt (by norm_num) (sub_lt_self _ hκ)
  obtain ⟨C, hC, hprod⟩ := predictorCorrectorDirectionProduct_le_sq P hA q₀
  have hstep (k : ℕ) (hg : g k ≤ q₀.gap) :
      g (k + 1) ≤ β * g k ∧
        g (k + 1) ≤ (4 * (Fintype.card n : ℝ) * C) * g k ^ 2 :=
    (uncappedPredictorCorrectorRun_succ_iteration hA p₀ k).gap_bounds hA hC hg hprod
  have hg₀ (k : ℕ) : g k ≤ q₀.gap := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact ((hstep k ih).1.trans (mul_le_of_le_one_left (q k).gap_nonneg hβ.le)).trans ih
  have hnonneg (k : ℕ) : 0 ≤ g k := (q k).gap_nonneg
  rw [convergesQuadratically_iff_convergesWithOrder]
  change ConvergesWithOrder g 0 2
  refine ⟨tendsto_of_eventually_norm_sub_succ_le hβ (.of_forall fun k ↦ ?_),
    4 * (Fintype.card n : ℝ) * C + 1, by positivity, .of_forall fun k ↦ ?_⟩
  · simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (hnonneg k),
      abs_of_nonneg (hnonneg (k + 1))] using (hstep k (hg₀ k)).1
  · simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (hnonneg k),
      abs_of_nonneg (hnonneg (k + 1)), Real.rpow_two]
    exact (hstep k (hg₀ k)).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

/-- **Equation (7.2)** of [ye1997interior] for the uncapped predictor,
so the deficit is bounded by the relative direction product alone. -/
theorem uncappedPredictorCorrectorParameter_deficit_le {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (q : PrimalDualPotentialState P)
    (hq : q ∈ centralNeighborhoodTwo P (1 / 4)) {θ : ℝ}
    (hθ : IsGreatest (predictorCorrectorDomain q 0) θ) :
    1 - θ ≤ predictorCorrectorDirectionProduct q /
      ((1 / 4) * pathFollowingMean q.x q.ys.2) := by
  have hθle : θ ≤ 1 := by simpa using hθ.1.1.2
  rcases hθle.lt_or_eq with hlt | rfl
  · let ε := (1 - θ) * q.gap / 2
    have hε : 0 < ε := div_pos (mul_pos (sub_pos.mpr hlt) q.gap_pos) (by norm_num)
    have he : ε / q.gap = (1 - θ) / 2 := by
      dsimp only [ε]
      field_simp [q.gap_pos.ne']
    have hcap : θ ≤ 1 - ε / q.gap := by rw [he]; linarith only [hlt]
    have hmax : IsGreatest (predictorCorrectorDomain q ε) θ :=
      ⟨predictorCorrectorDomain_of_zero hθ.1 hcap,
        fun t ht ↦ hθ.2 (predictorCorrectorDomain_zero_of ht hε.le)⟩
    have hεg : ε < q.gap := by
      have hθ₀ := hθ.1.1.1
      dsimp only [ε]
      nlinarith only [mul_nonneg hθ₀ q.gap_pos.le, q.gap_pos]
    have h := predictorCorrectorParameter_deficit_le hA q hq hε hεg hmax
    rcases le_max_iff.mp h with hbad | hgood
    · rw [he] at hbad
      linarith only [hbad, hlt]
    · exact hgood
  · have hR : 0 ≤ predictorCorrectorDirectionProduct q := norm_nonneg _
    exact (sub_self (1 : ℝ)).trans_le
      (div_nonneg hR (mul_nonneg (by norm_num) q.pathFollowingMean_pos.le))

/-- **Theorem 7.6(ii)** of [ye1997interior] for the uncapped run. At each interior
iterate the maximal predictor parameter has deficit at most a fixed multiple of
the current gap. -/
theorem uncappedPredictorCorrectorRun_deficit_le {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) :
    ∃ C ≥ 0, ∀ (k : ℕ) (q : PrimalDualPotentialState P)
      (hq : q ∈ centralNeighborhoodTwo P (1 / 4)) {θ : ℝ},
      uncappedPredictorCorrectorRun hA (.interior q₀ hq₀) k = .interior q hq →
      IsGreatest (predictorCorrectorDomain q 0) θ → 1 - θ ≤ C * q.gap := by
  obtain ⟨C, hC, hprod⟩ := predictorCorrectorDirectionProduct_le_sq P hA q₀
  let N : ℝ := Fintype.card n
  let p₀ := UncappedPredictorCorrectorState.interior q₀ hq₀
  let p := uncappedPredictorCorrectorRun hA p₀
  let κ := predictorCorrectorUniformStep (Fintype.card n)
  have hκ : 0 ≤ κ := by dsimp [κ, predictorCorrectorUniformStep]; positivity
  have hβ : max (1 / 2) (1 - κ) ≤ 1 := max_le (by norm_num) (sub_le_self _ hκ)
  have hg₀ (k : ℕ) : (p k).gap ≤ q₀.gap := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h := (uncappedPredictorCorrectorRun_succ_iteration hA p₀ k).gap_bounds hA hC ih hprod
      exact (h.1.trans (mul_le_of_le_one_left (p k).gap_nonneg hβ)).trans ih
  refine ⟨4 * N * C, mul_nonneg (by positivity) hC, fun k q hq θ hstate hθ ↦ ?_⟩
  have h := hg₀ k
  change p k = _ at hstate
  rw [hstate] at h
  have hh := hprod q hq h
  have hd := uncappedPredictorCorrectorParameter_deficit_le hA q hq hθ
  let μ := pathFollowingMean q.x q.ys.2
  have hμ : 0 < μ := q.pathFollowingMean_pos
  have hratio :
      predictorCorrectorDirectionProduct q / ((1 / 4) * μ) ≤ 4 * N * C * q.gap := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hμ)).2
    have hg : q.gap = N * μ := q.gap_eq_card_mul_pathFollowingMean
    have he : C * q.gap ^ 2 = 4 * N * C * q.gap * ((1 / 4) * μ) := by rw [hg]; ring
    rw [← he]
    exact hh
  exact hd.trans hratio

end Ye
