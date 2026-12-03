/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.VariableSteps

/-!
# Hyperplane projection steps and finite backtracking
-/

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E}

/-- Firm nonexpansiveness bounds the sum of the squared differences of the
metric projection and of its residual. -/
theorem norm_bestApprox_sub_sq_add_residual_sq_le [CompleteSpace E]
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) (x y : E) :
    ‖bestApprox K x - bestApprox K y‖ ^ 2 +
      ‖(x - bestApprox K x) - (y - bestApprox K y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  let p := bestApprox K x - bestApprox K y
  let d := x - y
  have hn : ‖p‖ ^ 2 ≤ inner ℝ p d := norm_bestApprox_sub_sq_le_inner_sub hne hcl hK x y
  have he : (x - bestApprox K x) - (y - bestApprox K y) = -(p - d) := by
    dsimp only [p, d]
    abel
  change ‖p‖ ^ 2 + ‖(x - bestApprox K x) - (y - bestApprox K y)‖ ^ 2 ≤ ‖d‖ ^ 2
  rw [he, norm_neg, norm_sub_sq_real p d]
  linarith only [hn]

/-- The firm nonexpansiveness inequality with one input already feasible. -/
theorem norm_sub_bestApprox_sq_le_inner_sub [CompleteSpace E]
    (hcl : IsClosed K) (hK : Convex ℝ K) {x : E} (hx : x ∈ K) (y : E) :
    ‖x - bestApprox K y‖ ^ 2 ≤ inner ℝ (x - bestApprox K y) (x - y) := by
  simpa only [bestApprox_eq_self_of_mem hK hx] using
    norm_bestApprox_sub_sq_le_inner_sub ⟨x, hx⟩ hcl hK x y

/-- A trial point on the line from the current iterate to its predictor. -/
def hyperplaneTrial (x y : E) (t : ℝ) : E := x + t • (y - x)

/-- Trial points with steps in the unit interval lie in the convex feasible set. -/
theorem hyperplaneTrial_mem (hK : Convex ℝ K) {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : hyperplaneTrial x y t ∈ K := by
  have h := hK hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  convert h using 1
  dsimp only [hyperplaneTrial]
  module

/-- The dyadic trial passes the sufficient-separation condition. -/
def HyperplaneProjectionAccepts (F : E → E) (τ σ : ℝ) (x y : E) (i : ℕ) : Prop :=
  σ / τ * ‖x - y‖ ^ 2 ≤ inner ℝ (F (hyperplaneTrial x y ((1 / 2 : ℝ) ^ i))) (x - y)

/-- The projection onto the hyperplane through $z$ with normal $F(z)$.
For a zero normal this formula returns the input. -/
noncomputable def hyperplaneCorrection (F : E → E) (x z : E) : E :=
  x - (inner ℝ (F z) (x - z) / ‖F z‖ ^ 2) • F z

/-- The hyperplane projection backtracking terminates at every nonsolution,
and the accepted point strictly separates the iterate from all points
satisfying the opposite weak normal inequality. -/
theorem exists_min_hyperplaneProjectionAccepts_and_pos [CompleteSpace E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K) {x : E}
    (hx : x ∈ K) (hno : ¬IsVariationalInequalitySolution F 0 0 K x)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    let y := bestApprox K (x - τ • F x)
    ∃ i, HyperplaneProjectionAccepts F τ σ x y i ∧
      (∀ j < i, ¬HyperplaneProjectionAccepts F τ σ x y j) ∧
      0 < inner ℝ (F (hyperplaneTrial x y ((1 / 2 : ℝ) ^ i)))
        (x - hyperplaneTrial x y ((1 / 2 : ℝ) ^ i)) := by
  dsimp only
  classical
  let y := bestApprox K (x - τ • F x)
  let z (i : ℕ) := hyperplaneTrial x y ((1 / 2 : ℝ) ^ i)
  have hne : K.Nonempty := ⟨x, hx⟩
  have hy := bestApprox_mem hne hcl hK (x - τ • F x)
  have hxy : x - y ≠ 0 := by
    intro he
    exact hno ((isVariationalInequalitySolution_iff_scaledNaturalMap_eq_zero hne hcl hK hτ).mpr he)
  have hd : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxy)
  have hpos (i : ℕ) : 0 < (1 / 2 : ℝ) ^ i := pow_pos (by norm_num) _
  have hzK (i : ℕ) : z i ∈ K :=
    hyperplaneTrial_mem hK hx hy ⟨(hpos i).le, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hlim : Tendsto z atTop (𝓝 x) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa only [z, hyperplaneTrial, zero_smul, add_zero] using
      (tendsto_const_nhds (x := x)).add (h.smul_const (y - x))
  have hFlim : Tendsto (fun i => inner ℝ (F (z i)) (x - y))
      atTop (𝓝 (inner ℝ (F x) (x - y))) :=
    ((hF x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall hzK))).inner tendsto_const_nhds
  have hpair := norm_sub_bestApprox_sq_le_inner_sub hcl hK hx (x - τ • F x)
  rw [sub_sub_cancel, real_inner_smul_right,
    real_inner_comm (F x) (x - bestApprox K (x - τ • F x))] at hpair
  change ‖x - y‖ ^ 2 ≤ τ * inner ℝ (F x) (x - y) at hpair
  have hτpair : σ / τ * ‖x - y‖ ^ 2 < inner ℝ (F x) (x - y) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hτ, mul_comm _ τ]
    exact (mul_lt_of_lt_one_left hd hσ.2).trans_le hpair
  have hex : ∃ i, HyperplaneProjectionAccepts F τ σ x y i := by
    obtain ⟨i, hi⟩ := (hFlim.eventually (Ioi_mem_nhds hτpair)).exists
    exact ⟨i, hi.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j => Nat.find_min hex, ?_⟩
  let i := Nat.find hex
  have hi : HyperplaneProjectionAccepts F τ σ x y i := Nat.find_spec hex
  have hi' : 0 < inner ℝ (F (z i)) (x - y) := (mul_pos (div_pos hσ.1 hτ) hd).trans_le hi
  have he : x - z i = ((1 / 2 : ℝ) ^ i) • (x - y) := by dsimp only [z, hyperplaneTrial]; module
  change 0 < inner ℝ (F (z i)) (x - z i)
  rw [he, real_inner_smul_right]
  exact mul_pos (hpos i) hi'

/-- The hyperplane projection iteration uses the first accepted dyadic
trial. At a solution, the predictor equals the iterate, the first trial
is accepted, and the step continues the trajectory constantly. -/
def IsHyperplaneProjectionIteration
    (K : Set E) (F : E → E) (τ σ : ℝ) (x : ℕ → E) (i : ℕ → ℕ) : Prop :=
  x 0 ∈ K ∧ 0 < τ ∧ σ ∈ Ioo (0 : ℝ) 1 ∧
    ∀ k, let y := bestApprox K (x k - τ • F (x k))
      let z := hyperplaneTrial (x k) y ((1 / 2 : ℝ) ^ (i k))
      HyperplaneProjectionAccepts F τ σ (x k) y (i k) ∧
        (∀ j < i k, ¬HyperplaneProjectionAccepts F τ σ (x k) y j) ∧
        x (k + 1) = bestApprox K (hyperplaneCorrection F (x k) z)
