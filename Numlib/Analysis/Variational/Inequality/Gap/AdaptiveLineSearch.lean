/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.NewtonLineSearch

/-!
# Adaptive D-gap safeguarded Newton line search

When an adaptive update widens the weight interval, its merit can increase.
We control that increase uniformly in the number of updates.
-/

open Constrained Filter LineSearch Set Topology

namespace DGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → E} {x : E} {a b a₀ b₀ : ℝ}

local notation "I" => (LinearMap.id : E →ₗ[ℝ] E)

/-- The Euclidean D-gap increases when its positive weight interval widens. -/
theorem value_le_value_of_weight_interval_subset (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (ha : 0 < a) (haa : a ≤ a₀) (hab : a₀ < b₀) (hbb : b₀ ≤ b) :
    value K I F a₀ b₀ x ≤ value K I F a b x := by
  have nonneg (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) : 0 ≤ value K I F u v x := by
    rcases huv.eq_or_lt with rfl | h
    · simp [value]
    · exact value_nonneg hne hcl hcv isSymmetricCoercive_id.isCoercive
        isSymmetricCoercive_id.isSymmetric hu h F x
  have h₁ := nonneg a a₀ ha haa
  have h₂ := nonneg b₀ b ((ha.trans_le haa).trans hab) hbb
  simp only [value] at *
  linarith only [h₁, h₂]

/-- Halving the lower weight and doubling the upper weight increases the D-gap by at most
a factor that depends only on the original weight ratio. -/
theorem value_halve_double_le (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (ha : 0 < a) (haa : a ≤ a₀) (hab : a₀ < b₀) (hbb : b₀ ≤ b) :
    value K I F (a / 2) (2 * b) x ≤ (1 + 3 * (b₀ / (b₀ - a₀))) * value K I F a b x := by
  have ha₀ := ha.trans_le haa
  have hb₀ := ha₀.trans hab
  have hb := hb₀.trans_le hbb
  have hab' := ((haa.trans_lt hab).trans_le hbb)
  have hhalf : 0 < a / 2 := half_pos ha
  have hha : a / 2 < a := half_lt_self ha
  have hbd : b < 2 * b := by linarith
  let C := b₀ / (b₀ - a₀)
  have hC : 0 < C := div_pos hb₀ (sub_pos.mpr hab)
  have hratio : b ≤ C * (b - a) := by
    change b ≤ b₀ / (b₀ - a₀) * (b - a)
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hab)]
    have h := (mul_le_mul_of_nonneg_right haa hb₀.le).trans (mul_le_mul_of_nonneg_left hbb ha₀.le)
    nlinarith only [h]
  let r (c : ℝ) := residualNorm K F c x
  have hr (c : ℝ) : 0 ≤ r c := norm_nonneg _
  have hrhalf : r (a / 2) ≤ 2 * r a := by
    have h := (residualNorm_comparison hne hcl hcv hhalf hha F x).2
    change a / 2 * r (a / 2) ≤ a * r a at h
    apply le_of_mul_le_mul_left (a := a / 2) _ hhalf
    linarith only [h]
  have hlow : value K I F (a / 2) a x ≤ a * r a ^ 2 := by
    have hu := (value_residualNorm_bounds hne hcl hcv hhalf hha F x).1.2
    change value K I F (a / 2) a x ≤ (a - a / 2) / 2 * r (a / 2) ^ 2 at hu
    refine hu.trans ?_
    calc
      _ ≤ (a - a / 2) / 2 * (2 * r a) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr _) hrhalf 2) (by positivity)
      _ = a * r a ^ 2 := by ring
  have hlower := (value_residualNorm_bounds hne hcl hcv ha hab' F x).2.1.1
  change a * (b - a) / (2 * b) * r a ^ 2 ≤ value K I F a b x at hlower
  have hla : a ≤ (2 * C) * (a * (b - a) / (2 * b)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hratio ha.le]
  have hlow' : value K I F (a / 2) a x ≤ (2 * C) * value K I F a b x := calc
    _ ≤ a * r a ^ 2 := hlow
    _ ≤ ((2 * C) * (a * (b - a) / (2 * b))) * r a ^ 2 :=
      mul_le_mul_of_nonneg_right hla (sq_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlower (by positivity)
  have hu := (value_residualNorm_bounds hne hcl hcv hb hbd F x).1.2
  have hl := (value_residualNorm_bounds hne hcl hcv ha hab' F x).1.1
  change value K I F b (2 * b) x ≤ (2 * b - b) / 2 * r b ^ 2 at hu
  change (b - a) / 2 * r b ^ 2 ≤ value K I F a b x at hl
  have hhigh : value K I F b (2 * b) x ≤ C * value K I F a b x := calc
    _ ≤ (2 * b - b) / 2 * r b ^ 2 := hu
    _ ≤ (C * ((b - a) / 2)) * r b ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hratio]) (sq_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hC.le
  change _ ≤ (1 + 3 * C) * _
  simp only [value] at *
  linarith only [hlow', hhigh]

variable [CompleteSpace E]

/-- The adaptive D-gap update tests. The spectral threshold is written as the minimum
quadratic value of the symmetrized Jacobian on the unit sphere. -/
def adaptiveUpdateTest (K : Set E) (F : E → E) (ε a b c : ℝ) (x : E) : Prop :=
  let D := fderiv ℝ F x
  let least := sInf ((fun v => inner ℝ ((D + D.adjoint) v) v) '' Metric.sphere (0 : E) 1)
  value K I F a b x ≤ c ∧ ε * c < least ∧ least ≤ 2 * (a + b⁻¹ * ‖D‖ ^ 2)

/-- An infinite adaptive safeguarded Newton run. Each direction and the Armijo test use the
current weights. The tests at the current point determine the weights for the next iteration. -/
structure AdaptiveNewtonLineSearchRun {κ : Type*} {g : κ → E → ℝ}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (F : E → E) (ε ρ p γ : ℝ) (a b c : ℕ → ℝ) (x d : ℕ → E) (i : ℕ → ℕ)
    (update : ℕ → Bool) : Prop where
  update_iff : ∀ k, update k = true ↔
    adaptiveUpdateTest (inequalityFeasible g) F ε (a k) (b k) (c k) (x k)
  weights : ∀ k, (a (k + 1), b (k + 1), c (k + 1)) =
    if update k then (a k / 2, 2 * b k, c k / 2) else (a k, b k, c k)
  nonstationary : ∀ k, gradient (value (inequalityFeasible g) I F (a k) (b k)) (x k) ≠ 0
  direction : ∀ k,
    let f := value (inequalityFeasible g) I F (a k) (b k)
    ∃ H ∈ gradientNewtonModels hg hcv F (a k) (b k) (x k),
      ((¬ ∃ v, gradient f (x k) + H v = 0) ∧ d k = -gradient f (x k)) ∨
        (∃ v, gradient f (x k) + H v = 0 ∧
          ((satisfiesNewtonDescent f ρ p (x k) v ∧ d k = v) ∨
           (¬ satisfiesNewtonDescent f ρ p (x k) v ∧ d k = -gradient f (x k))))
  leastIndex : ∀ k,
    let f := value (inequalityFeasible g) I F (a k) (b k)
    IsDiniArmijoIndex f γ (-fderiv ℝ f (x k) (d k)) (x k) (d k) (i k)
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

variable {κ : Type*} {g : κ → E → ℝ}
  {hg : ∀ j, ContDiff ℝ 2 (g j)} {hcv : ∀ j, ConvexOn ℝ univ (g j)}
  {ε ρ p γ : ℝ} {a b c : ℕ → ℝ} {u : ℕ → Bool} {x d : ℕ → E}
  {i η : ℕ → ℕ} {y : E}

local notation "feasible" => inequalityFeasible g
local notation "θ" => value (inequalityFeasible g) I F

/-- An Armijo step decreases the D-gap evaluated at the weights used for that step. -/
theorem AdaptiveNewtonLineSearchRun.old_merit_decreases
    (h : AdaptiveNewtonLineSearchRun hg hcv F ε ρ p γ a b c x d i u)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (k : ℕ) :
    θ (a k) (b k) (x (k + 1)) ≤ θ (a k) (b k) (x k) := by
  let f := θ (a k) (b k)
  have hf : d k = -gradient f (x k) ∨ satisfiesNewtonDescent f ρ p (x k) (d k) := by
    obtain ⟨H, _, ⟨_, he⟩ | ⟨v, _, ⟨hs, he⟩ | ⟨_, he⟩⟩⟩ := h.direction k
    · exact Or.inl he
    · exact Or.inr (he.symm ▸ hs)
    · exact Or.inl he
  have hs : 0 ≤ -fderiv ℝ f (x k) (d k) := by
    rcases hf with he | he
    · rw [he, map_neg, neg_neg, ← inner_gradient_left, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    · exact (mul_nonneg hρ.le (Real.rpow_nonneg (norm_nonneg _) _)).trans he
  have hA := (h.leastIndex k).1
  change f (x k + dyadicStep (i k) • d k) ≤ f (x k) - γ * dyadicStep (i k) *
    (-fderiv ℝ f (x k) (d k)) at hA
  rw [h.next k]
  exact hA.trans (sub_le_self _ (mul_nonneg (mul_nonneg hγ (dyadicStep_pos _).le) hs))

/-- The lower and upper weights stay positive and bracket the initial interval,
and the positive update threshold is nonincreasing. -/
theorem AdaptiveNewtonLineSearchRun.weight_order
    (h : AdaptiveNewtonLineSearchRun hg hcv F ε ρ p γ a b c x d i u)
    (ha : 0 < a 0) (hab : a 0 < b 0) (hc : 0 < c 0) :
    (∀ k, 0 < a k ∧ a k ≤ a 0 ∧ b 0 ≤ b k ∧ 0 < c k) ∧ Antitone c := by
  have hP (k : ℕ) : 0 < a k ∧ a k ≤ a 0 ∧ b 0 ≤ b k ∧ 0 < c k := by
    induction k with
    | zero => exact ⟨ha, le_rfl, le_rfl, hc⟩
    | succ k ih =>
      have hb : 0 ≤ b k := (ha.trans hab).le.trans ih.2.2.1
      have hw := h.weights k
      cases hu : u k <;>
        simp only [hu, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at hw
      · rwa [hw.1, hw.2.1, hw.2.2]
      · rw [hw.1, hw.2.1, hw.2.2]
        exact ⟨half_pos ih.1, (half_le_self ih.1.le).trans ih.2.1,
          ih.2.2.1.trans (by linarith only [hb]), half_pos ih.2.2.2⟩
  refine ⟨hP, antitone_nat_of_succ_le fun k => ?_⟩
  have hw := h.weights k
  cases hu : u k <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at hw
  · exact hw.2.2.le
  · rw [hw.2.2]
    exact half_le_self (hP k).2.2.2.le

/-- With infinitely many adaptive updates, each accumulation point solves the original VI.
At an update, the new merit is bounded by a fixed multiple of the old threshold. Between updates
the current merit decreases. This controls the original merit everywhere along the tail. -/
theorem AdaptiveNewtonLineSearchRun.isSolution_of_frequently_update
    (h : AdaptiveNewtonLineSearchRun hg hcv F ε ρ p γ a b c x d i u)
    (hne : (feasible).Nonempty) (hcl : IsClosed feasible) (hconv : Convex ℝ feasible)
    (hF : Continuous F)
    (ha : 0 < a 0) (hab : a 0 < b 0) (hc : 0 < c 0) (hρ : 0 < ρ) (hγ : 0 ≤ γ)
    (hInf : ∃ᶠ k in atTop, u k = true)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y)) :
    IsVariationalInequalitySolution F 0 0 feasible y := by
  obtain ⟨hw, hanti⟩ := h.weight_order ha hab hc
  let C := 1 + 3 * (b 0 / (b 0 - a 0))
  have hC : 0 ≤ C := by
    have h₁ := (ha.trans hab).le
    have h₂ := (sub_pos.mpr hab).le
    dsimp [C]
    positivity
  let merit (k : ℕ) := θ (a k) (b k) (x k)
  have hup (k : ℕ) (hk : u k = true) : merit (k + 1) ≤ C * c k := by
    have he := h.weights k
    simp only [hk, ite_true, Prod.mk.injEq] at he
    have ht : merit k ≤ c k := ((h.update_iff k).mp hk).1
    change θ (a (k + 1)) (b (k + 1)) (x (k + 1)) ≤ _
    rw [he.1, he.2.1]
    exact (value_halve_double_le hne hcl hconv (hw k).1 (hw k).2.1 hab (hw k).2.2.1).trans
      (mul_le_mul_of_nonneg_left ((h.old_merit_decreases hρ hγ k).trans ht) hC)
  have hstay (k : ℕ) (hk : u k = false) : merit (k + 1) ≤ merit k := by
    have he := h.weights k
    simp only [hk, Bool.false_eq_true, ite_false, Prod.mk.injEq] at he
    change θ (a (k + 1)) (b (k + 1)) (x (k + 1)) ≤ _
    rw [he.1, he.2.1]
    exact h.old_merit_decreases hρ hγ k
  have htail (k : ℕ) (hk : u k = true) (j : ℕ) (hj : k + 1 ≤ j) : merit j ≤ C * c k := by
    induction j, hj using Nat.le_induction with
    | base => exact hup k hk
    | succ j hj ih =>
      cases hu : u j
      · exact (hstay j hu).trans ih
      · exact (hup j hu).trans
          (mul_le_mul_of_nonneg_left (hanti (Nat.le_of_succ_le hj)) hC)
  obtain ⟨σ, hσ, hσup⟩ := extraction_of_frequently_atTop hInf
  have hσc (n : ℕ) : c (σ n) ≤ c 0 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simpa using hanti (Nat.zero_le (σ 0))
    | succ n ih =>
      have he := h.weights (σ n)
      simp only [hσup n, ite_true, Prod.mk.injEq] at he
      have hle := hanti (Nat.succ_le_of_lt (hσ (Nat.lt_succ_self n)))
      rw [he.2.2] at hle
      rw [pow_succ, ← mul_assoc]
      linarith only [hle, ih]
  have hpow : Tendsto (fun n : ℕ => c 0 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul (c 0)
  have hc0 : Tendsto (c ∘ σ) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hw (σ n)).2.2.2.le) hσc hpow
  have hθ0 : Tendsto (fun k => θ (a 0) (b 0) (x k)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => eventually_atTop.mpr ?_
    have hlim : Tendsto (fun n => C * c (σ n)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using hc0.const_mul C
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
    change C * c (σ n) < δ at hn
    refine ⟨σ n + 1, fun j hj => ?_⟩
    have hm := value_le_value_of_weight_interval_subset hne hcl hconv
      (F := F) (x := x j) (hw j).1 (hw j).2.1 hab (hw j).2.2.1
    have hnθ := value_nonneg hne hcl hconv isSymmetricCoercive_id.isCoercive
      isSymmetricCoercive_id.isSymmetric ha hab F (x j)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnθ]
    exact (hm.trans (htail (σ n) (hσup n) j hj)).trans_lt hn
  have hcont : Continuous (θ (a 0) (b 0)) := continuousOn_univ.mp
    (continuousOn_value hne hcl hconv isSymmetricCoercive_id.isCoercive
      isSymmetricCoercive_id.isSymmetric ha (ha.trans hab) hF.continuousOn)
  have hval : θ (a 0) (b 0) y = 0 :=
    tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hy) (hθ0.comp hη.tendsto_atTop)
  exact (value_eq_zero_iff hne hcl hconv isSymmetricCoercive_id.isCoercive
    isSymmetricCoercive_id.isSymmetric ha hab F y).mp hval

/-- If there are no updates at or after an index, the subsequent run uses the weights
at that index. -/
theorem AdaptiveNewtonLineSearchRun.fixedWeight_tail
    (h : AdaptiveNewtonLineSearchRun hg hcv F ε ρ p γ a b c x d i u)
    {N : ℕ} (hN : ∀ k ≥ N, u k = false) :
    NewtonLineSearchRun hg hcv F (a N) (b N) ρ p γ
      (fun k => x (N + k)) (fun k => d (N + k)) (fun k => i (N + k)) := by
  have hw (k : ℕ) : a (N + k) = a N ∧ b (N + k) = b N := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := h.weights (N + k)
      simp only [hN _ (Nat.le_add_right _ _), Bool.false_eq_true, ite_false, Prod.mk.injEq] at he
      exact ⟨he.1.trans ih.1, he.2.1.trans ih.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    simpa only [(hw k).1, (hw k).2] using h.nonstationary (N + k)
  · intro k
    simpa only [(hw k).1, (hw k).2] using h.direction (N + k)
  · intro k
    simpa only [(hw k).1, (hw k).2] using h.leastIndex (N + k)
  · intro k
    simpa only [Nat.add_assoc] using h.next (N + k)

/-- Once the adaptive weights stop changing, the tail is the ordinary safeguarded Newton run. -/
theorem AdaptiveNewtonLineSearchRun.exists_fixedWeight_tail
    (h : AdaptiveNewtonLineSearchRun hg hcv F ε ρ p γ a b c x d i u)
    (ha : 0 < a 0) (hab : a 0 < b 0) (hc : 0 < c 0)
    (hfin : ∀ᶠ k in atTop, u k = false) :
    ∃ N, 0 < a N ∧ a N < b N ∧ NewtonLineSearchRun hg hcv F (a N) (b N) ρ p γ
      (fun k => x (N + k)) (fun k => d (N + k)) (fun k => i (N + k)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfin
  have hwN := (h.weight_order ha hab hc).1 N
  exact ⟨N, hwN.1, hwN.2.1.trans_lt (hab.trans_le hwN.2.2.1), h.fixedWeight_tail hN⟩

end DGap
