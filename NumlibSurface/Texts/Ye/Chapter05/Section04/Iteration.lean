import NumlibSurface.Texts.Ye.Chapter05.Section04

/-!
# Ye, §5.4. The printed infeasible-start iteration

The affine Newton equations contract the original residuals by the same
factor. The exact gap expansion identifies the sign condition needed by
the printed line search. The strict loop guard is already false at the
prescribed initialization.
-/

namespace Ye

open Matrix Set

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The original variables and their common residual scale. -/
structure InfeasibleInteriorState (m n : Type*) where
  /-- Primal vector. -/
  x : n → ℝ
  /-- Equality multiplier. -/
  y : m → ℝ
  /-- Dual slack vector. -/
  s : n → ℝ
  /-- Common factor on the initial residuals. -/
  theta : ℝ

/-- The prescribed initialization in Algorithm 5.2. -/
def infeasibleInteriorStart (ρ : ℝ) : InfeasibleInteriorState m n :=
  ⟨fun _ ↦ ρ, 0, fun _ ↦ ρ, 1⟩

/-- The affine and complementarity Newton equations of Algorithm 5.2. -/
def infeasibleInteriorNewtonSystem (P : LinearProgram m n) (q : InfeasibleInteriorState m n)
    (γ : ℝ) (d : (n → ℝ) × ((m → ℝ) × (n → ℝ))) : Prop :=
  P.A *ᵥ d.1 = P.b - P.A *ᵥ q.x ∧
  P.Aᵀ *ᵥ d.2.1 + d.2.2 = P.c - (P.Aᵀ *ᵥ q.y + q.s) ∧
  ∀ j, q.x j * d.2.2 j + q.s j * d.1 j =
    γ * ((q.x ⬝ᵥ q.s) / Fintype.card n) - q.x j * q.s j

/-- Take a common step along the infeasible Newton direction. -/
def infeasibleInteriorTrial (q : InfeasibleInteriorState m n)
    (d : (n → ℝ) × ((m → ℝ) × (n → ℝ))) (α : ℝ) : InfeasibleInteriorState m n :=
  ⟨q.x + α • d.1, q.y + α • d.2.1, q.s + α • d.2.2, (1 - α) * q.theta⟩

/-- The sum of absolute values of the primal vector and dual slack. -/
noncomputable def infeasibleInteriorOneNorm (q : InfeasibleInteriorState m n) : ℝ :=
  (∑ j, |q.x j|) + ∑ j, |q.s j|

/-- Both conditions of the loop guard in the printed Algorithm 5.2. -/
def infeasibleInteriorGuard (ρ ε : ℝ) (q : InfeasibleInteriorState m n) : Prop :=
  ε < q.x ⬝ᵥ q.s ∧ infeasibleInteriorOneNorm q < 2 / (q.theta * ρ) * (q.x ⬝ᵥ q.s)

/-- The line search tests the entire step interval in the one-sided
neighborhood and uses the gap envelope printed in Algorithm 5.2. -/
def infeasibleInteriorAdmissible (P : LinearProgram m n) (ρ η γ : ℝ)
    (q : InfeasibleInteriorState m n) (d : (n → ℝ) × ((m → ℝ) × (n → ℝ))) : Set ℝ :=
  let q₀ : InfeasibleInteriorState m n := infeasibleInteriorStart ρ
  {t ∈ Icc (0 : ℝ) 1 | ∀ α ∈ Icc 0 t,
    let r := infeasibleInteriorTrial q d α
    (r.x, (r.y, r.s)) ∈ infeasibleStartingNeighborhood P q₀.x (q₀.y, q₀.s) η ∧
      r.x ⬝ᵥ r.s ≤ (1 - α * (1 - γ)) * (q.x ⬝ᵥ q.s)}

/-- **Algorithm 5.2** of [ye1997interior], with the printed guard and gap
envelope. The search interval ends at the full Newton step. A run is
extended by its terminal point after the guard fails. -/
def infeasibleInteriorRun (P : LinearProgram m n) (ρ η γ ε : ℝ)
    (run : ℕ → InfeasibleInteriorState m n) : Prop :=
  run 0 = infeasibleInteriorStart ρ ∧ ∀ k,
    (infeasibleInteriorGuard ρ ε (run k) →
      ∃ d, infeasibleInteriorNewtonSystem P (run k) γ d ∧
        ∃ α, IsGreatest (infeasibleInteriorAdmissible P ρ η γ (run k) d) α ∧
          run (k + 1) = infeasibleInteriorTrial (run k) d α) ∧
    (¬ infeasibleInteriorGuard ρ ε (run k) → run (k + 1) = run k)

/-- **Equation (5.18)** of [ye1997interior]. The two residuals contract
by the same factor along any infeasible Newton direction. -/
theorem infeasibleInteriorTrial_residuals {P : LinearProgram m n} {q : InfeasibleInteriorState m n}
    {γ : ℝ} {d : (n → ℝ) × ((m → ℝ) × (n → ℝ))}
    (hd : infeasibleInteriorNewtonSystem P q γ d) (α : ℝ) :
    let r := infeasibleInteriorTrial q d α
    P.A *ᵥ r.x - P.b = (1 - α) • (P.A *ᵥ q.x - P.b) ∧
      P.Aᵀ *ᵥ r.y + r.s - P.c = (1 - α) • (P.Aᵀ *ᵥ q.y + q.s - P.c) := by
  dsimp [infeasibleInteriorTrial]
  constructor
  · rw [mulVec_add, mulVec_smul, hd.1, sub_smul, one_smul, smul_sub, smul_sub]
    abel
  · rw [mulVec_add, mulVec_smul, add_add_add_comm, ← smul_add, hd.2.1,
      sub_smul, one_smul, smul_sub, smul_sub]
    abel

/-- The exact gap contains a quadratic cross term. -/
theorem infeasibleInteriorTrial_gap [Nonempty n] {P : LinearProgram m n}
    {q : InfeasibleInteriorState m n} {γ : ℝ} {d : (n → ℝ) × ((m → ℝ) × (n → ℝ))}
    (hd : infeasibleInteriorNewtonSystem P q γ d) (α : ℝ) :
    let r := infeasibleInteriorTrial q d α
    r.x ⬝ᵥ r.s = (1 - α * (1 - γ)) * (q.x ⬝ᵥ q.s) + α ^ 2 * (d.1 ⬝ᵥ d.2.2) := by
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset n) = Finset.univ) fun j _ ↦ hd.2.2 j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  change q.x ⬝ᵥ d.2.2 + q.s ⬝ᵥ d.1 =
    ↑(Fintype.card n) * (γ * ((q.x ⬝ᵥ q.s) / ↑(Fintype.card n))) - q.x ⬝ᵥ q.s at hsum
  rw [dotProduct_comm q.s d.1] at hsum
  have hn : (Fintype.card n : ℝ) ≠ 0 := by positivity
  have hlin : q.x ⬝ᵥ d.2.2 + d.1 ⬝ᵥ q.s = (γ - 1) * (q.x ⬝ᵥ q.s) := by
    rw [hsum]
    field_simp [hn]
  simp only [infeasibleInteriorTrial, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  linear_combination α * hlin

/-- At a positive step, the printed gap envelope holds exactly when the
cross term is nonpositive. -/
theorem infeasibleInteriorTrial_gapEnvelope_iff [Nonempty n] {P : LinearProgram m n}
    {q : InfeasibleInteriorState m n} {γ α : ℝ}
    {d : (n → ℝ) × ((m → ℝ) × (n → ℝ))}
    (hd : infeasibleInteriorNewtonSystem P q γ d) (hα : 0 < α) :
    let r := infeasibleInteriorTrial q d α
    r.x ⬝ᵥ r.s ≤ (1 - α * (1 - γ)) * (q.x ⬝ᵥ q.s) ↔ d.1 ⬝ᵥ d.2.2 ≤ 0 := by
  dsimp only
  rw [infeasibleInteriorTrial_gap hd α, add_le_iff_nonpos_right]
  constructor
  · intro h
    exact le_of_not_gt fun hp ↦ (not_lt_of_ge h) (mul_pos (pow_pos hα _) hp)
  · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)

omit [Fintype m] in
/-- The radius test is exactly at equality at the printed initialization. -/
theorem infeasibleInteriorStart_guard_equality {ρ : ℝ} (hρ : 0 < ρ) :
    let q : InfeasibleInteriorState m n := infeasibleInteriorStart ρ
    infeasibleInteriorOneNorm q = 2 / (q.theta * ρ) * (q.x ⬝ᵥ q.s) := by
  simp [infeasibleInteriorStart, infeasibleInteriorOneNorm, abs_of_pos hρ,
    dotProduct, nsmul_eq_mul]
  field_simp [hρ.ne']
  ring

/-- The strict loop guard in the source makes every printed run stay at
its initial point. -/
theorem infeasibleInteriorRun_eq_start {P : LinearProgram m n} {ρ η γ ε : ℝ}
    (hρ : 0 < ρ) {run : ℕ → InfeasibleInteriorState m n}
    (hrun : infeasibleInteriorRun P ρ η γ ε run) :
    ∀ k, run k = infeasibleInteriorStart ρ := by
  have hguard :
      ¬ infeasibleInteriorGuard ρ ε (infeasibleInteriorStart ρ : InfeasibleInteriorState m n) :=
    fun h ↦ (ne_of_lt h.2) (infeasibleInteriorStart_guard_equality hρ)
  intro k
  induction k with
  | zero => exact hrun.1
  | succ k ih => exact ((hrun.2 k).2 (ih.symm ▸ hguard)).trans ih

/-- A stationary run of the strict-guard iteration exists at the start. -/
theorem infeasibleInteriorRun_const (P : LinearProgram m n) {ρ : ℝ}
    (hρ : 0 < ρ) (η γ ε : ℝ) :
    infeasibleInteriorRun P ρ η γ ε (fun _ ↦ infeasibleInteriorStart ρ) := by
  refine ⟨rfl, fun _ ↦ ⟨fun h ↦ ?_, fun _ ↦ rfl⟩⟩
  exact ((ne_of_lt h.2) (infeasibleInteriorStart_guard_equality hρ)).elim


/-- **Theorem 5.14** of [ye1997interior] fails for the printed guard.
A one-dimensional LP has an optimum within radius one, yet the
algorithm stays at gap one when the tolerance is one half. -/
theorem theorem_5_14_counterexample :
    ∃ P : LinearProgram Unit Unit,
      (∃ x ∈ P.primalFeasible, ∃ ys ∈ P.dualFeasible,
        P.dualityGap x ys = 0 ∧ ∀ j, x j ≤ 1 ∧ ys.2 j ≤ 1) ∧
      ∃ run, infeasibleInteriorRun P 1 (1 / 2) (1 / 2) (1 / 2) run ∧
        ∀ k, (1 / 2 : ℝ) < (run k).x ⬝ᵥ (run k).s := by
  let P : LinearProgram Unit Unit := ⟨1, 1, 1⟩
  refine ⟨P, ?_, ⟨fun _ ↦ infeasibleInteriorStart 1,
    infeasibleInteriorRun_const P one_pos _ _ _, fun _ ↦ ?_⟩⟩
  · have hx : (1 : Unit → ℝ) ∈ P.primalFeasible := by
      change (1 : Matrix Unit Unit ℝ) *ᵥ (1 : Unit → ℝ) = 1 ∧ 0 ≤ (1 : Unit → ℝ)
      simp
    have hy : ((1 : Unit → ℝ), (0 : Unit → ℝ)) ∈ P.dualFeasible := by
      change (1 : Matrix Unit Unit ℝ)ᵀ *ᵥ (1 : Unit → ℝ) + 0 = 1 ∧ 0 ≤ (0 : Unit → ℝ)
      simp
    refine ⟨1, hx, (1, 0), hy, ?_, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    rw [LinearProgram.dualityGap_eq_dotProduct hx hy, dotProduct_zero]
  · norm_num [infeasibleInteriorStart, dotProduct]

/-- **Lemma 5.15** of [ye1997interior] cannot give a positive step for the
printed gap envelope from absolute cross-term bounds alone. -/
theorem lemma_5_15_counterexample :
    ∃ (P : LinearProgram Unit Unit) (q : InfeasibleInteriorState Unit Unit)
      (d : (Unit → ℝ) × ((Unit → ℝ) × (Unit → ℝ))),
      (q.x, (q.y, q.s)) ∈ infeasibleStartingNeighborhood P
        (fun _ ↦ 1) (0, fun _ ↦ 1) (1 / 2) ∧
      infeasibleInteriorNewtonSystem P q (1 / 2) d ∧
      (∀ j, |d.1 j * d.2.2 j - (1 / 2) * (d.1 ⬝ᵥ d.2.2) / Fintype.card Unit| ≤ 1 / 2) ∧
      |d.1 ⬝ᵥ d.2.2| ≤ 1 / 2 ∧
      ∀ α ∈ infeasibleInteriorAdmissible P 1 (1 / 2) (1 / 2) q d, α = 0 := by
  let P : LinearProgram Unit Unit := ⟨1, fun _ ↦ 3 / 4, fun _ ↦ 3 / 4⟩
  let q : InfeasibleInteriorState Unit Unit := infeasibleInteriorStart 1
  let d : (Unit → ℝ) × ((Unit → ℝ) × (Unit → ℝ)) :=
    (fun _ ↦ -1 / 4, 0, fun _ ↦ -1 / 4)
  have hd : infeasibleInteriorNewtonSystem P q (1 / 2) d := by
    refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      norm_num [P, q, d, infeasibleInteriorStart, dotProduct, Pi.sub_apply, Pi.add_apply]
  refine ⟨P, q, d, ?_, hd, ?_, ?_, ?_⟩
  · norm_num [infeasibleStartingNeighborhood, q, infeasibleInteriorStart, dotProduct]
  · intro j
    norm_num [d, dotProduct]
  · norm_num [d, dotProduct]
  · intro α hα
    by_contra hne
    have ha : 0 < α := lt_of_le_of_ne hα.1.1 (Ne.symm hne)
    have he := (hα.2 α ⟨hα.1.1, le_rfl⟩).2
    have hc := (infeasibleInteriorTrial_gapEnvelope_iff hd ha).mp he
    norm_num [d, dotProduct] at hc

end Ye
