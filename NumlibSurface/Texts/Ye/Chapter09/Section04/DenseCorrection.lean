/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseMultiplierProbe
import NumlibSurface.Texts.Ye.Chapter09.Section04.ShiftedCandidate
import Mathlib.Data.List.MinMax
import Numlib.Analysis.Normed.Lp.PiLp
import NumlibSurface.Texts.Ye.Chapter01.Section03.QuadraticProgram

/-!
# Ye, Section 9.4.3: Counted shifted basis solves and boundary roots

One dense elimination computes the shifted trial and all basis solves.
Comparing the cached squared column norms selects the correction
direction, and the boundary equation is a scalar quadratic.
-/

open Matrix WithLp Subproblem
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace Ye

private noncomputable def denseCorrectionRhs {r : ℕ} (g : Fin r → ℝ) :
    Matrix (Fin r) (Fin (r + 1)) ℝ :=
  fun i j ↦ Fin.cases (-g i) (fun k ↦ if i = k then 1 else 0) j

/-- **§9.4.3** of [ye1997interior]. One counted solve with the
augmented right-hand side stores the trial and every shifted basis column. -/
noncomputable def indefiniteQpDenseCorrectionSolves {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℝ) (g : Fin r → ℝ) (μ : ℝ) :
    Option (Matrix (Fin r) (Fin (r + 1)) ℝ) × ℕ :=
  let out := densePositiveSolve (r + 1) r (H + μ • (1 : Matrix (Fin r) (Fin r) ℝ))
    (denseCorrectionRhs g)
  (out.1, out.2 + 2 * r ^ 2 + r)

/-- **§9.4.3** of [ye1997interior]. A positive-definite corrected shift
returns the trial column and all unit right-hand side solutions. -/
theorem indefiniteQpDenseCorrectionSolves_spec {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℝ) (g : Fin r → ℝ) (μ : ℝ)
    (h : (H + μ • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef) :
    ∃ X, (indefiniteQpDenseCorrectionSolves H g μ).1 = some X ∧
      (H + μ • (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ (fun i ↦ X i 0) = -g ∧
      ∀ j : Fin r, (H + μ • (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ (fun i ↦ X i j.succ) =
        Pi.single j 1 := by
  let A := H + μ • (1 : Matrix (Fin r) (Fin r) ℝ)
  let rhs := denseCorrectionRhs g
  have hS := (densePositiveSolve_isSome_iff h.1.isSymm rhs).mpr h
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hS
  have hprod := densePositiveSolve_correct hX
  refine ⟨X, hX, ?_, ?_⟩
  · funext i
    exact congrFun (congrFun hprod i) 0
  · intro j
    funext i
    have hh := congrFun (congrFun hprod i) j.succ
    change (A *ᵥ (fun i ↦ X i j.succ)) i = rhs i j.succ at hh
    simpa [rhs, denseCorrectionRhs, Pi.single_apply] using hh

/-- **§9.4.3** of [ye1997interior]. Sharing the elimination over all
right-hand sides keeps the final solve cubic. -/
theorem indefiniteQpDenseCorrectionSolves_operations_le {r n : ℕ} (hr : r ≤ n) (hn : 1 ≤ n)
    (H : Matrix (Fin r) (Fin r) ℝ) (g : Fin r → ℝ) (μ : ℝ) :
    (indefiniteQpDenseCorrectionSolves H g μ).2 ≤ 17 * n ^ 3 := by
  have h := densePositiveSolve_operations_le_cubic hr (Nat.succ_le_succ hr) hn
    (H + μ • (1 : Matrix (Fin r) (Fin r) ℝ)) (denseCorrectionRhs g)
  have hr₂ : r ^ 2 ≤ n ^ 2 := by gcongr
  have hn₂ : n ≤ n ^ 2 := by simpa only [mul_one, pow_two] using Nat.mul_le_mul_left n hn
  have hn₃ : n ^ 2 ≤ n ^ 3 := calc
    _ = n ^ 2 * 1 := (mul_one _).symm
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring
  change _ + 2 * r ^ 2 + r ≤ _
  linarith only [h, hr₂, hr, hn₂, hn₃]

private noncomputable def denseColumnScores {r : ℕ}
    (X : Matrix (Fin r) (Fin (r + 1)) ℝ) : List (Fin r × ℝ) :=
  (List.finRange r).map fun k ↦ (k, ∑ i, (X i k.succ) ^ 2)

/-- **§9.4.3** of [ye1997interior]. Score each shifted basis column
once and choose the largest score by a linear scan. -/
noncomputable def indefiniteQpDenseCorrectionIndex {r : ℕ}
    (X : Matrix (Fin r) (Fin (r + 1)) ℝ) : Option (Fin r) × ℕ :=
  (((denseColumnScores X).argmax Prod.snd).map Prod.fst, 2 * r ^ 2 + r)

/-- **§9.4.3** of [ye1997interior]. The selected index maximizes the
norm of a shifted basis column. -/
theorem indefiniteQpDenseCorrectionIndex_spec {r : ℕ} [Nonempty (Fin r)]
    (X : Matrix (Fin r) (Fin (r + 1)) ℝ) :
    ∃ i, (indefiniteQpDenseCorrectionIndex X).1 = some i ∧
      ∀ j : Fin r, ‖(toLp 2 (fun k ↦ X k j.succ) : EuclideanSpace ℝ (Fin r))‖ ≤
        ‖(toLp 2 (fun k ↦ X k i.succ) : EuclideanSpace ℝ (Fin r))‖ := by
  classical
  let l := denseColumnScores X
  have hmem (j : Fin r) : (j, ∑ k, (X k j.succ) ^ 2) ∈ l :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hl : l ≠ [] := by
    obtain ⟨j⟩ := (inferInstance : Nonempty (Fin r))
    exact List.ne_nil_of_mem (hmem j)
  cases he : l.argmax Prod.snd with
  | none => exact (hl (List.argmax_eq_none.mp he)).elim
  | some s =>
    have hs : s ∈ l.argmax Prod.snd := by simp [he]
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.argmax_mem hs)
    refine ⟨i, ?_, fun j ↦ ?_⟩
    · change (l.argmax Prod.snd).map Prod.fst = some i
      rw [he]
      rfl
    · have h := List.le_of_mem_argmax (hmem j) hs
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using h

/-- **§9.4.3** of [ye1997interior]. The two line intersections with the
radius-`α` sphere are obtained from the scalar quadratic formula. -/
noncomputable def indefiniteQpBoundaryRoots {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v y : E) (α : ℝ) : ℝ × ℝ :=
  let a := ‖y‖ ^ 2
  let b := ⟪v, y⟫
  let d := Real.sqrt (b ^ 2 + a * (α ^ 2 - ‖v‖ ^ 2))
  ((-b + d) / a, (-b - d) / a)

/-- **§9.4.3** of [ye1997interior]. Both computed roots meet the ball
boundary, and any boundary correction uses one of them. -/
theorem indefiniteQpBoundaryRoots_spec {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v y : E} {α τ : ℝ}
    (hy : y ≠ 0) (hv : ‖v‖ ≤ α) :
    let roots := indefiniteQpBoundaryRoots v y α
    ‖v + τ • y‖ = α ↔ τ = roots.1 ∨ τ = roots.2 := by
  let a := ‖y‖ ^ 2
  let b := ⟪v, y⟫
  let d := Real.sqrt (b ^ 2 + a * (α ^ 2 - ‖v‖ ^ 2))
  have ha : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hα : 0 ≤ α := (norm_nonneg _).trans hv
  have hD : 0 ≤ b ^ 2 + a * (α ^ 2 - ‖v‖ ^ 2) :=
    add_nonneg (sq_nonneg _) (mul_nonneg ha.le
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hv 2)))
  have hd : d ^ 2 = b ^ 2 + a * (α ^ 2 - ‖v‖ ^ 2) := Real.sq_sqrt hD
  have he : ‖v + τ • y‖ ^ 2 = ‖v‖ ^ 2 + 2 * b * τ + a * τ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [a, b]
    ring
  change ‖v + τ • y‖ = α ↔ τ = (-b + d) / a ∨ τ = (-b - d) / a
  rw [← sq_eq_sq₀ (norm_nonneg _) hα, he, eq_div_iff ha.ne', eq_div_iff ha.ne']
  have hEq : ‖v‖ ^ 2 + 2 * b * τ + a * τ ^ 2 = α ^ 2 ↔ (a * τ + b) ^ 2 = d ^ 2 := by
    constructor
    · intro hh
      have ht := congrArg (fun x : ℝ ↦ a * x) hh
      nlinarith only [ht, hd]
    · intro hh
      apply mul_left_cancel₀ ha.ne'
      nlinarith only [hh, hd]
  rw [hEq, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left
      linarith only [h]
    · right
      linarith only [h]
  · rintro (h | h)
    · left
      linarith only [h]
    · right
      linarith only [h]

/-- **§9.4.3** of [ye1997interior]. Scoring all columns and scanning
their scores costs at most three ambient cubic units. -/
theorem indefiniteQpDenseCorrectionIndex_operations_le {r n : ℕ} (hr : r ≤ n) (hn : 1 ≤ n)
    (X : Matrix (Fin r) (Fin (r + 1)) ℝ) :
    (indefiniteQpDenseCorrectionIndex X).2 ≤ 3 * n ^ 3 := by
  have hr₂ : r ^ 2 ≤ n ^ 2 := by gcongr
  have hn₂ : n ≤ n ^ 2 := by simpa only [mul_one, pow_two] using Nat.mul_le_mul_left n hn
  have hn₃ : n ^ 2 ≤ n ^ 3 := calc
    _ = n ^ 2 * 1 := (mul_one _).symm
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring
  change 2 * r ^ 2 + r ≤ _
  linarith only [hr, hr₂, hn₂, hn₃]

private noncomputable def denseBoundaryRoots {r : ℕ} (v y : Fin r → ℝ) (α : ℝ) : ℝ × ℝ :=
  let a := y ⬝ᵥ y
  let b := v ⬝ᵥ y
  let d := Real.sqrt (b ^ 2 + a * (α ^ 2 - v ⬝ᵥ v))
  ((-b + d) / a, (-b - d) / a)

private theorem denseBoundaryRoots_eq {r : ℕ} (v y : Fin r → ℝ) (α : ℝ) :
    denseBoundaryRoots v y α =
      indefiniteQpBoundaryRoots (toLp 2 v : EuclideanSpace ℝ (Fin r)) (toLp 2 y) α := by
  unfold denseBoundaryRoots indefiniteQpBoundaryRoots
  simp only [dotProduct_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial,
    dotProduct_comm y v]

/-- **§9.4.3** of [ye1997interior]. Compute the two boundary intersections
and compare their models with the uncorrected model. The count includes
three model evaluations, the scalar quadratic formula, and the comparisons. -/
noncomputable def indefiniteQpDenseBestBoundaryTrial {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℝ) (g v y : Fin r → ℝ) (α : ℝ) :
    (Fin r → ℝ) × ℕ :=
  let roots := denseBoundaryRoots v y α
  let plus := v + roots.1 • y
  let minus := v + roots.2 • y
  let q := quadraticProgramObjective H g
  let qPlus := q plus
  let qMinus := q minus
  let qDirect := q v
  let boundary := if qPlus ≤ qMinus then plus else minus
  let result := if qDirect ≤ min qPlus qMinus then v else boundary
  (result, 6 * r ^ 2 + 22 * r + 30)

/-- **§9.4.3** of [ye1997interior]. The selected trial is feasible
and its quadratic model is at most that of the direct trial or of
either boundary correction along the selected direction. -/
theorem indefiniteQpDenseBestBoundaryTrial_spec {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℝ) (g : Fin r → ℝ)
    {v y : Fin r → ℝ} {α : ℝ} (hy : y ≠ 0)
    (hv : ‖(toLp 2 v : EuclideanSpace ℝ (Fin r))‖ ≤ α) :
    let z := (indefiniteQpDenseBestBoundaryTrial H g v y α).1
    ‖(toLp 2 z : EuclideanSpace ℝ (Fin r))‖ ≤ α ∧
      quadraticProgramObjective H g z ≤ quadraticProgramObjective H g v ∧
      ∀ τ : ℝ, ‖(toLp 2 (v + τ • y) : EuclideanSpace ℝ (Fin r))‖ = α →
        quadraticProgramObjective H g z ≤ quadraticProgramObjective H g (v + τ • y) := by
  dsimp only
  let roots := denseBoundaryRoots v y α
  let plus := v + roots.1 • y
  let minus := v + roots.2 • y
  let q := quadraticProgramObjective H g
  let boundary := if q plus ≤ q minus then plus else minus
  let z := if q v ≤ min (q plus) (q minus) then v else boundary
  have hye : (toLp 2 y : EuclideanSpace ℝ (Fin r)) ≠ 0 := by simpa
  have hroot (τ : ℝ) : ‖(toLp 2 (v + τ • y) : EuclideanSpace ℝ (Fin r))‖ = α ↔
      τ = roots.1 ∨ τ = roots.2 := by
    rw [toLp_add, toLp_smul, show roots = _ from denseBoundaryRoots_eq v y α]
    exact indefiniteQpBoundaryRoots_spec hye hv
  have hplus : ‖(toLp 2 plus : EuclideanSpace ℝ (Fin r))‖ = α :=
    (hroot roots.1).mpr (Or.inl rfl)
  have hminus : ‖(toLp 2 minus : EuclideanSpace ℝ (Fin r))‖ = α :=
    (hroot roots.2).mpr (Or.inr rfl)
  have hb : ‖(toLp 2 boundary : EuclideanSpace ℝ (Fin r))‖ = α := by
    dsimp only [boundary]
    split <;> assumption
  have hz : ‖(toLp 2 z : EuclideanSpace ℝ (Fin r))‖ ≤ α := by
    dsimp only [z]
    split
    · exact hv
    · exact hb.le
  have hval : q z = min (q v) (min (q plus) (q minus)) := by
    have he : q boundary = min (q plus) (q minus) := by
      dsimp only [boundary]
      rw [min_def]
      split <;> rfl
    dsimp only [z]
    rw [← he, min_def]
    split <;> rfl
  change ‖(toLp 2 z : EuclideanSpace ℝ (Fin r))‖ ≤ α ∧
    q z ≤ q v ∧ ∀ τ : ℝ, ‖(toLp 2 (v + τ • y) : EuclideanSpace ℝ (Fin r))‖ = α →
      q z ≤ q (v + τ • y)
  refine ⟨hz, hval ▸ min_le_left _ _, ?_⟩
  intro τ hτ
  rcases (hroot τ).mp hτ with he | he
  · rw [he]
    change q z ≤ q plus
    rw [hval]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [he]
    change q z ≤ q minus
    rw [hval]
    exact (min_le_right _ _).trans (min_le_right _ _)

/-- **§9.4.3** of [ye1997interior]. Boundary roots and model
comparisons cost at most sixty ambient cubic units. -/
theorem indefiniteQpDenseBestBoundaryTrial_operations_le {r n : ℕ} (hr : r ≤ n) (hn : 1 ≤ n)
    (H : Matrix (Fin r) (Fin r) ℝ) (g v y : Fin r → ℝ) (α : ℝ) :
    (indefiniteQpDenseBestBoundaryTrial H g v y α).2 ≤ 60 * n ^ 3 := by
  have hr₂ : r ^ 2 ≤ n ^ 2 := by gcongr
  have hn₂ : n ≤ n ^ 2 := by simpa only [mul_one, pow_two] using Nat.mul_le_mul_left n hn
  have hn₃ : n ^ 2 ≤ n ^ 3 := calc
    _ = n ^ 2 * 1 := (mul_one _).symm
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring
  change 6 * r ^ 2 + 22 * r + 30 ≤ _
  linarith only [hr, hn, hr₂, hn₂, hn₃]

/-- **§9.4.3** of [ye1997interior]. Given the reduced matrix, the counted
search and final correction use at most eighty ambient cubic units
per midpoint plus one such unit for the final candidate. -/
theorem indefiniteQpDensePhase_operations_le {r n : ℕ} (hr : r ≤ n) (hn : 1 ≤ n)
    (H : Matrix (Fin r) (Fin r) ℝ) (g v y : Fin r → ℝ) (α a b μ : ℝ) (k : ℕ)
    (X : Matrix (Fin r) (Fin (r + 1)) ℝ) :
    (indefiniteQpDenseMultiplierBisection H g α a b k).2 +
        (indefiniteQpDenseCorrectionSolves H g μ).2 +
          (indefiniteQpDenseCorrectionIndex X).2 +
            (indefiniteQpDenseBestBoundaryTrial H g v y α).2 ≤ (k + 1) * (80 * n ^ 3) := by
  have h₁ := indefiniteQpDenseMultiplierBisection_operations_le hr hn H g α a b k
  have h₂ := indefiniteQpDenseCorrectionSolves_operations_le hr hn H g μ
  have h₃ := indefiniteQpDenseCorrectionIndex_operations_le hr hn X
  have h₄ := indefiniteQpDenseBestBoundaryTrial_operations_le hr hn H g v y α
  nlinarith only [h₁, h₂, h₃, h₄, Nat.zero_le (k * n ^ 3)]

end Ye
