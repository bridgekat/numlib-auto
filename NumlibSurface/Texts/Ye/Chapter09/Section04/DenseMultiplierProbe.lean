/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Direct.DensePositiveSolve
import NumlibSurface.Texts.Ye.Chapter09.Section04.MultiplierSearch
import Numlib.Analysis.Matrix.ToEuclideanLin

/-!
# Ye, Section 9.4.3: One counted bisection probe

A positive-pivot solve checks definiteness and provides the resolvent
required by the radius test. All comparisons and scalar arithmetic are
counted in the dense matrix representation.
-/

open Matrix WithLp Subproblem
open scoped Matrix.Norms.L2Operator

namespace Ye

private noncomputable def denseShiftMatrix {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (μ : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j ↦ if i = j then H i j + μ else H i j

private theorem denseShiftMatrix_eq {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (μ : ℝ) : denseShiftMatrix H μ = H + μ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [denseShiftMatrix, h]

/-- **§9.4.3** of [ye1997interior]. The midpoint probe uses the dense
positive-pivot solve, then compares the squared radius with the squared
step norm. It charges separately for the shift, right-hand side, and norm test. -/
noncomputable def indefiniteQpDenseMultiplierProbe {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℝ) (g : Fin r → ℝ) (α μ : ℝ) : Bool × ℕ :=
  let out := densePositiveSolve 1 r (denseShiftMatrix H μ) (fun i _ ↦ -g i)
  match out.1 with
  | none => (false, out.2 + 2 * r)
  | some X => (decide ((∑ i, (X i 0) ^ 2) ≤ α ^ 2), out.2 + 4 * r + 2)

/-- **§9.4.3** of [ye1997interior]. The counted matrix probe agrees
with the operator-based definiteness and radius test. -/
theorem indefiniteQpDenseMultiplierProbe_accepts_iff {r : ℕ} [Nonempty (Fin r)]
    (H : Matrix (Fin r) (Fin r) ℝ) (g : Fin r → ℝ)
    (hH : H.IsSymm) {α μ : ℝ} (hα : 0 ≤ α) :
    let T := toEuclideanCLM (n := Fin r) (𝕜 := ℝ) H
    let hT : (T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hH)
    (indefiniteQpDenseMultiplierProbe H g α μ).1 ↔
      indefiniteQpShiftAccepts (toLp 2 g) T hT α μ := by
  let T := toEuclideanCLM (n := Fin r) (𝕜 := ℝ) H
  let hT : (T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hH)
  let A := denseShiftMatrix H μ
  let rhs : Matrix (Fin r) (Fin 1) ℝ := fun i _ ↦ -g i
  have hA : A.IsSymm := by
    rw [show A = _ from denseShiftMatrix_eq H μ]
    simp [Matrix.IsSymm, hH.eq]
  have hAt : toEuclideanCLM (n := Fin r) (𝕜 := ℝ) A =
      T + μ • (1 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) := by
    rw [show A = _ from denseShiftMatrix_eq H μ]
    exact toEuclideanCLM_add_smul_one H μ
  have hp : A.PosDef ↔ -leftmost hT < μ := by
    rw [posDef_iff_isSymmetricCoercive]
    change ((toEuclideanCLM (n := Fin r) (𝕜 := ℝ) A :
      EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
      EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).IsSymmetricCoercive ↔ _
    rw [hAt]
    exact isSymmetricCoercive_add_smul_iff (hH := hT) μ
  have hcheck := (densePositiveSolve_isSome_iff hA rhs).trans hp
  change (indefiniteQpDenseMultiplierProbe H g α μ).1 ↔
    -leftmost hT < μ ∧ ‖step (toLp 2 g) T μ‖ ≤ α
  cases hs : (densePositiveSolve 1 r A rhs).1 with
  | none =>
    have hreject : ¬ -leftmost hT < μ := by simpa only [hs, Option.isSome_none,
      Bool.false_eq_true, false_iff] using hcheck
    have hn : (indefiniteQpDenseMultiplierProbe H g α μ).1 = false := by
      unfold indefiniteQpDenseMultiplierProbe
      dsimp only
      rw [show (densePositiveSolve 1 r (denseShiftMatrix H μ) (fun i _ ↦ -g i)).1 = none from hs]
    simp [hn, hreject]
  | some X =>
    have hpos : -leftmost hT < μ := by
      simpa [hs] using hcheck
    let v : Fin r → ℝ := fun i ↦ X i 0
    have hsol : A *ᵥ v = -g := by
      funext i
      exact congrFun (congrFun (densePositiveSolve_correct hs) i) 0
    have hshift : (T + μ • (1 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)))
        (toLp 2 v) = -(toLp 2 g : EuclideanSpace ℝ (Fin r)) := by
      rw [← hAt, toEuclideanCLM_toLp, hsol, toLp_neg]
    have hv := (step_spec (hH := hT) hpos).2 _ hshift
    have hnorm : (∑ i, (X i 0) ^ 2) = ‖(toLp 2 v : EuclideanSpace ℝ (Fin r))‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, v]
    have htest : (indefiniteQpDenseMultiplierProbe H g α μ).1 ↔
        (∑ i, (X i 0) ^ 2) ≤ α ^ 2 := by
      unfold indefiniteQpDenseMultiplierProbe
      dsimp only
      rw [show (densePositiveSolve 1 r (denseShiftMatrix H μ) (fun i _ ↦ -g i)).1 = some X from hs]
      simp only [decide_eq_true_eq]
    rw [htest, hnorm, hv, and_iff_right hpos]
    exact sq_le_sq₀ (norm_nonneg _) hα

/-- **§9.4.3** of [ye1997interior]. The bisection probe uses at most
twenty cubic units when the reduced dimension is at most the ambient dimension. -/
theorem indefiniteQpDenseMultiplierProbe_operations_le {r n : ℕ} (hr : r ≤ n) (hn : 1 ≤ n)
    (H : Matrix (Fin r) (Fin r) ℝ) (g : Fin r → ℝ) (α μ : ℝ) :
    (indefiniteQpDenseMultiplierProbe H g α μ).2 ≤ 20 * n ^ 3 := by
  let A := denseShiftMatrix H μ
  let rhs : Matrix (Fin r) (Fin 1) ℝ := fun i _ ↦ -g i
  have h := densePositiveSolve_operations_le_cubic hr (by omega : 1 ≤ n + 1) hn A rhs
  have hn2 : n ≤ n ^ 2 := by simpa only [mul_one, pow_two] using Nat.mul_le_mul_left n hn
  have hn3 : n ^ 2 ≤ n ^ 3 := calc
    _ = n ^ 2 * 1 := (mul_one _).symm
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring
  unfold indefiniteQpDenseMultiplierProbe
  dsimp only
  cases hs : (densePositiveSolve 1 r A rhs).1 with
  | none =>
    change (densePositiveSolve 1 r A rhs).2 + 2 * r ≤ 20 * n ^ 3
    linarith only [h, hr, hn, hn2, hn3]
  | some X =>
    change (densePositiveSolve 1 r A rhs).2 + 4 * r + 2 ≤ 20 * n ^ 3
    linarith only [h, hr, hn, hn2, hn3]

/-- **§9.4.3** of [ye1997interior]. Counted bisection replaces the abstract
test by the dense midpoint probe and charges two operations for the midpoint. -/
noncomputable def indefiniteQpDenseMultiplierBisection {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℝ) (g : Fin r → ℝ) (α a b : ℝ) : ℕ → (ℝ × ℝ) × ℕ
  | 0 => ((a, b), 0)
  | k + 1 =>
    let previous := indefiniteQpDenseMultiplierBisection H g α a b k
    let mid := (previous.1.1 + previous.1.2) / 2
    let probe := indefiniteQpDenseMultiplierProbe H g α mid
    let next := if probe.1 then (previous.1.1, mid) else (mid, previous.1.2)
    (next, previous.2 + probe.2 + 2)

/-- **§9.4.3** of [ye1997interior]. Counted dense bisection returns the
same bracket as the positive-definite resolvent bisection. -/
theorem indefiniteQpDenseMultiplierBisection_bracket {r : ℕ} [Nonempty (Fin r)]
    (H : Matrix (Fin r) (Fin r) ℝ) (g : Fin r → ℝ) (hH : H.IsSymm)
    {α : ℝ} (hα : 0 ≤ α) (a b : ℝ) (k : ℕ) :
    let T := toEuclideanCLM (n := Fin r) (𝕜 := ℝ) H
    let hT : (T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hH)
    (indefiniteQpDenseMultiplierBisection H g α a b k).1 =
      indefiniteQpMultiplierBisection (toLp 2 g) T hT α a b k := by
  classical
  dsimp only
  let T := toEuclideanCLM (n := Fin r) (𝕜 := ℝ) H
  let hT : (T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hH)
  change (indefiniteQpDenseMultiplierBisection H g α a b k).1 =
    indefiniteQpMultiplierBisection (toLp 2 g) T hT α a b k
  induction k with
  | zero => rfl
  | succ k ih =>
    let ab := indefiniteQpMultiplierBisection (toLp 2 g) T hT α a b k
    let mid := (ab.1 + ab.2) / 2
    have hp : (indefiniteQpDenseMultiplierProbe H g α mid).1 ↔
        indefiniteQpShiftAccepts (toLp 2 g) T hT α mid :=
      indefiniteQpDenseMultiplierProbe_accepts_iff H g hH hα
    simp only [indefiniteQpDenseMultiplierBisection, indefiniteQpMultiplierBisection, ih]
    change (if (indefiniteQpDenseMultiplierProbe H g α mid).1 then (ab.1, mid) else (mid, ab.2)) =
      if indefiniteQpShiftAccepts (toLp 2 g) T hT α mid then (ab.1, mid) else (mid, ab.2)
    by_cases h : indefiniteQpShiftAccepts (toLp 2 g) T hT α mid
    · rw [ite_eq_left h, ite_eq_left (hp.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun hh ↦ h (hp.mp hh))]

/-- **§9.4.3** of [ye1997interior]. The cost of the counted run is at
most twenty-two ambient cubic units per bisection. -/
theorem indefiniteQpDenseMultiplierBisection_operations_le {r n : ℕ} (hr : r ≤ n) (hn : 1 ≤ n)
    (H : Matrix (Fin r) (Fin r) ℝ) (g : Fin r → ℝ) (α a b : ℝ) (k : ℕ) :
    (indefiniteQpDenseMultiplierBisection H g α a b k).2 ≤ k * (22 * n ^ 3) := by
  induction k with
  | zero => simp [indefiniteQpDenseMultiplierBisection]
  | succ k ih =>
    let ab := (indefiniteQpDenseMultiplierBisection H g α a b k).1
    let mid := (ab.1 + ab.2) / 2
    have hmid := indefiniteQpDenseMultiplierProbe_operations_le hr hn H g α mid
    have hn3 : 1 ≤ n ^ 3 := by simpa using Nat.pow_le_pow_left hn 3
    change (indefiniteQpDenseMultiplierBisection H g α a b k).2 +
      (indefiniteQpDenseMultiplierProbe H g α mid).2 + 2 ≤ _
    nlinarith only [ih, hmid, hn3]

end Ye
