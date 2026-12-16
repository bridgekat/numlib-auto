import NumlibSurface.Texts.Ye.Chapter01.Section03.ComplementarityExtensions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Ye, §9.3.3. GLCP examples

The listed instances have the asserted solutions or exact stationary
families. The source describes its solver runs as numerical experiments.

## Deviations from the source

* **Examples 9.5–9.6** (Correction). The listed equality multipliers
  have the opposite sign under the slack convention of (9.26).
  Their negatives certify the given primal families.
-/

open Matrix

namespace Ye

/-- **Example 9.4** of [ye1997interior]. The first experimental LCP matrix. -/
def glcpExample94Matrix : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 10; 0, 1, 1; 0, 0, 2]

/-- **Example 9.5** of [ye1997interior]. The second experimental LCP matrix. -/
def glcpExample95Matrix : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 10; 0, 0, 1; 0, 0, 2]

/-- **Example 9.6** of [ye1997interior]. The third experimental LCP matrix. -/
def glcpExample96Matrix : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 10; 0, 0, 1; 0, 0, 0]

private theorem example94_mulVec (x : Fin 3 → ℝ) :
    glcpExample94Matrix *ᵥ x = ![x 1 + 10 * x 2, x 1 + x 2, 2 * x 2] := by
  ext i
  fin_cases i <;> norm_num [glcpExample94Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem example95_mulVec (x : Fin 3 → ℝ) :
    glcpExample95Matrix *ᵥ x = ![x 1 + 10 * x 2, x 2, 2 * x 2] := by
  ext i
  fin_cases i <;> norm_num [glcpExample95Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem example96_mulVec (x : Fin 3 → ℝ) :
    glcpExample96Matrix *ᵥ x = ![x 1 + 10 * x 2, x 2, 0] := by
  ext i
  fin_cases i <;> norm_num [glcpExample96Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Example 9.4** of [ye1997interior]. The reported complementary pair
is the unique solution. -/
theorem example_9_4_solution :
    let xstar : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
    let sstar : Fin 3 → ℝ := ![9 / 2, 0, 0]
    LinearComplementaritySolution glcpExample94Matrix (-1) xstar sstar ∧
      ∀ x s, LinearComplementaritySolution glcpExample94Matrix (-1) x s →
        x = xstar ∧ s = sstar := by
  dsimp only
  constructor
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [example94_mulVec]
      ext i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num
  · intro x s h
    obtain ⟨⟨he, _, hs⟩, hcomp⟩ := h
    rw [example94_mulVec] at he
    have h0 : s 0 = x 1 + 10 * x 2 - 1 := by
      simpa [sub_eq_add_neg] using congrFun he (0 : Fin 3)
    have h1 : s 1 = x 1 + x 2 - 1 := by
      simpa [sub_eq_add_neg] using congrFun he (1 : Fin 3)
    have h2 : s 2 = 2 * x 2 - 1 := by
      simpa [sub_eq_add_neg] using congrFun he (2 : Fin 3)
    have hs₂_nonneg : 0 ≤ s 2 := hs 2
    have hx₂ : 0 < x 2 := by linarith only [h2, hs₂_nonneg]
    have hs₂ := (mul_eq_zero.mp (hcomp 2)).resolve_left hx₂.ne'
    have hx₂' : x 2 = 1 / 2 := by linarith only [h2, hs₂]
    have hs₁_nonneg : 0 ≤ s 1 := hs 1
    have hx₁ : 0 < x 1 := by linarith only [h1, hs₁_nonneg, hx₂']
    have hs₁ := (mul_eq_zero.mp (hcomp 1)).resolve_left hx₁.ne'
    have hx₁' : x 1 = 1 / 2 := by linarith only [h1, hs₁, hx₂']
    have hs₀ : s 0 = 9 / 2 := by linarith only [h0, hx₁', hx₂']
    have hx₀ := (mul_eq_zero.mp (hcomp 0)).resolve_right (by linarith only [hs₀])
    constructor <;> ext i <;> fin_cases i <;> simp [hx₀, hx₁', hx₂', hs₀, hs₁, hs₂]

/-- **Example 9.4** of [ye1997interior]. Its coefficient matrix has
nonnegative principal minors and takes both signs as a quadratic form. -/
theorem example_9_4_minors_indefinite :
    (∀ S : Finset (Fin 3),
      0 ≤ (glcpExample94Matrix.submatrix (Subtype.val : S → Fin 3) Subtype.val).det) ∧
    (∃ v : Fin 3 → ℝ, 0 < v ⬝ᵥ (glcpExample94Matrix *ᵥ v)) ∧
    ∃ v : Fin 3 → ℝ, v ⬝ᵥ (glcpExample94Matrix *ᵥ v) < 0 := by
  have htri : glcpExample94Matrix.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [glcpExample94Matrix] at *
  refine ⟨?_, ⟨![0, 1, 0], ?_⟩, ![5, -1, 0], ?_⟩
  · intro S
    have hsub : (glcpExample94Matrix.submatrix (Subtype.val : S → Fin 3)
        Subtype.val).IsUpperTriangular := by
      intro i j hij
      exact htri hij
    rw [det_of_isUpperTriangular hsub]
    exact Finset.prod_nonneg fun i _ ↦ by
      have hdiag (j : Fin 3) : 0 ≤ glcpExample94Matrix j j := by
        fin_cases j <;> norm_num [glcpExample94Matrix]
      exact hdiag i
  · rw [example94_mulVec]
    norm_num [dotProduct, Fin.sum_univ_three]
  · rw [example94_mulVec]
    norm_num [dotProduct, Fin.sum_univ_three]

/-- **Examples 9.4–9.6** of [ye1997interior]. Each listed starting vector has
a strictly positive slack for the corresponding LCP. -/
theorem glcpExamples_strict_start :
    let x₀ : Fin 3 → ℝ := 2
    LinearComplementarityFeasible glcpExample94Matrix (-1) x₀ ![21, 3, 3] ∧
    LinearComplementarityFeasible glcpExample95Matrix (-1) x₀ ![21, 1, 3] ∧
    LinearComplementarityFeasible glcpExample96Matrix ![-1, -1, 1] x₀ ![21, 1, 1] ∧
    (∀ i : Fin 3, 0 < x₀ i) ∧
    ∀ i : Fin 3, 0 < (![21, 3, 3] : Fin 3 → ℝ) i ∧
      0 < (![21, 1, 3] : Fin 3 → ℝ) i ∧ 0 < (![21, 1, 1] : Fin 3 → ℝ) i := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [example94_mulVec]
    ext i
    fin_cases i <;> norm_num
  · intro i
    norm_num
  · intro i
    fin_cases i <;> norm_num
  · rw [example95_mulVec]
    ext i
    fin_cases i <;> norm_num
  · intro i
    norm_num
  · intro i
    fin_cases i <;> norm_num
  · rw [example96_mulVec]
    ext i
    fin_cases i <;> norm_num
  · intro i
    norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i
    norm_num
  · intro i
    fin_cases i <;> norm_num

private theorem experimentalStationaryFamily
    {M : Matrix (Fin 3) (Fin 3) ℝ} {q : Fin 3 → ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : M *ᵥ ![0, α, 1] + -![9 + α, 0, 1] = q)
    (hπ : Mᵀ *ᵥ ![0, β, -1] = ![0, 0, 1]) :
    IsGlcpKKTPoint M (-1) (0 : Matrix (Fin 3) PEmpty.{1} ℝ) q
      (![0, α, 1], ![9 + α, 0, 1], 0) ![0, β, -1] := by
  have hfeas : (![0, α, 1], ![9 + α, 0, 1], (0 : PEmpty.{1} → ℝ)) ∈
      glcpFeasible M (-1) 0 q := by
    rw [mem_glcpFeasible]
    simp only [neg_mulVec, one_mulVec, zero_mulVec, add_zero]
    refine ⟨ha, ?_, ?_, fun i ↦ PEmpty.elim i⟩
    · intro i
      fin_cases i <;> simp [hα]
    · intro i
      fin_cases i <;> simp [show 0 ≤ 9 + α by linarith]
  have hu : (![9 + α, 0, 1] : Fin 3 → ℝ) - ![0, 0, 1] = ![9 + α, 0, 0] := by
    ext i
    fin_cases i <;> simp
  have hv : (![0, α, 1] : Fin 3 → ℝ) + ![0, β, -1] = ![0, α + β, 0] := by
    ext i
    fin_cases i <;> simp
  simp only [IsGlcpKKTPoint, glcpLinearizedDualSlacks, transpose_neg, transpose_one,
    neg_mulVec, one_mulVec, sub_neg_eq_add, transpose_zero, zero_mulVec, neg_zero, hπ, hu, hv,
    dotProduct_zero]
  refine ⟨hfeas, ?_, ?_, le_rfl, ?_, ?_, trivial⟩
  · intro i
    fin_cases i <;> simp [show 0 ≤ 9 + α by linarith]
  · intro i
    fin_cases i <;> simp [add_nonneg hα hβ]
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]

/-- **Example 9.5** of [ye1997interior]. The stated primal family is
stationary with multiplier $(0,3,-1)$ in the convention of (9.26). -/
theorem example_9_5_kkt {α : ℝ} (hα : 0 ≤ α) :
    IsGlcpKKTPoint glcpExample95Matrix (-1) (0 : Matrix (Fin 3) PEmpty.{1} ℝ) 1
      (![0, α, 1], ![9 + α, 0, 1], 0) ![0, 3, -1] := by
  apply experimentalStationaryFamily hα (by norm_num)
  · rw [example95_mulVec]
    ext i
    fin_cases i <;> norm_num
    ring
  · ext i
    fin_cases i <;> norm_num [glcpExample95Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Example 9.5** of [ye1997interior]. The second constraint requires
$x_3\geq 1$, which leaves strictly positive complementarity at that coordinate. -/
theorem example_9_5_no_solution :
    ¬ ∃ x s, LinearComplementaritySolution glcpExample95Matrix (-1) x s := by
  rintro ⟨x, s, ⟨he, _, hs⟩, hcomp⟩
  rw [example95_mulVec] at he
  have h1 : s 1 = x 2 - 1 := by simpa [sub_eq_add_neg] using congrFun he (1 : Fin 3)
  have h2 : s 2 = 2 * x 2 - 1 := by simpa [sub_eq_add_neg] using congrFun he (2 : Fin 3)
  have hs₁_nonneg : 0 ≤ s 1 := hs 1
  have hx₂ : 0 < x 2 := by linarith only [h1, hs₁_nonneg]
  have hs₂ := (mul_eq_zero.mp (hcomp 2)).resolve_left hx₂.ne'
  linarith only [h1, hs₁_nonneg, h2, hs₂]

/-- **Example 9.6** of [ye1997interior]. The stated primal family is
stationary with multiplier $(0,1,-1)$ in the convention of (9.26). -/
theorem example_9_6_kkt {α : ℝ} (hα : 0 ≤ α) :
    IsGlcpKKTPoint glcpExample96Matrix (-1) (0 : Matrix (Fin 3) PEmpty.{1} ℝ) ![1, 1, -1]
      (![0, α, 1], ![9 + α, 0, 1], 0) ![0, 1, -1] := by
  apply experimentalStationaryFamily hα (by norm_num)
  · rw [example96_mulVec]
    ext i
    fin_cases i <;> norm_num
    ring
  · ext i
    fin_cases i <;> norm_num [glcpExample96Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Example 9.6** of [ye1997interior]. The second constraint imposes
$x_3\geq 1$, and the third fixes its slack at one. -/
theorem example_9_6_no_solution :
    ¬ ∃ x s, LinearComplementaritySolution glcpExample96Matrix ![-1, -1, 1] x s := by
  rintro ⟨x, s, ⟨he, _, hs⟩, hcomp⟩
  rw [example96_mulVec] at he
  have h1 : s 1 = x 2 - 1 := by simpa [sub_eq_add_neg] using congrFun he (1 : Fin 3)
  have h2 : s 2 = 1 := by simpa [sub_eq_add_neg] using congrFun he (2 : Fin 3)
  have hs₁_nonneg : 0 ≤ s 1 := hs 1
  have hx₂ : 0 < x 2 := by linarith only [h1, hs₁_nonneg]
  have hh := hcomp 2
  rw [h2, mul_one] at hh
  exact hx₂.ne' hh

/-- **Examples 9.5–9.6** of [ye1997interior]. With the printed multiplier signs,
the third slack contributes two to the second complementarity equation. -/
theorem glcpExamples_printed_multiplier_not_kkt (α : ℝ) :
    (¬ IsGlcpKKTPoint glcpExample95Matrix (-1) (0 : Matrix (Fin 3) PEmpty.{1} ℝ) 1
      (![0, α, 1], ![9 + α, 0, 1], 0) ![0, -3, 1]) ∧
    (¬ IsGlcpKKTPoint glcpExample96Matrix (-1) (0 : Matrix (Fin 3) PEmpty.{1} ℝ) ![1, 1, -1]
      (![0, α, 1], ![9 + α, 0, 1], 0) ![0, -1, 1]) := by
  constructor <;> intro hk
  all_goals
    have hh := hk.2.2.2.2.2.1
    simp only [glcpLinearizedDualSlacks, transpose_neg, transpose_one, neg_mulVec,
      one_mulVec, sub_neg_eq_add] at hh
    norm_num [dotProduct, Fin.sum_univ_three] at hh

end Ye
