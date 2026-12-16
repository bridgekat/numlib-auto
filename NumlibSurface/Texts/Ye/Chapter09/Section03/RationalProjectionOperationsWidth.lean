/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.ListedRationalSolve
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpStepWidths
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpAffineRound

/-!
# Ye, Section 9.3.3: Width certificates for the actual rational projection operands

The Gram matrix and the normal right-hand side of the projection in the GLCP step have a common
binary width that is polynomial in the input width. Consequently the normal solve, its
multiplier and the projected residual fit the elimination width certificates used for
Corollary 9.25 of [ye1997interior].
-/

open Matrix

namespace Ye

universe u

variable {m n i : Type u} [Fintype m] [Fintype i] [DecidableEq m]

/-- A common width for both the Gram matrix and its normal right-hand side. -/
def listedProjectionGramWidth (N U V : ℕ) : ℕ :=
  (2 * U + V + 1) * N

/-- The actual normal solve fits the listed elimination width certificate.
Both its multiplier and projected residual have polynomial width. -/
theorem listedRationalKernelProjector_width (F : Matrix m i ℚ) (g : i → ℚ)
    (rows : List m) (hrows : ∀ j : m, j ∈ rows) (U V : ℕ)
    (hF : ∀ j k, RatBinaryWidth U (F j k)) (hg : ∀ k, RatBinaryWidth V (g k)) :
    let M := Fintype.card m
    let N := Fintype.card i
    let W := listedProjectionGramWidth N U V
    let S := rationalEliminationSolutionWidth M M W
    ListedRationalEliminationWithin (rationalEliminationOperationWidth M M W)
      M (F * Fᵀ) (F *ᵥ g) rows rows ∧
    ∀ (v : m → ℚ) (r : i → ℚ),
      (listedRationalKernelProjector F g rows).1 = some (v, r) →
        (∀ j, RatBinaryWidth S (v j)) ∧ (∀ k, RatBinaryWidth (V + (U + S + 1) * M + 1) (r k)) :=
    by
  intro M N W S
  have hF' (k j) : RatBinaryWidth U (Fᵀ k j) := hF j k
  have hgram (j k) : RatBinaryWidth W ((F * Fᵀ) j k) := by
    apply (ratBinaryWidth_matrix_mul F Fᵀ hF hF' j k).mono
    change (U + U + 1) * N ≤ (2 * U + V + 1) * N
    exact Nat.mul_le_mul_right N (by omega)
  have hrhs (j) : RatBinaryWidth W ((F *ᵥ g) j) := by
    apply (ratBinaryWidth_matrix_mulVec F g hF hg j).mono
    change (U + V + 1) * N ≤ (2 * U + V + 1) * N
    exact Nat.mul_le_mul_right N (by omega)
  refine ⟨listedRationalCompatibleSolve_eliminationWidth _ _ rows rows
    hrows hrows W hgram hrhs, ?_⟩
  intro v r hv
  change ((listedRationalCompatibleSolve (F * Fᵀ) (F *ᵥ g) rows rows).1.map _) =
    some (v, r) at hv
  obtain ⟨v', hv', he⟩ := Option.map_eq_some_iff.mp hv
  cases he
  have hV : ∀ j, RatBinaryWidth S (v j) :=
    listedRationalCompatibleSolve_ratWidth _ _ rows rows hrows hrows W hgram hrhs hv'
  refine ⟨hV, fun k ↦ ?_⟩
  exact ((hg k).add_sub_with_intermediate
    (ratBinaryWidth_matrix_mulVec Fᵀ v hF' hV k)).2.2.2.2.2.2

variable {d : Type u} [Fintype n] [Fintype d]

local notation "Col" => n ⊕ n ⊕ d

/-- Width of the unprojected scaled gradient, including the exact gap division. -/
def glcpListedScaledGradientWidth (P Q V : ℕ) : ℕ :=
  V + (2 * Q + 1) * P + 2 * Q + 1

omit [Fintype m] [Fintype d] [DecidableEq m] in
/-- The actual affine scaling and unprojected-gradient computation fit
the stated rational operand widths at every encoded point. -/
theorem glcpListedProjectionInput_width (a : m × Col → BinaryRational)
    (x : Col → BinaryRational) (ν : BinaryRational) (U Q V : ℕ)
    (ha : ∀ j k, (a (j, k)).bitSize ≤ U) (hx : ∀ k, (x k).bitSize ≤ Q)
    (hν : ν.bitSize ≤ V) :
    (∀ j k, RatBinaryWidth (U + Q) (glcpListedScaledMatrix a x j k)) ∧
      ∀ k, RatBinaryWidth (glcpListedScaledGradientWidth (Fintype.card n) Q V)
        (glcpListedScaledGradient x ν k) := by
  let P := Fintype.card n
  let f : Col → ℚ := fun i ↦ (x i).numerator / (x i).denominator
  let δ := ∑ j : n, f (.inl j) * f (.inr (.inl j))
  let v : ℚ := ν.numerator / ν.denominator
  let G := glcpListedScaledGradientWidth P Q V
  have hxQ (i) : RatBinaryWidth Q (f i) := (x i).ratBinaryWidth.mono (hx i)
  have hprod (j : n) : RatBinaryWidth (Q + Q) (f (.inl j) * f (.inr (.inl j))) :=
    ((hxQ (.inl j)).mul_with_intermediate (hxQ (.inr (.inl j)))).2.2
  have hδ : RatBinaryWidth ((Q + Q + 1) * P) δ := by
    simpa only [δ, P, Finset.card_univ] using ratBinaryWidth_sum Finset.univ
      (fun j : n ↦ f (.inl j) * f (.inr (.inl j))) (Q + Q) (fun j _ ↦ hprod j)
  have hv : RatBinaryWidth V v := ν.ratBinaryWidth.mono hν
  have hquotient : RatBinaryWidth (V + (Q + Q + 1) * P) (v / δ) := by
    by_cases h : δ = 0
    · rw [h, div_zero]
      norm_num [RatBinaryWidth, one_le_pow₀]
    · exact (hv.div_with_intermediate hδ h).2.2
  have h1 : RatBinaryWidth 0 (1 : ℚ) := by norm_num [RatBinaryWidth]
  have hdir (j : n) : RatBinaryWidth G (v / δ * (f (.inl j) * f (.inr (.inl j))) - 1) := by
    have hp := (hquotient.mul_with_intermediate (hprod j)).2.2
    have he := (hp.add_sub_with_intermediate h1).2.2.2.2.2.2
    simpa only [G, glcpListedScaledGradientWidth, two_mul, Nat.add_zero, Nat.add_assoc] using he
  refine ⟨fun j k ↦ ?_, ?_⟩
  · exact (((a (j, k)).ratBinaryWidth.mono (ha j k)).mul_with_intermediate (hxQ k)).2.2
  · rintro (j | j | j)
    · exact hdir j
    · exact hdir j
    · change RatBinaryWidth G (-1)
      norm_num [RatBinaryWidth, one_le_pow₀]

/-- Width of the projected residual after the actual singular normal solve. -/
def glcpListedProjectedGradientWidth (M N P U Q V : ℕ) : ℕ :=
  let F := U + Q
  let G := glcpListedScaledGradientWidth P Q V
  let W := listedProjectionGramWidth N F G
  let S := rationalEliminationSolutionWidth M M W
  G + (F + S + 1) * M + 1

/-- Polynomial widths of the native projected gradient and its actual normal
multiplier, using the returned basic supported solution of the Gram system. -/
theorem glcpListedEncodedProjection_width (rows : List m) (hrows : ∀ j : m, j ∈ rows)
    (a : m × Col → BinaryRational) (x : Col → BinaryRational) (ν : BinaryRational)
    (U Q V : ℕ) (ha : ∀ j k, (a (j, k)).bitSize ≤ U) (hx : ∀ k, (x k).bitSize ≤ Q)
    (hν : ν.bitSize ≤ V) :
    let M := Fintype.card m
    let N := Fintype.card Col
    let P := Fintype.card n
    let F := U + Q
    let G := glcpListedScaledGradientWidth P Q V
    let W := listedProjectionGramWidth N F G
    let S := rationalEliminationSolutionWidth M M W
    ListedRationalEliminationWithin (rationalEliminationOperationWidth M M W) M
      (glcpListedScaledMatrix a x * (glcpListedScaledMatrix a x)ᵀ)
      (glcpListedScaledMatrix a x *ᵥ glcpListedScaledGradient x ν) rows rows ∧
    ∃ (y : m → BinaryRational) (r : Col → BinaryRational),
      (glcpListedEncodedProjection rows a x ν).1 = some (y, r) ∧
      (∀ j, (y j).bitSize ≤ 2 * S + 3) ∧
      ∀ k, (r k).bitSize ≤ 2 * glcpListedProjectedGradientWidth M N P U Q V + 3 := by
  intro M N P F G W S
  let A := glcpListedScaledMatrix a x
  let g := glcpListedScaledGradient x ν
  obtain ⟨hA, hg⟩ := glcpListedProjectionInput_width a x ν U Q V ha hx hν
  obtain ⟨hElimination, hwidth⟩ :=
    listedRationalKernelProjector_width A g rows hrows F G hA hg
  obtain ⟨y, r, hret, _, _⟩ := listedRationalKernelProjector_correct A g rows hrows
  obtain ⟨hy, hr⟩ := hwidth y r hret
  let y₀ (j : m) : BinaryRational := ⟨(y j).num, (y j).den, (y j).den_pos⟩
  let r₀ (k : Col) : BinaryRational := ⟨(r k).num, (r k).den, (r k).den_pos⟩
  refine ⟨hElimination, y₀, r₀, ?_, ?_, ?_⟩
  · change ((listedRationalKernelProjector A g rows).1.map _) = some (y₀, r₀)
    rw [hret]
    rfl
  · exact fun j ↦ (hy j).bitSize
  · exact fun k ↦ (hr k).bitSize

/-- A stored projected direction used by the rounded algorithm has polynomial
encoding width on every coordinate. -/
theorem glcpListedEncodedGradient_width (rows : List m) (hrows : ∀ j : m, j ∈ rows)
    (a : m × Col → BinaryRational) (x : Col → BinaryRational) (ν : BinaryRational)
    (U Q V : ℕ) (ha : ∀ j k, (a (j, k)).bitSize ≤ U) (hx : ∀ k, (x k).bitSize ≤ Q)
    (hν : ν.bitSize ≤ V) :
    ∀ k, (glcpListedEncodedGradient rows a ν x k).bitSize ≤
      2 * glcpListedProjectedGradientWidth (Fintype.card m) (Fintype.card Col)
        (Fintype.card n) U Q V + 3 := by
  obtain ⟨_, y, r, hret, _, hw⟩ := glcpListedEncodedProjection_width rows hrows a x ν U Q V ha hx hν
  unfold glcpListedEncodedGradient
  simp only [hret, Option.map_some, Option.getD_some]
  exact hw

/-- The listed gradient, encoded norm, dyadic step, and affine chart
reconstruction use polynomial-width operands for each rounded GLCP trial. -/
theorem glcpListedRoundTrialWidths [DecidableEq n] [DecidableEq d]
    (rows : List m) (hrows : ∀ j : m, j ∈ rows) (a : m × Col → BinaryRational)
    (x : Col → BinaryRational) (ν : BinaryRational) (U X V : ℕ)
    (ha : ∀ j k, (a (j, k)).bitSize ≤ U) (hx : ∀ k, (x k).bitSize ≤ X)
    (hν : ν.bitSize ≤ V) (hν₀ : 0 ≤ ν.numerator / (ν.denominator : ℚ))
    {A : Matrix m Col ℤ} {b : m → ℤ} (C : IntegerAffineChart A b) (s L : ℕ)
    (hC : (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
      ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L) :
    let g := glcpListedEncodedGradient rows a ν x
    let N := Fintype.card Col
    let G := 2 * glcpListedProjectedGradientWidth (Fintype.card m) N (Fintype.card n) U X V + 3
    let y := glcpEncodedDyadicStepCoordinates (fun i ↦ (x i).numerator / ((x i).denominator : ℚ))
      g (ν.numerator / (ν.denominator : ℚ))
    (glcpEncodedSquaredNorm g).bitSize ≤ 4 * (N * G) + N + 3 ∧
    AffineDyadicRoundWithin C.denominator C.origin C.directions s L
      (2 * glcpEncodedTrialWidth N X G V + 3) (fun i ↦ ⟨(y i).num, (y i).den, (y i).den_pos⟩) := by
  intro g N G y
  have hg := glcpListedEncodedGradient_width rows hrows a x ν U X V ha hx hν
  obtain ⟨hn, hy⟩ := glcpEncodedDyadicStepCoordinates_width x g ν X G V hx hg hν hν₀
  exact ⟨hn, affineDyadicRoundWithin _ _ _ _ _ _ hC.1 hC.2.1 hC.2.2 (fun i ↦ (hy i).bitSize)⟩

end Ye
