/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpListedRoundedRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.ListedAffineChart

/-!
# Ye, Section 9.3.3: The rounded GLCP run with a computed affine chart

The native rational GLCP run can prepare its affine chart from the integer equations. The chart
exponent and all rounding precisions are bounded by the encoded data width, so the run with a
computed chart stops within the iteration bound of Theorem 9.23 of [ye1997interior].
-/

open Matrix

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
  [DecidableEq m] [DecidableEq n] [DecidableEq d] [Nonempty n]

local notation "I" => n ⊕ n ⊕ d

/-- The native rational run can prepare its chart from the integer equations.
The chart exponent and all rounding precisions use the encoded data width. -/
theorem glcpListedRoundedRun_withComputedChart_stops
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {a : ℝ}
    (rows : List m) (hrows : ∀ i : m, i ∈ rows)
    (ha : a ≠ 0) (T : Matrix m I ℤ) (b : m → ℤ)
    (hT : T.map (Int.castRingHom ℝ) = a • glcpPotentialConstraint A B C)
    (hb : (fun i ↦ (b i : ℝ)) = a • q)
    (hcompat : ∃ x, T.map (Int.castRingHom ℝ) *ᵥ x = fun i ↦ (b i : ℝ))
    (W : ℕ) (hW : (∑ i, ∑ j, sparseIntegerWidth (T i j)) ≤ W)
    (hTmag : ∀ i j, |(T i j : ℝ)| ≤ 2 ^ W) (hbmag : ∀ i, |(b i : ℝ)| ≤ 2 ^ W)
    (A₀ : m × I → BinaryRational)
    (hA₀ : ∀ i j, (A₀ (i, j)).value = glcpPotentialConstraint A B C i j)
    {ρ R₀ : ℝ} (hρ : 0 < ρ) (ε : ℚ) (hε : 0 < (ε : ℝ))
    (v : BinaryRational) (hν : v.value = (Fintype.card n : ℝ) + ρ)
    (hparam : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      N + Real.sqrt N ≤ v.value * (ε : ℝ))
    (w₀ : I → BinaryRational) (hp₀ : glcpInteriorStart A B C q (glcpEncodedPoint w₀))
    (H R J U : ℕ)
    (hpL : ∀ i, ((2 : ℝ) ^ H)⁻¹ ≤ (w₀ i).value)
    (hwU : ∀ i, (w₀ i).bitSize ≤ U)
    (hcap : ∀ u, glcpInteriorStart A B C q u →
      ∀ i, |glcpPotentialCoordinates u i| ≤ (2 : ℝ) ^ R)
    (hJ : ((2 : ℝ) ^ J)⁻¹ ≤
      (glcpRelativeRoundingTolerance v.toRat (Fintype.card n) (Fintype.card d) : ℝ))
    (hbound : glcpFreeBlockBound A B C q R₀) :
    let chart := listedIntegerAffineChart T b rows hrows hcompat
    let L := listedIntegerAffineChartExponent (Fintype.card m) (Fintype.card I) W
    let gradient := glcpListedEncodedGradient rows A₀ v
    let w := glcpListedRoundedRun rows A₀ v chart L H J ε w₀
    let p := fun k ↦ glcpEncodedPoint (w k)
    ∃ k ≤ glcpRoundedPotentialIterationBound (p 0) ρ R₀ ε v.toRat,
      glcpChartContinue ε (w k) (gradient (w k)) = false ∧
      (∀ j < k, glcpChartContinue ε (w j) (gradient (w j)) = true) ∧
      glcpInteriorStart A B C q (p k) ∧
      (glcpObjective (p k) < ε ∨
        ∃ (z : m → BinaryRational) (g : I → BinaryRational),
          (glcpListedEncodedProjection rows A₀ (w k) v).1 = some (z, g) ∧
          IsApproxGlcpKKTPoint A B C q (p k)
            (fun i ↦ (glcpScaledEncodedMultiplier v (w k) z i : ℝ)) ε) ∧
      ∀ i, (w k i).bitSize ≤ glcpRoundedEntryWidth U L (Fintype.card I) H J R k := by
  intro chart L gradient w p
  obtain ⟨hD, ho, hdirs⟩ := listedIntegerAffineChart_width T b rows hrows W hW hTmag hbmag hcompat
  obtain ⟨k, hk, hs, hp, hf, hc, hw, _⟩ :=
    glcpListedRoundedRun_stops rows hrows ha hT hb chart A₀ hA₀ hρ ε hε v hν
    hparam w₀ hp₀ L H R J U hD ho hdirs hpL hwU hcap hJ hbound
  exact ⟨k, hk, hs, hp, hf, hc, hw⟩

end Ye
