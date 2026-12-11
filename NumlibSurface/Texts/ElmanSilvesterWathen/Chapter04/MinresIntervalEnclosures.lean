/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.StokesMinresInertia

/-!
# Elman, Silvester and Wathen, Chapter 4: Equal-width MINRES spectral enclosures

Theorem 4.14 also applies to unequally wide spectral intervals after the least equal-width
enlargement with the same inner endpoints. Two singleton intervals give exact convergence in at most
two steps on compatible data. This material accompanies Chapter 4 of [elman2014finite].
-/

open Matrix Set
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter04

local notation "L" => Matrix.toEuclideanLin

/-- **Section 4.2.4** of [elman2014finite]. With fixed inner endpoints,
enlarging the shorter interval to the larger width is the componentwise
least equal-width enlargement. The original widths may be zero. -/
theorem stokesMinRes_equalWidthEnclosure (a b c d : ℝ) :
    let w := max (a - b) (d - c)
    let outerNeg := b + w
    let outerPos := c + w
    Icc (-a) (-b) ∪ Icc c d ⊆ Icc (-outerNeg) (-b) ∪ Icc c outerPos ∧
      outerNeg - b = outerPos - c ∧
      ∀ x y : ℝ, a ≤ x → d ≤ y → x - b = y - c → outerNeg ≤ x ∧ outerPos ≤ y := by
  dsimp
  have ha : a - b ≤ max (a - b) (d - c) := le_max_left _ _
  have hd : d - c ≤ max (a - b) (d - c) := le_max_right _ _
  refine ⟨?_, by ring, ?_⟩
  · intro t ht
    rcases ht with hl | hr
    · exact Or.inl ⟨by linarith [hl.1], hl.2⟩
    · exact Or.inr ⟨hr.1, by linarith [hr.2]⟩
  · intro x y hx hy hwidth
    have hw : max (a - b) (d - c) ≤ x - b := max_le (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩

variable {i : Type*} [Fintype i] [DecidableEq i]

/-- Theorem 4.14 applies after the least equal-width enlargement. When
either enclosure is a singleton, a positive width on the other side is
enough. The enclosure bounds the actual nonzero pencil spectrum. -/
theorem stokesMinRes_twoIntervalDegenerate {K M : Matrix i i ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef)
    {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hw : 0 < max (a - b) (d - c))
    (hspec : ∀ μ ∈ pencilSpectrum K M, μ ≠ 0 → μ ∈ Icc (-a) (-b) ∪ Icc c d)
    {rhs x₀ x : EuclideanSpace ℝ i} {k j : ℕ} (hkj : 2 * k ≤ j)
    (hcons : 0 ∈ pencilSpectrum K M → ∃ y, L K y = rhs)
    (hx : preconditionedStokesMinRes K hM rhs x₀ j x) :
    let w := max (a - b) (d - c)
    let outerNeg := b + w
    let outerPos := c + w
    let ρ := (Real.sqrt (outerNeg * outerPos) - Real.sqrt (b * c)) /
      (Real.sqrt (outerNeg * outerPos) + Real.sqrt (b * c))
    energyNorm (L M) (L M⁻¹ (rhs - L K x)) ≤
      (2 * ρ ^ k / (1 + ρ ^ (2 * k))) * energyNorm (L M) (L M⁻¹ (rhs - L K x₀)) := by
  intro w outerNeg outerPos ρ
  obtain ⟨hinc, heq, _⟩ := stokesMinRes_equalWidthEnclosure a b c d
  exact stokesMinRes_twoInterval_exactBound hK hM hb
    (show b < outerNeg by dsimp [outerNeg, w]; linarith)
    hc (show c < outerPos by dsimp [outerPos, w]; linarith) heq
    (fun μ hμ hn => hinc (hspec μ hμ hn)) hkj hcons hx

/-- With both enclosures reduced to points, every consistent system
is solved at any step at least two. Hydrostatic zero modes are allowed. -/
theorem stokesMinRes_twoSingleton_solves {K M : Matrix i i ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hspec : ∀ μ ∈ pencilSpectrum K M, μ ≠ 0 → μ ∈ Icc (-b) (-b) ∪ Icc c c)
    {rhs x₀ x : EuclideanSpace ℝ i} (hcons : rhs ∈ LinearMap.range (L K))
    {k : ℕ} (hk : 2 ≤ k) (hx : preconditionedStokesMinRes K hM rhs x₀ k x) :
    L K x = rhs := by
  apply preconditionedStokesMinRes_exact_of_nonzeroSpectrum hK hM hcons hx ({-b, c} : Finset ℝ)
  · intro μ hμ hn
    have hm : μ ∈ pencilSpectrum K M := by
      rw [pencilSpectrum_eq_spectrum_of_isUnit K hM.isUnit, ← hasEigenvalue_toEuclideanLin_iff]
      have hmul : L (M⁻¹ * K) = L M⁻¹ ∘ₗ L K :=
        LinearMap.ext fun y => toEuclideanLin_mul_apply M⁻¹ K y
      rwa [hmul]
    simpa only [Icc_self, mem_union, mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      using hspec μ hm hn
  · simpa [show -b ≠ c by linarith] using hk

end ElmanSilvesterWathen.Chapter04
