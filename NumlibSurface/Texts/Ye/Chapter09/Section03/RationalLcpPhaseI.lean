/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalPhaseIQuery
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseIFaceStart

/-!
# Ye, Section 9.3.3: Exact rational Phase I for the encoded LCP

The Phase I procedure of §9.3.3 of [ye1997interior] for an encoded LCP is carried out in exact
rational arithmetic. Either it returns a capped strictly feasible start on the face of maximal
support, or it returns a rational vector that separates the affine LCP constraints.
-/

open Matrix

namespace Ye

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "OrigRow" => (n ⊕ Unit) ⊕ ((n ⊕ n) ⊕ Unit)
local notation "CapRow" => ((n ⊕ Unit) ⊕ Unit) ⊕ (((n ⊕ n) ⊕ Unit) ⊕ Unit)

/-- Prepare the capped rational LCP start or return the rational separator.
Each LP query computes its affine chart from the integerized equations. -/
def encodedRationalLcpPhaseI (M : n → n → BinaryRational)
    (q : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows) :
    Option ((((n ⊕ n) ⊕ Unit) → ℚ) ⊕ (n → ℚ)) :=
  encodedRationalPhaseIWithListedCharts (encodedLcpPhaseIProgram M q) rowsCap hrowsCap rows hrows

/-- The computed rational Phase I answer either identifies the active LCP
face or directly separates the original affine LCP constraints. -/
theorem encodedRationalLcpPhaseI_correct [Nonempty n] (M : n → n → BinaryRational)
    (q : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows) :
    let D := encodedLcpPhaseIProgram M q
    let A := Matrix.of fun i j ↦ (M i j).value
    let b := fun i ↦ (q i).value
    ∃ ans, encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = some ans ∧
      match ans with
      | .inl u =>
        let v := fun i ↦ (u i : ℝ)
        let x := fun i ↦ v (Sum.inl (Sum.inl i))
        let s := fun i ↦ v (Sum.inl (Sum.inr i))
        LinearComplementarityFeasible A b x s ∧
        0 < v (Sum.inr ()) ∧ (∑ i, x i) + (∑ i, s i) + v (Sum.inr ()) = D.phaseICap ∧
        (∀ i, x i = 0 → ∀ x' s', LinearComplementarityFeasible A b x' s' → x' i = 0) ∧
        (∀ i, s i = 0 → ∀ x' s', LinearComplementarityFeasible A b x' s' → s' i = 0)
      | .inr u =>
        let y := fun i ↦ (u i : ℝ)
        (¬ ∃ x s, LinearComplementarityFeasible A b x s) ∧
        0 ≤ y ∧ Aᵀ *ᵥ y ≤ 0 ∧ b ⬝ᵥ y = -1 := by
  intro D A b
  have hcost : D.toLinearProgram.c = 0 := by
    ext j
    change ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 0
    norm_num
  have hray (v : n ⊕ n → ℝ) : 0 ≤ D.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ v := by
    rw [D.toIntegerLinearProgram_c, hcost, smul_zero, zero_dotProduct]
  obtain ⟨ans, hret, hcert⟩ := encodedRationalPhaseIWithListedCharts_correct D
    (encodedLcpPhaseIProgram_surjective M q) rowsCap hrowsCap rows hrows (fun v _ _ ↦ hray v)
  refine ⟨ans, hret, ?_⟩
  cases ans with
  | inl u =>
    let v := fun i ↦ (u i : ℝ)
    have h : v ∈ D.phaseICapped.toLinearProgram.primalFeasible ∧ 0 < v (Sum.inr ()) ∧
        ∀ i : n ⊕ n, v (Sum.inl i) = 0 ↔ ∀ w ∈ D.toLinearProgram.primalFeasible, w i = 0 := hcert
    have hc := (D.mem_phaseICapped_iff _).1 h.1
    refine ⟨(mem_encodedLcpPhaseIProgram_iff M q _).1 hc.1, h.2.1, ?_, ?_, ?_⟩
    · simpa only [Fintype.sum_sum_type, Function.comp_apply] using hc.2.2
    · intro i hi x s hxs
      exact (h.2.2 (Sum.inl i)).1 hi (Sum.elim x s)
        ((mem_encodedLcpPhaseIProgram_iff M q _).2 hxs)
    · intro i hi x s hxs
      exact (h.2.2 (Sum.inr i)).1 hi (Sum.elim x s)
        ((mem_encodedLcpPhaseIProgram_iff M q _).2 hxs)
  | inr u =>
    let y := fun i ↦ (u i : ℝ)
    obtain ⟨hinf, hy, hb⟩ : (¬ D.toLinearProgram.primalFeasible.Nonempty) ∧
        D.toLinearProgram.Aᵀ *ᵥ y ≤ 0 ∧ D.toLinearProgram.b ⬝ᵥ y = 1 := hcert
    rw [show D.toLinearProgram.A = fromCols A (-1) from (encodedLcpPhaseIProgram_eq M q).1,
      transpose_fromCols, fromRows_mulVec] at hy
    rw [show D.toLinearProgram.b = -b from (encodedLcpPhaseIProgram_eq M q).2,
      neg_dotProduct, neg_eq_iff_eq_neg] at hb
    refine ⟨?_, ?_, fun i ↦ hy (Sum.inl i), hb⟩
    · rintro ⟨x, s, hxs⟩
      exact hinf ⟨Sum.elim x s, (mem_encodedLcpPhaseIProgram_iff M q _).2 hxs⟩
    · intro i
      have h := hy (Sum.inr i)
      change ((-1 : Matrix n n ℝ)ᵀ *ᵥ y) i ≤ 0 at h
      rw [transpose_neg, transpose_one, neg_mulVec, one_mulVec] at h
      exact neg_nonpos.mp h

/-- Width of the binary encoding of the native Phase I start. -/
def encodedRationalLcpPhaseIStartWidth (M : n → n → BinaryRational) (q : n → BinaryRational) : ℕ :=
  2 * encodedRationalPhaseICappedStartWidth (encodedLcpPhaseIProgram M q) + 3

open Classical in
/-- A feasible result of the executable Phase I routine gives an encoded
strict start of the reduced capped GLCP with the polynomial start width. -/
theorem encodedRationalLcpPhaseI_faceStart [Nonempty n] (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    {u : (n ⊕ n) ⊕ Unit → ℚ}
    (hu : encodedRationalLcpPhaseI M₀ q₀ rowsCap hrowsCap rows hrows = some (.inl u)) :
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let q := fun i ↦ (q₀ i).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    let D := encodedLcpPhaseIProgram M₀ q₀
    let R := D.phaseICap
    let a (i : (n ⊕ n) ⊕ Unit) : BinaryRational := ⟨(u i).num, (u i).den, (u i).den_pos⟩
    let p := lcpPotentialPoint ((fun i ↦ (a (Sum.inl (Sum.inl i))).value),
      fun i ↦ (a (Sum.inl (Sum.inr i))).value)
    p ∈ glcpFeasible M (-1) C (-q) ∧
      (∀ i, glcpPotentialCoordinates p i = 0 →
        ∀ v ∈ glcpFeasible M (-1) C (-q), glcpPotentialCoordinates v i = 0) ∧
      let A' := glcpPhaseIPairedMatrix p M
      let B' := glcpPhaseIPairedMatrix p (-1 : Matrix n n ℝ)
      let C' := glcpPhaseIFreeMatrix p M (-1) C
      let z := glcpSumCapLift R (glcpPhaseIFaceRestrict p p)
      glcpSumCapDominates A' B' C' (-q) R ∧
      glcpInteriorStart (glcpSumCapBlock A') (glcpSumCapBlock B') (glcpSumCapFreeBlock C')
        (glcpSumCapRhs (-q) R) z ∧
      ∃ a : GlcpPhaseIPaired p ⊕ GlcpPhaseIPaired p ⊕ (GlcpPhaseIFree p ⊕ Unit) → BinaryRational,
        (∀ i, glcpPotentialCoordinates z i = (a i).value) ∧
        (∑ i, (a i).bitSize) ≤
          (2 * Fintype.card n + 1) * encodedRationalLcpPhaseIStartWidth M₀ q₀ := by
  intro M q C D R a p
  obtain ⟨ans, hans, hp⟩ := encodedRationalLcpPhaseI_correct M₀ q₀ rowsCap hrowsCap rows hrows
  rw [hu] at hans
  cases hans
  obtain ⟨ha, hs, he, hxM, hsM⟩ := hp
  have hA := encodedLcpPhaseIProgram_surjective M₀ q₀
  have hcap := encodedRationalPhaseIWithListedCharts_start_eq_of_inl D
    rowsCap hrowsCap rows hrows hu
  have hw := encodedRationalPhaseICappedStartWithListedCharts_outputWidth D hA
    rowsCap hrowsCap hcap
  have hv (i) : (a i).value = (u i : ℝ) := by
    change ((u i).num : ℝ) / (u i).den = (u i : ℝ)
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hwidth (i) : (a i).bitSize ≤ encodedRationalLcpPhaseIStartWidth M₀ q₀ := (hw i).bitSize
  exact encodedLcpPhaseIFaceStart_of_encodedPoint M₀ q₀ a
    (by simpa only [hv] using ha) (by simpa only [hv] using hs) (by simpa only [hv] using he)
    (by simpa only [hv] using hxM) (by simpa only [hv] using hsM) hwidth

end Ye
