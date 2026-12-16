/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseRationalGlcpProjection
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpExecutableRun

/-!
# Ye, Section 9.3.3: Exact rational projection at the rounded GLCP stopping point

Any solution of the scaled Gram equations at the stopping point of the rounded GLCP run gives
the same linearized dual slacks after rescaling. Hence the exact rational projection at that
point yields the relative KKT certificate (9.26)–(9.27) of [ye1997interior].
-/

open Matrix WithLp

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
  [DecidableEq m] [DecidableEq n] [DecidableEq d]

local notation "I" => n ⊕ n ⊕ d

/-- Any solution of the scaled Gram equations yields the same GLCP
linearized dual slacks after rescaling to objective-gradient units. -/
theorem glcpApproxKKT_of_scaledGram
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ}
    {p : GlcpPotentialPoint n d} {ρ ε : ℝ} (hp : glcpInteriorStart A B C q p)
    (hKKT : IsApproxGlcpKKTPoint A B C q p (glcpPotentialMultiplier A B C p ρ) ε)
    (v : m → ℝ)
    (hv : let F := glcpPotentialScaledConstraint A B C p
      (F * Fᵀ) *ᵥ v = F *ᵥ glcpPotentialScaledGradient p ρ) :
    IsApproxGlcpKKTPoint A B C q p
      ((glcpObjective p / (Fintype.card n + ρ)) • v) ε := by
  let F := glcpPotentialScaledConstraint A B C p
  let u := glcpPotentialScaledGradient p ρ
  let z := Fᵀ.pinv *ᵥ u
  have hZ : (F * Fᵀ) *ᵥ z = F *ᵥ u := by
    have h := Matrix.conjTranspose_mul_mul_pinv (Fᵀ)
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h
    change (F * Fᵀ) *ᵥ (Fᵀ.pinv *ᵥ u) = F *ᵥ u
    rw [mulVec_mulVec, Matrix.mul_assoc, h]
  have hnorm : (F * Fᵀ) *ᵥ (v - z) = 0 := by
    rw [mulVec_sub, hv, hZ, sub_self]
  have hdot : (Fᵀ *ᵥ (v - z)) ⬝ᵥ (Fᵀ *ᵥ (v - z)) = 0 := by
    have h := congrArg (dotProduct (v - z)) hnorm
    rw [← mulVec_mulVec, dotProduct_mulVec, dotProduct_zero] at h
    simpa only [show (v - z) ᵥ* F = Fᵀ *ᵥ (v - z) by
      simpa only [transpose_transpose] using vecMul_transpose Fᵀ (v - z)] using h
  have hFt := dotProduct_self_eq_zero.mp hdot
  rw [mulVec_sub, sub_eq_zero] at hFt
  let D := glcpPotentialConstraint A B C
  have hD : Dᵀ *ᵥ v = Dᵀ *ᵥ z := by
    change (D * diagonal (glcpPotentialCoordinates p))ᵀ *ᵥ v =
      (D * diagonal (glcpPotentialCoordinates p))ᵀ *ᵥ z at hFt
    rw [transpose_mul, diagonal_transpose, ← mulVec_mulVec, ← mulVec_mulVec] at hFt
    funext i
    have hi := congrFun hFt i
    rw [mulVec_diagonal, mulVec_diagonal] at hi
    exact (mul_right_inj' (((glcpPotentialCoordinates_pos_iff p).2 hp.2 i).ne')).mp hi
  have hblocks (w : m → ℝ) :
      Dᵀ *ᵥ w = Sum.elim (Aᵀ *ᵥ w) (Sum.elim (Bᵀ *ᵥ w) (Cᵀ *ᵥ w)) := by
    simp [D, glcpPotentialConstraint, transpose_fromCols, fromRows_mulVec]
  rw [hblocks, hblocks] at hD
  have ha : Aᵀ *ᵥ v = Aᵀ *ᵥ z := funext fun i ↦ congrFun hD (.inl i)
  have hb : Bᵀ *ᵥ v = Bᵀ *ᵥ z := funext fun i ↦ congrFun hD (.inr (.inl i))
  have hc : Cᵀ *ᵥ v = Cᵀ *ᵥ z := funext fun i ↦ congrFun hD (.inr (.inr i))
  let δ := glcpObjective p / (Fintype.card n + ρ)
  have hs : glcpLinearizedDualSlacks A B C p.1 p.2.1 (δ • v) =
      glcpLinearizedDualSlacks A B C p.1 p.2.1 (glcpPotentialMultiplier A B C p ρ) := by
    change glcpLinearizedDualSlacks A B C p.1 p.2.1 (δ • v) =
      glcpLinearizedDualSlacks A B C p.1 p.2.1 (δ • z)
    simp only [glcpLinearizedDualSlacks, mulVec_smul, ha, hb, hc]
  simpa only [IsApproxGlcpKKTPoint, glcpLinearizedGap, ← hs] using hKKT

/-- Interpret a binary numerator and denominator as an exact rational. -/
def BinaryRational.toRat (a : BinaryRational) : ℚ := a.numerator / (a.denominator : ℚ)

/-- Rational interpretation is consistent with the real value. -/
theorem BinaryRational.toRat_cast (a : BinaryRational) : (a.toRat : ℝ) = a.value := by
  simp [BinaryRational.toRat, BinaryRational.value]

/-- Scale the encoded normal solution using the exact rational gap and
weight to recover the multiplier of Equation (9.26). -/
def glcpScaledEncodedMultiplier (ν : BinaryRational) (w : I → BinaryRational)
    (v : m → BinaryRational) (i : m) : ℚ :=
  (glcpEncodedComplementarityGap w).toRat / ν.toRat * (v i).toRat

omit [DecidableEq m] in
/-- With the exact rational Gram routine in the rounded chart run, the
first stopping iterate gives a small gap or an approximate KKT certificate
with the actual rational multiplier computed by the routine. -/
theorem glcpDenseRoundedRun_stops [Nonempty n]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {a : ℝ}
    (ha : a ≠ 0) {T : Matrix m I ℤ} {b : m → ℤ}
    (hT : T.map (Int.castRingHom ℝ) = a • glcpPotentialConstraint A B C)
    (hb : (fun i ↦ (b i : ℝ)) = a • q) (chart : IntegerAffineChart T b)
    (A₀ : m × I → BinaryRational)
    (hA₀ : ∀ i j, (A₀ (i, j)).value = glcpPotentialConstraint A B C i j)
    {ρ R₀ : ℝ} (hρ : 0 < ρ) (ε : ℚ) (hε : 0 < (ε : ℝ))
    (v : BinaryRational) (hν : v.value = (Fintype.card n : ℝ) + ρ)
    (hparam : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      N + Real.sqrt N ≤ v.value * (ε : ℝ))
    (w₀ : I → BinaryRational) (hp₀ : glcpInteriorStart A B C q (glcpEncodedPoint w₀))
    (L H R J U : ℕ)
    (hDen : (chart.denominator : ℝ) ≤ 2 ^ L)
    (hOrigin : ∀ i, |(chart.origin i : ℝ)| ≤ 2 ^ L)
    (hDir : ∀ i j, |(chart.directions i j : ℝ)| ≤ 2 ^ L)
    (hpL : ∀ i, ((2 : ℝ) ^ H)⁻¹ ≤ (w₀ i).value)
    (hwU : ∀ i, (w₀ i).bitSize ≤ U)
    (hcap : ∀ u, glcpInteriorStart A B C q u → ∀ i, |glcpPotentialCoordinates u i| ≤ (2 : ℝ) ^ R)
    (hJ : ((2 : ℝ) ^ J)⁻¹ ≤
      (glcpRelativeRoundingTolerance (v.toRat) (Fintype.card n) (Fintype.card d) : ℝ))
    (hbound : glcpFreeBlockBound A B C q R₀) :
    let gradient := glcpDenseEncodedGradient A₀ v
    let w := glcpChartRoundedRun chart L H J ε (v.toRat) gradient w₀
    let p := fun k ↦ glcpEncodedPoint (w k)
    ∃ k ≤ glcpRoundedPotentialIterationBound (p 0) ρ R₀ ε (v.toRat),
      glcpChartContinue ε (w k) (gradient (w k)) = false ∧
      (∀ j < k, glcpChartContinue ε (w j) (gradient (w j)) = true) ∧
      glcpInteriorStart A B C q (p k) ∧
      (glcpObjective (p k) < ε ∨
        ∃ (z : m → BinaryRational) (g : I → BinaryRational),
          (glcpDenseEncodedProjection A₀ (w k) v).1 = some (z, g) ∧
          IsApproxGlcpKKTPoint A B C q (p k)
            (fun i ↦ (glcpScaledEncodedMultiplier v (w k) z i : ℝ)) ε) ∧
      ∀ i, (w k i).bitSize ≤ glcpRoundedEntryWidth U L (Fintype.card I) H J R k := by
  classical
  intro gradient w p
  have hν₀ : 0 ≤ v.toRat := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    rw [BinaryRational.toRat_cast, hν]
    positivity
  have hg (x : I → BinaryRational) (hp : glcpInteriorStart A B C q (glcpEncodedPoint x)) (i : I) :
      (gradient x i).value = glcpPotentialProjectedGradient A B C (glcpEncodedPoint x) ρ i :=
    (glcpDenseEncodedGradient_correct A B C _ ρ (glcpObjective_pos hp.2.1 hp.2.2.1)
      A₀ x v hA₀ (fun j ↦ (glcpEncodedPoint_coordinates x j).symm) hν i).1
  have hparam' : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      N + Real.sqrt N ≤ (v.toRat : ℝ) * (ε : ℝ) := by
    rw [BinaryRational.toRat_cast]
    exact hparam
  obtain ⟨k, hk, hstop, hprior, hp, hcert, hwidth⟩ := glcpChartRoundedRun_stops
    ha hT hb chart hρ ε hε ((BinaryRational.toRat_cast v).trans hν) hν₀ hparam' w₀ hp₀ L H R J U
    hDen hOrigin hDir hpL hwU hcap hJ hbound gradient hg
  refine ⟨k, hk, hstop, hprior, hp, hcert.imp id ?_, hwidth⟩
  intro hKKT
  have hΔ := glcpObjective_pos hp.2.1 hp.2.2.1
  obtain ⟨z, g, hzg, hn, _⟩ := glcpDenseEncodedProjection_correct A B C (p k) ρ hΔ A₀
    (w k) v hA₀ (fun j ↦ (glcpEncodedPoint_coordinates (w k) j).symm) hν
  refine ⟨z, g, hzg, ?_⟩
  have he : (fun i ↦ (glcpScaledEncodedMultiplier v (w k) z i : ℝ)) =
      (glcpObjective (p k) / (Fintype.card n + ρ)) • (fun i ↦ (z i).value) := by
    have hgap : (glcpEncodedComplementarityGap (w k)).value = glcpObjective (p k) := by
      rw [glcpEncodedComplementarityGap_value]
      rfl
    funext i
    simp only [glcpScaledEncodedMultiplier, Rat.cast_mul, Rat.cast_div, BinaryRational.toRat_cast,
      hgap, hν]
    rfl
  rw [he]
  exact glcpApproxKKT_of_scaledGram hp hKKT _ hn

end Ye
