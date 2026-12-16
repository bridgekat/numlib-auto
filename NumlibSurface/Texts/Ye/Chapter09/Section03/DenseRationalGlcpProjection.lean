/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedProjectionWidth
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpStepWidths
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalEliminationArithmetic

/-!
# Ye, Section 9.3.3: Exact dense rational projection

The rational normal equations use the same pivot search and back-substitution
as their real casts. The kernel residual is returned in canonical rational
coordinates. The normal multiplier may be nonunique when rows are dependent.
-/

open Matrix
open scoped Matrix

namespace Ye

variable {m i : Type*} [Fintype m] [Fintype i]

/-- Exact normal multiplier and residual produced using rational arithmetic. -/
noncomputable def denseRationalKernelProjector (F : Matrix m i ℚ) (g : i → ℚ) :
    Option ((m → ℚ) × (i → ℚ)) × ℕ :=
  let D := max (Fintype.card m) (Fintype.card i)
  let out := denseCompatibleSolve (F * Fᵀ) (F *ᵥ g)
  (out.1.map (fun v ↦ (v, g - Fᵀ *ᵥ v)), out.2 + (2 * D ^ 3 + 4 * D ^ 2 + D))

/-- The rational Gram run casts to the exact real run, including the
arithmetic charge. -/
theorem denseRationalKernelProjector_cast (F : Matrix m i ℚ) (g : i → ℚ) :
    denseScaledKernelProjector (F.map (Rat.castHom ℝ)) (fun j ↦ (g j : ℝ)) =
      let out := denseRationalKernelProjector F g
      (out.1.map (fun (x, r) ↦ (fun j ↦ (x j : ℝ), fun j ↦ (r j : ℝ))), out.2) := by
  let f := Rat.castHom ℝ
  let H := F * Fᵀ
  let b := F *ᵥ g
  have hH : H.map f = F.map f * (F.map f)ᵀ := by
    change (F * Fᵀ).map f = _
    rw [Matrix.map_mul]
    rfl
  have hb : (fun j ↦ f (b j)) = F.map f *ᵥ (fun j ↦ f (g j)) :=
    funext (f.map_mulVec F g)
  unfold denseScaledKernelProjector denseRationalKernelProjector
  dsimp only
  rw [← hH]
  have hb' : (fun j ↦ f (b j)) = F.map (Rat.castHom ℝ) *ᵥ (fun j ↦ (g j : ℝ)) := hb
  rw [← hb', denseCompatibleSolve_map f H b]
  let z := denseCompatibleSolve H b
  change ((z.1.map (fun x j ↦ f (x j))).map _, z.2 + _) = ((z.1.map _).map _, z.2 + _)
  refine Prod.ext ?_ ?_
  · cases hp : z.1 with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      refine ⟨rfl, ?_⟩
      funext j
      change f (g j) - ((F.map f)ᵀ *ᵥ (fun k ↦ f (x k))) j = f (g j - (Fᵀ *ᵥ x) j)
      rw [map_sub, f.map_mulVec Fᵀ x j]
      rfl
  · rfl

/-- The exact rational projection succeeds also when the rows are dependent. -/
theorem denseRationalKernelProjector_correct [DecidableEq m] (F : Matrix m i ℚ) (g : i → ℚ) :
    let F' := F.map (Rat.castHom ℝ)
    let g' := fun j ↦ (g j : ℝ)
    ∃ (v : m → ℚ) (r : i → ℚ), (denseRationalKernelProjector F g).1 = some (v, r) ∧
      (F * Fᵀ) *ᵥ v = F *ᵥ g ∧
      (fun j ↦ (r j : ℝ)) = g' - F'ᵀ *ᵥ (F'ᵀ.pinv *ᵥ g') := by
  classical
  obtain ⟨v', hv', _⟩ := denseScaledKernelProjector_spec (F.map (Rat.castHom ℝ))
    (fun j ↦ (g j : ℝ))
  rw [denseRationalKernelProjector_cast] at hv'
  obtain ⟨⟨v, r⟩, h, hr⟩ := Option.map_eq_some_iff.mp hv'
  have hV : (denseCompatibleSolve (F * Fᵀ) (F *ᵥ g)).1 = some v := by
    obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp h
    have huv : u = v := congrArg Prod.fst he
    rwa [huv] at hu
  exact ⟨v, r, h, denseCompatibleSolve_correct hV, congrArg Prod.snd hr⟩

/-- Cubic arithmetic charge for the rational Gram projection. -/
theorem denseRationalKernelProjector_operations_le (F : Matrix m i ℚ) (g : i → ℚ)
    (hD : 1 ≤ max (Fintype.card m) (Fintype.card i)) :
    (denseRationalKernelProjector F g).2 ≤ 31 * (max (Fintype.card m) (Fintype.card i)) ^ 3 := by
  have h := denseScaledKernelProjector_operations_le (F.map (Rat.castHom ℝ))
    (fun j ↦ (g j : ℝ)) hD
  rwa [denseRationalKernelProjector_cast] at h

private def encodedRat (q : BinaryRational) : ℚ := q.numerator / (q.denominator : ℚ)

private def canonicalRatEncoding (q : ℚ) : BinaryRational := ⟨q.num, q.den, q.den_pos⟩

@[simp] private theorem encodedRat_cast (q : BinaryRational) : (encodedRat q : ℝ) = q.value := by
  simp [encodedRat, BinaryRational.value]

@[simp] private theorem canonicalRatEncoding_value (q : ℚ) :
    (canonicalRatEncoding q).value = (q : ℝ) := by
  change (q.num : ℝ) / q.den = (q : ℝ)
  rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]

private theorem canonicalRatEncoding_bitSize_le {q : ℚ} {a : BinaryRational}
    (h : (q : ℝ) = a.value) : (canonicalRatEncoding q).bitSize ≤ 2 * a.bitSize + 3 := by
  have he : q = encodedRat a := Rat.cast_injective (α := ℝ) (by simpa using h)
  obtain ⟨hn, hd⟩ := a.magnitude_le_pow
  have hn' : |(a.numerator : ℝ)| ≤ 2 ^ a.bitSize := by
    rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hd' : |(((a.denominator : ℤ) : ℝ))| ≤ 2 ^ a.bitSize := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hd
  have hb : RatBinaryWidth a.bitSize q := by
    rw [he]
    change RatBinaryWidth a.bitSize ((a.numerator : ℚ) / (a.denominator : ℚ))
    rw [← Int.cast_natCast, ← Rat.divInt_eq_div]
    exact ratBinaryWidth_of_divInt (Int.natCast_ne_zero.mpr a.denominator_pos.ne') hn' hd'
  exact hb.bitSize

variable {n d : Type*} [Fintype n] [Fintype d]

/-- The rational scaled constraint matrix used by the Gram solve. -/
def glcpEncodedScaledMatrix (a : m × (n ⊕ n ⊕ d) → BinaryRational)
    (x : n ⊕ n ⊕ d → BinaryRational) : Matrix m (n ⊕ n ⊕ d) ℚ :=
  Matrix.of fun r j ↦ encodedRat (a (r, j)) * encodedRat (x j)

/-- The rational scaled gradient used by the Gram solve. -/
def glcpEncodedScaledGradient (x : n ⊕ n ⊕ d → BinaryRational) (ν : BinaryRational) :
    n ⊕ n ⊕ d → ℚ :=
  let Δ := ∑ j, encodedRat (x (Sum.inl j)) * encodedRat (x (Sum.inr (Sum.inl j)))
  let C := encodedRat ν / Δ
  let g := fun j ↦ C * (encodedRat (x (Sum.inl j)) * encodedRat (x (Sum.inr (Sum.inl j)))) - 1
  Sum.elim g (Sum.elim g (fun _ ↦ -1))

/-- The actual rational scaled matrix, scaled gradient, and both inputs to
the normal-equation solve have explicit polynomial reduced widths. Partial
sums inherit the same bounds used for the final Gram entries. -/
theorem glcpEncodedProjectionInputWidths (a : m × (n ⊕ n ⊕ d) → BinaryRational)
    (x : n ⊕ n ⊕ d → BinaryRational) (ν : BinaryRational)
    (hΔ : (∑ j : n, ((x (.inl j)).numerator : ℚ) / (x (.inl j)).denominator *
      (((x (.inr (.inl j))).numerator : ℚ) / (x (.inr (.inl j))).denominator)) ≠ 0) :
    let L := ∑ ij, (a ij).bitSize
    let S := ∑ j, (x j).bitSize
    let K := (2 * S + 1) * Fintype.card n
    let E := L + ν.bitSize + K + 3 * S + 1
    let W := (2 * E + 1) * Fintype.card (n ⊕ n ⊕ d)
    let F := glcpEncodedScaledMatrix a x
    let g := glcpEncodedScaledGradient x ν
    (∀ i j, RatBinaryWidth E (F i j)) ∧ (∀ j, RatBinaryWidth E (g j)) ∧
      (∀ i j, RatBinaryWidth W ((F * Fᵀ) i j)) ∧ (∀ i, RatBinaryWidth W ((F *ᵥ g) i)) := by
  intro L S K E W F g
  have ha (r : m × (n ⊕ n ⊕ d)) : RatBinaryWidth L (encodedRat (a r)) :=
    (a r).ratBinaryWidth.mono
      (Finset.single_le_sum (f := fun j ↦ (a j).bitSize) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ r))
  have hx (j : n ⊕ n ⊕ d) : RatBinaryWidth S (encodedRat (x j)) :=
    (x j).ratBinaryWidth.mono
      (Finset.single_le_sum (f := fun i ↦ (x i).bitSize) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j))
  have hv : RatBinaryWidth ν.bitSize (encodedRat ν) := ν.ratBinaryWidth
  let pair (j : n) := encodedRat (x (Sum.inl j)) * encodedRat (x (Sum.inr (Sum.inl j)))
  let Δ := ∑ j, pair j
  have hpair (j : n) : RatBinaryWidth (2 * S) (pair j) := by
    have hp := ((hx (.inl j)).mul_with_intermediate (hx (.inr (.inl j)))).2.2
    exact hp.mono (by omega)
  have hgap : RatBinaryWidth K Δ := by
    simpa only [K, Δ, Finset.card_univ] using ratBinaryWidth_sum Finset.univ pair _
      (fun j _ ↦ hpair j)
  have hquot := (hv.div_with_intermediate hgap hΔ).2.2
  have h1 : RatBinaryWidth 0 (1 : ℚ) := by norm_num [RatBinaryWidth]
  have hn1 : RatBinaryWidth 0 (-1 : ℚ) := by norm_num [RatBinaryWidth]
  have hgpair (j : n) : RatBinaryWidth E (encodedRat ν / Δ * pair j - 1) :=
    ((((hquot.mul_with_intermediate (hpair j)).2.2).add_sub_with_intermediate h1).2.2.2.2.2.2).mono
      (by dsimp only [E]; omega)
  have hF (i j) : RatBinaryWidth E (F i j) :=
    (((ha (i, j)).mul_with_intermediate (hx j)).2.2).mono (by dsimp only [E]; omega)
  have hg (j) : RatBinaryWidth E (g j) := by
    rcases j with j | j | j
    · exact hgpair j
    · exact hgpair j
    · exact hn1.mono (Nat.zero_le _)
  refine ⟨hF, hg, fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact (ratBinaryWidth_sum Finset.univ _ (2 * E) (fun r _ ↦
      (((hF i r).mul_with_intermediate (hF j r)).2.2).mono (by omega))).mono
        (by simp [W])
  · rw [mulVec_apply_eq_sum]
    exact (ratBinaryWidth_sum Finset.univ _ (2 * E) (fun r _ ↦
      (((hF i r).mul_with_intermediate (hg r)).2.2).mono (by omega))).mono
        (by simp [W])

/-- Compute the exact encoded normal multiplier and projected gradient.
The charge includes forming the scaled matrix and gradient before the Gram solve. -/
noncomputable def glcpDenseEncodedProjection (a : m × (n ⊕ n ⊕ d) → BinaryRational)
    (x : n ⊕ n ⊕ d → BinaryRational) (ν : BinaryRational) :
    Option ((m → BinaryRational) × (n ⊕ n ⊕ d → BinaryRational)) × ℕ :=
  let out := denseRationalKernelProjector (glcpEncodedScaledMatrix a x)
    (glcpEncodedScaledGradient x ν)
  let N := max (Fintype.card m) (Fintype.card (n ⊕ n ⊕ d))
  (out.1.map (fun (v, g) ↦ (canonicalRatEncoding ∘ v, canonicalRatEncoding ∘ g)),
    out.2 + (N ^ 2 + 10 * N + 5))

/-- The actual rational routine computes the exact scaled normal multiplier
and the projected gradient of the GLCP. Its canonical direction encoding
has polynomial width. -/
theorem glcpDenseEncodedProjection_correct [Nonempty n] [DecidableEq m] [DecidableEq n]
    [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d)
    (ρ : ℝ) (hΔ : 0 < glcpObjective p)
    (a : m × (n ⊕ n ⊕ d) → BinaryRational) (x : n ⊕ n ⊕ d → BinaryRational)
    (ν : BinaryRational)
    (ha : ∀ i j, (a (i, j)).value = glcpPotentialConstraint A B C i j)
    (hx : ∀ j, (x j).value = glcpPotentialCoordinates p j)
    (hν : ν.value = (Fintype.card n : ℝ) + ρ) :
    let F := glcpPotentialScaledConstraint A B C p
    let u := glcpPotentialScaledGradient p ρ
    let E := glcpEncodedProjectionExponent a x ν
    ∃ (v : m → BinaryRational) (g : n ⊕ n ⊕ d → BinaryRational),
      (glcpDenseEncodedProjection a x ν).1 = some (v, g) ∧
      (F * Fᵀ) *ᵥ (fun i ↦ (v i).value) = F *ᵥ u ∧
      ∀ j, (g j).value = glcpPotentialProjectedGradient A B C p ρ j ∧
        (g j).bitSize ≤ 2 * (2 * E + 3) + 3 := by
  let F := glcpPotentialScaledConstraint A B C p
  let u := glcpPotentialScaledGradient p ρ
  let Fq := glcpEncodedScaledMatrix a x
  let uq := glcpEncodedScaledGradient x ν
  let f := Rat.castHom ℝ
  have hF : Fq.map f = F := by
    ext i j
    change ((encodedRat (a (i, j)) * encodedRat (x j) : ℚ) : ℝ) =
      (glcpPotentialConstraint A B C * diagonal (glcpPotentialCoordinates p)) i j
    rw [Rat.cast_mul, encodedRat_cast, encodedRat_cast, ha, hx, mul_diagonal]
  have hObj : ((∑ j, encodedRat (x (Sum.inl j)) * encodedRat (x (Sum.inr (Sum.inl j))) : ℚ) : ℝ) =
      glcpObjective p := by
    simp only [Rat.cast_sum, Rat.cast_mul, encodedRat_cast, hx]
    rfl
  have hu : (fun j ↦ (uq j : ℝ)) = u := by
    funext j
    rcases j with j | (j | j)
    · simp only [uq, u, glcpEncodedScaledGradient, Sum.elim_inl, Rat.cast_sub, Rat.cast_mul,
        Rat.cast_one, Rat.cast_div, hObj, encodedRat_cast, hν, hx]
      rfl
    · simp only [uq, u, glcpEncodedScaledGradient, Sum.elim_inl, Sum.elim_inr, Rat.cast_sub,
        Rat.cast_mul, Rat.cast_one, Rat.cast_div, hObj, encodedRat_cast, hν, hx]
      change _ = (((Fintype.card n : ℝ) + ρ) / glcpObjective p) * (p.2.1 j * p.1 j) - 1
      rw [mul_comm (p.2.1 j)]
      rfl
    · change ((-1 : ℚ) : ℝ) = (((Fintype.card n : ℝ) + ρ) / glcpObjective p) *
        (p.2.2 j * 0) - 1
      simp
  obtain ⟨v, g, hret, him, hproj⟩ := denseRationalKernelProjector_correct Fq uq
  rw [hF, hu] at hproj
  obtain ⟨_, w, _, _, hw⟩ := glcpEncodedProjectedGradient_exists A B C p ρ hΔ a x ν ha hx hν
  refine ⟨canonicalRatEncoding ∘ v, canonicalRatEncoding ∘ g, ?_, ?_, ?_⟩
  · unfold glcpDenseEncodedProjection
    change (denseRationalKernelProjector Fq uq).1.map _ = _
    rw [hret]
    rfl
  · have hm : (Fq * Fqᵀ).map f = F * Fᵀ := by
      rw [Matrix.map_mul, ← hF]
      rfl
    have hl := (funext (f.map_mulVec (Fq * Fqᵀ) v)).symm
    have hu' : f ∘ uq = u := hu
    rw [him, funext (f.map_mulVec Fq uq), hm, hF, hu'] at hl
    change (F * Fᵀ) *ᵥ (fun i ↦ (v i : ℝ)) = F *ᵥ u at hl
    simp only [canonicalRatEncoding_value, Function.comp_apply]
    exact hl
  · intro j
    have he (k : n ⊕ n ⊕ d) : (g k : ℝ) = glcpPotentialProjectedGradient A B C p ρ k :=
      congrFun hproj k
    have hW : (w j).bitSize ≤ 2 * glcpEncodedProjectionExponent a x ν + 3 := (hw j).2
    exact ⟨by simp [he j], (canonicalRatEncoding_bitSize_le ((he j).trans (hw j).1.symm)).trans
      (by omega)⟩


/-- The encoded direction used by a rounded run. On valid encoded inputs,
the exact Gram run always returns the direction. -/
noncomputable def glcpDenseEncodedGradient (a : m × (n ⊕ n ⊕ d) → BinaryRational)
    (ν : BinaryRational) (x : n ⊕ n ⊕ d → BinaryRational) : n ⊕ n ⊕ d → BinaryRational :=
  ((glcpDenseEncodedProjection a x ν).1.map Prod.snd).getD (fun _ ↦ ⟨0, 1, Nat.one_pos⟩)

/-- The exact encoded direction provides the gradient required by the
rational rounded chart run. -/
theorem glcpDenseEncodedGradient_correct [Nonempty n] [DecidableEq m] [DecidableEq n]
    [DecidableEq d] (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d)
    (ρ : ℝ) (hΔ : 0 < glcpObjective p)
    (a : m × (n ⊕ n ⊕ d) → BinaryRational) (x : n ⊕ n ⊕ d → BinaryRational)
    (ν : BinaryRational) (ha : ∀ i j, (a (i, j)).value = glcpPotentialConstraint A B C i j)
    (hx : ∀ j, (x j).value = glcpPotentialCoordinates p j)
    (hν : ν.value = (Fintype.card n : ℝ) + ρ) :
    ∀ j, (glcpDenseEncodedGradient a ν x j).value = glcpPotentialProjectedGradient A B C p ρ j ∧
      (glcpDenseEncodedGradient a ν x j).bitSize ≤
        2 * (2 * glcpEncodedProjectionExponent a x ν + 3) + 3 := by
  obtain ⟨v, r, hv, _, hr⟩ := glcpDenseEncodedProjection_correct A B C p ρ hΔ a x ν ha hx hν
  simpa only [glcpDenseEncodedGradient, hv, Option.map_some, Option.getD_some] using hr

/-- The scaled matrix, gradient, and rational Gram projection together
have cubic arithmetic cost. -/
theorem glcpDenseEncodedProjection_operations_le
    (a : m × (n ⊕ n ⊕ d) → BinaryRational) (x : n ⊕ n ⊕ d → BinaryRational) (ν : BinaryRational)
    (hD : 1 ≤ max (Fintype.card m) (Fintype.card (n ⊕ n ⊕ d))) :
    (glcpDenseEncodedProjection a x ν).2 ≤
      47 * (max (Fintype.card m) (Fintype.card (n ⊕ n ⊕ d))) ^ 3 := by
  let D := max (Fintype.card m) (Fintype.card (n ⊕ n ⊕ d))
  have h := denseRationalKernelProjector_operations_le (glcpEncodedScaledMatrix a x)
    (glcpEncodedScaledGradient x ν) hD
  change 1 ≤ D at hD
  have hD₂ : D ≤ D ^ 2 := by nlinarith only [Nat.mul_le_mul_left D hD]
  have hD₃ : D ^ 2 ≤ D ^ 3 := by nlinarith only [Nat.mul_le_mul_left (D ^ 2) hD]
  have hD₁ : 1 ≤ D ^ 3 := hD.trans (hD₂.trans hD₃)
  change _ ≤ 31 * D ^ 3 at h
  change (denseRationalKernelProjector
    (glcpEncodedScaledMatrix a x) (glcpEncodedScaledGradient x ν)).2 +
      (D ^ 2 + 10 * D + 5) ≤ 47 * D ^ 3
  linarith only [h, hD₂, hD₃, hD₁]

end Ye
