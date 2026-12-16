/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseI
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedInitialPotential
import NumlibSurface.Texts.Ye.Chapter09.Section03.PhaseICappedRun

/-!
# Ye, Section 9.3.3: Encoded starts on the reduced capped face

The maximum-support witness supplies all retained coordinates and the
positive cap slack. Restriction and promotion preserve the sum and
only reorder the encoded coordinates.
-/

open Matrix Set

namespace Ye

open Classical in
private theorem sum_support_split {ι : Type*} [Fintype ι] (P Q : ι → Prop)
    (x : ι → ℝ) (hx : ∀ i, ¬ P i → x i = 0) :
    (∑ i : {i // P i ∧ Q i}, x i.val) + ∑ i : {i // P i ∧ ¬ Q i}, x i.val = ∑ i, x i := by
  classical
  let e₁ : {i : {i // P i} // Q i.val} ≃ {i // P i ∧ Q i} :=
    ⟨fun i ↦ ⟨i.val.val, i.val.property, i.property⟩,
      fun i ↦ ⟨⟨i.val, i.property.1⟩, i.property.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ : {i : {i // P i} // ¬ Q i.val} ≃ {i // P i ∧ ¬ Q i} :=
    ⟨fun i ↦ ⟨i.val.val, i.val.property, i.property⟩,
      fun i ↦ ⟨⟨i.val, i.property.1⟩, i.property.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h₁ : (∑ i : {i : {i // P i} // Q i.val}, x i.val.val) =
      ∑ i : {i // P i ∧ Q i}, x i.val := Fintype.sum_equiv e₁ _ _ (fun _ ↦ rfl)
  have h₂ : (∑ i : {i : {i // P i} // ¬ Q i.val}, x i.val.val) =
      ∑ i : {i // P i ∧ ¬ Q i}, x i.val := Fintype.sum_equiv e₂ _ _ (fun _ ↦ rfl)
  rw [← h₁, ← h₂, Fintype.sum_subtype_add_sum_subtype
    (fun i : {i // P i} ↦ Q i.val) (fun i ↦ x i.val)]
  have h₀ : (∑ i : {i // ¬ P i}, x i.val) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hx i.val i.property
  simpa only [h₀, add_zero] using Fintype.sum_subtype_add_sum_subtype P x

variable {m n d : Type*} [Fintype n] [Fintype d]

open Classical in
/-- Deleting coordinates forced to zero and promoting unpaired survivors
preserves the sum of any feasible point. -/
theorem glcpSumCapTotal_phaseIFaceRestrict_eq
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ}
    {p u : GlcpPotentialPoint n d}
    (hp : p ∈ glcpFeasible A B C q) (hu : u ∈ glcpFeasible A B C q)
    (hmax : ∀ i, glcpPotentialCoordinates p i = 0 →
      ∀ z ∈ glcpFeasible A B C q, glcpPotentialCoordinates z i = 0) :
    glcpSumCapTotal (glcpPhaseIFaceRestrict p u) = glcpSumCapTotal u := by
  classical
  have hx : (∑ i : GlcpPhaseIPaired p, u.1 i.val) + ∑ i : GlcpPhaseIPrimalOnly p, u.1 i.val =
      ∑ i, u.1 i := by
    apply sum_support_split (fun i ↦ 0 < p.1 i) (fun i ↦ 0 < p.2.1 i) u.1
    exact fun i hi ↦ hmax (Sum.inl i) (le_antisymm (le_of_not_gt hi) (hp.2.1 i)) u hu
  have hs₀ := sum_support_split (fun i ↦ 0 < p.2.1 i) (fun i ↦ 0 < p.1 i) u.2.1
    (fun i hi ↦ hmax (Sum.inr (Sum.inl i)) (le_antisymm (le_of_not_gt hi) (hp.2.2.1 i)) u hu)
  have hs : (∑ i : GlcpPhaseIPaired p, u.2.1 i.val) + ∑ i : GlcpPhaseISlackOnly p, u.2.1 i.val =
      ∑ i, u.2.1 i := by
    let e₁ : GlcpPhaseIPaired p ≃ {i : n // 0 < p.2.1 i ∧ 0 < p.1 i} :=
      Equiv.subtypeEquivRight (fun _ ↦ and_comm)
    let e₂ : GlcpPhaseISlackOnly p ≃ {i : n // 0 < p.2.1 i ∧ ¬ 0 < p.1 i} :=
      Equiv.subtypeEquivRight (fun _ ↦ and_comm)
    have h₁ : (∑ i : GlcpPhaseIPaired p, u.2.1 i.val) =
        ∑ i : {i : n // 0 < p.2.1 i ∧ 0 < p.1 i}, u.2.1 i.val :=
      Fintype.sum_equiv e₁ _ _ (fun _ ↦ rfl)
    have h₂ : (∑ i : GlcpPhaseISlackOnly p, u.2.1 i.val) =
        ∑ i : {i : n // 0 < p.2.1 i ∧ ¬ 0 < p.1 i}, u.2.1 i.val :=
      Fintype.sum_equiv e₂ _ _ (fun _ ↦ rfl)
    rw [h₁, h₂]
    exact hs₀
  have hz : (∑ i : GlcpPhaseIRetainedFree p, u.2.2 i.val) = ∑ i, u.2.2 i := by
    have hzero : (∑ i : {i : d // ¬ 0 < p.2.2 i}, u.2.2 i.val) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hmax (Sum.inr (Sum.inr i.val))
        (le_antisymm (le_of_not_gt i.property) (hp.2.2.2 i.val)) u hu
    simpa only [hzero, add_zero] using
      Fintype.sum_subtype_add_sum_subtype (fun i ↦ 0 < p.2.2 i) u.2.2
  simp only [glcpSumCapTotal, glcpPhaseIFaceRestrict, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  linarith only [hx, hs, hz]

/-- An LCP feasible pair gives a GLCP feasible point with an empty free block. -/
theorem glcpFeasible_of_lcp [DecidableEq n] {M : Matrix n n ℝ} {q : n → ℝ} {x s : n → ℝ}
    (h : LinearComplementarityFeasible M q x s) :
    lcpPotentialPoint (x, s) ∈ glcpFeasible M (-1) (0 : Matrix n PEmpty.{1} ℝ) (-q) := by
  refine ⟨?_, h.2.1, h.2.2, fun i ↦ PEmpty.elim i⟩
  change M *ᵥ x + (-1 : Matrix n n ℝ) *ᵥ s +
    (0 : Matrix n PEmpty.{1} ℝ) *ᵥ (0 : PEmpty.{1} → ℝ) = -q
  rw [neg_mulVec, one_mulVec, zero_mulVec, add_zero, h.1, neg_add, ← add_assoc, add_neg_cancel,
    zero_add]

/-- Recover LCP feasibility from the corresponding GLCP feasible point. -/
theorem lcp_of_glcpFeasible [DecidableEq n] {M : Matrix n n ℝ} {q : n → ℝ}
    {u : GlcpPotentialPoint n PEmpty.{1}}
    (h : u ∈ glcpFeasible M (-1) (0 : Matrix n PEmpty.{1} ℝ) (-q)) :
    LinearComplementarityFeasible M q u.1 u.2.1 := by
  refine ⟨?_, h.2.1, h.2.2.1⟩
  have he := h.1
  rw [neg_mulVec, one_mulVec, zero_mulVec, add_zero, ← sub_eq_add_neg, sub_eq_iff_eq_add] at he
  rw [he]
  abel

private def encodedLcpPhaseIFaceIndex (p : GlcpPotentialPoint n PEmpty.{1}) :
    GlcpPhaseIPaired p ⊕ GlcpPhaseIPaired p ⊕ (GlcpPhaseIFree p ⊕ Unit) → (n ⊕ n) ⊕ Unit
  | .inl i => .inl (.inl i.val)
  | .inr (.inl i) => .inl (.inr i.val)
  | .inr (.inr (.inl (.inl i))) => .inl (.inl i.val)
  | .inr (.inr (.inl (.inr (.inl i)))) => .inl (.inr i.val)
  | .inr (.inr (.inl (.inr (.inr i)))) => PEmpty.elim i.val
  | .inr (.inr (.inr _)) => .inr ()

omit [Fintype n] in
private theorem encodedLcpPhaseIFaceIndex_injective (p : GlcpPotentialPoint n PEmpty.{1}) :
    Function.Injective (encodedLcpPhaseIFaceIndex p) := by
  rintro (i | (i | ((i | (i | i)) | ⟨⟩))) (j | (j | ((j | (j | j)) | ⟨⟩))) h <;>
    first
      | exact PEmpty.elim i.val
      | exact PEmpty.elim j.val
      | simp only [encodedLcpPhaseIFaceIndex, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq] at h
  all_goals first
    | rfl
    | (simp only [Sum.inl.injEq, Sum.inr.injEq]; exact Subtype.ext h)
    | exact False.elim (j.property.2 (h ▸ i.property.2))
    | exact False.elim (i.property.2 (h.symm ▸ j.property.2))
    | exact False.elim (j.property.1 (h ▸ i.property.1))
    | exact False.elim (i.property.1 (h.symm ▸ j.property.1))

omit [Fintype n] in
private theorem phaseIRestrict_recover_lcp (p : GlcpPotentialPoint n PEmpty.{1})
    (w : GlcpPotentialPoint (GlcpPhaseIPaired p) (GlcpPhaseIFree p)) :
    glcpPhaseIFaceRestrict p (glcpPhaseIFaceRecover p w) = w := by
  let f : GlcpPhaseIPaired p ⊕ GlcpPhaseIPrimalOnly p → n := Sum.elim Subtype.val Subtype.val
  let g : GlcpPhaseIPaired p ⊕ GlcpPhaseISlackOnly p → n := Sum.elim Subtype.val Subtype.val
  have hf : Function.Injective f := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change i.val = j.val at h
      exact (j.property.2 (h ▸ i.property.2)).elim
    · change i.val = j.val at h
      exact (i.property.2 (h.symm ▸ j.property.2)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have hg : Function.Injective g := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change i.val = j.val at h
      exact (j.property.1 (h ▸ i.property.1)).elim
    · change i.val = j.val at h
      exact (i.property.1 (h.symm ▸ j.property.1)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · exact hf.extend_apply _ _ (Sum.inl i)
  · exact hg.extend_apply _ _ (Sum.inl i)
  · rcases i with i | (i | i)
    · exact hf.extend_apply _ _ (Sum.inr i)
    · exact hg.extend_apply _ _ (Sum.inr i)
    · exact PEmpty.elim i.val

open Classical in
/-- The reduced capped system has at most the original two LCP blocks and
one additional slack coordinate. -/
theorem encodedLcpPhaseIFace_card_le (p : GlcpPotentialPoint n PEmpty.{1}) :
    2 * Fintype.card (GlcpPhaseIPaired p) +
      Fintype.card (GlcpPhaseIFree p ⊕ Unit) ≤ 2 * Fintype.card n + 1 := by
  have h := Fintype.card_le_of_injective _ (encodedLcpPhaseIFaceIndex_injective p)
  simp only [Fintype.card_sum, Fintype.card_unit] at h ⊢
  omega

open Classical in
/-- An encoded capped maximum-support point yields a strictly feasible start
of the reduced system. The cap dominates the whole reduced feasible face. -/
theorem encodedLcpPhaseIFaceStart_of_encodedPoint [DecidableEq n] {W : ℕ}
    (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) (a : (n ⊕ n) ⊕ Unit → BinaryRational)
    (ha : LinearComplementarityFeasible (Matrix.of fun i j ↦ (M₀ i j).value)
      (fun i ↦ (q₀ i).value) (fun i ↦ (a (Sum.inl (Sum.inl i))).value)
      (fun i ↦ (a (Sum.inl (Sum.inr i))).value))
    (hs : 0 < (a (Sum.inr ())).value)
    (he : (∑ i, (a (Sum.inl (Sum.inl i))).value) + (∑ i, (a (Sum.inl (Sum.inr i))).value) +
      (a (Sum.inr ())).value = (encodedLcpPhaseIProgram M₀ q₀).phaseICap)
    (hxM : ∀ i, (a (Sum.inl (Sum.inl i))).value = 0 →
      ∀ x s, LinearComplementarityFeasible (Matrix.of fun i j ↦ (M₀ i j).value)
        (fun i ↦ (q₀ i).value) x s → x i = 0)
    (hsM : ∀ i, (a (Sum.inl (Sum.inr i))).value = 0 →
      ∀ x s, LinearComplementarityFeasible (Matrix.of fun i j ↦ (M₀ i j).value)
        (fun i ↦ (q₀ i).value) x s → s i = 0)
    (hwidth : ∀ i, (a i).bitSize ≤ W) :
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let q := fun i ↦ (q₀ i).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    let D := encodedLcpPhaseIProgram M₀ q₀
    let R := D.phaseICap
    let p := lcpPotentialPoint ((fun i ↦ (a (Sum.inl (Sum.inl i))).value),
      fun i ↦ (a (Sum.inl (Sum.inr i))).value)
    p ∈ glcpFeasible M (-1) C (-q) ∧
      (∀ i, glcpPotentialCoordinates p i = 0 →
        ∀ u ∈ glcpFeasible M (-1) C (-q), glcpPotentialCoordinates u i = 0) ∧
      let A' := glcpPhaseIPairedMatrix p M
      let B' := glcpPhaseIPairedMatrix p (-1 : Matrix n n ℝ)
      let C' := glcpPhaseIFreeMatrix p M (-1) C
      let z := glcpSumCapLift R (glcpPhaseIFaceRestrict p p)
      glcpSumCapDominates A' B' C' (-q) R ∧
      glcpInteriorStart (glcpSumCapBlock A') (glcpSumCapBlock B') (glcpSumCapFreeBlock C')
        (glcpSumCapRhs (-q) R) z ∧
      ∃ a : GlcpPhaseIPaired p ⊕ GlcpPhaseIPaired p ⊕ (GlcpPhaseIFree p ⊕ Unit) → BinaryRational,
        (∀ i, glcpPotentialCoordinates z i = (a i).value) ∧
        (∑ i, (a i).bitSize) ≤ (2 * Fintype.card n + 1) * W := by
  classical
  dsimp only
  let M := Matrix.of fun i j ↦ (M₀ i j).value
  let q := fun i ↦ (q₀ i).value
  let C : Matrix n PEmpty.{1} ℝ := 0
  let D := encodedLcpPhaseIProgram M₀ q₀
  let R := D.phaseICap
  let p := lcpPotentialPoint ((fun i ↦ (a (Sum.inl (Sum.inl i))).value),
    fun i ↦ (a (Sum.inl (Sum.inr i))).value)
  have hp : p ∈ glcpFeasible M (-1) C (-q) := glcpFeasible_of_lcp ha
  have hmax (i : n ⊕ n ⊕ PEmpty.{1}) (hi : glcpPotentialCoordinates p i = 0)
      (u : GlcpPotentialPoint n PEmpty.{1}) (hu : u ∈ glcpFeasible M (-1) C (-q)) :
      glcpPotentialCoordinates u i = 0 := by
    rcases i with i | (i | i)
    · exact hxM i hi u.1 u.2.1 (lcp_of_glcpFeasible hu)
    · exact hsM i hi u.1 u.2.1 (lcp_of_glcpFeasible hu)
    · exact PEmpty.elim i
  have hcap : glcpSumCapTotal (glcpPhaseIFaceRestrict p p) + (a (Sum.inr ())).value = R := by
    rw [glcpSumCapTotal_phaseIFaceRestrict_eq hp hp hmax]
    simpa [p, glcpSumCapTotal, lcpPotentialPoint] using he
  have hR : glcpSumCapTotal (glcpPhaseIFaceRestrict p p) < R := by linarith
  refine ⟨hp, hmax, ?_,
    glcpSumCapLift_interior (glcpPhaseIFaceRestrict_interior hp hmax) hR, ?_⟩
  · intro w hw
    let u := glcpPhaseIFaceRecover p w
    have hu : u ∈ glcpFeasible M (-1) C (-q) :=
      (glcpPhaseIFace_feasible_iff p M (-1) C (-q) w).1 hw
    let v := Sum.elim u.1 u.2.1
    have hv : v ∈ D.toLinearProgram.primalFeasible :=
      (mem_encodedLcpPhaseIProgram_iff M₀ q₀ _).2 (lcp_of_glcpFeasible hu)
    obtain ⟨v₀, hv₀, hle, hsum⟩ := D.primalFeasible_has_dominating_sumCap
      (encodedLcpPhaseIProgram_surjective M₀ q₀) v hv
    let u₀ := lcpPotentialPoint (v₀ ∘ Sum.inl, v₀ ∘ Sum.inr)
    have hu₀ : u₀ ∈ glcpFeasible M (-1) C (-q) := glcpFeasible_of_lcp
      ((mem_encodedLcpPhaseIProgram_iff M₀ q₀ _).1 hv₀)
    let w₀ := glcpPhaseIFaceRestrict p u₀
    have hw₀ := (glcpPhaseIFace_feasible_iff p M (-1) C (-q) _).2
      ((glcpPhaseIFaceRecover_restrict hp hmax hu₀).symm ▸ hu₀)
    refine ⟨w₀, hw₀, ?_, ?_⟩
    · rw [← phaseIRestrict_recover_lcp p w]
      rintro (i | (i | (i | (i | i))))
      · exact hle (Sum.inl i.val)
      · exact hle (Sum.inr i.val)
      · exact hle (Sum.inl i.val)
      · exact hle (Sum.inr i.val)
      · exact PEmpty.elim i.val
    · rw [glcpSumCapTotal_phaseIFaceRestrict_eq hp hu₀ hmax]
      have hsum' : glcpSumCapTotal u₀ ≤ (2 : ℝ) ^ D.sumCapExponent := by
        simpa [u₀, glcpSumCapTotal, lcpPotentialPoint, Fintype.sum_sum_type] using hsum
      exact hsum'.trans_lt (lt_add_of_pos_right _ zero_lt_one)
  · refine ⟨a ∘ encodedLcpPhaseIFaceIndex p, ?_, ?_⟩
    · rintro (i | (i | ((i | (i | i)) | ⟨⟩)))
      · rfl
      · rfl
      · rfl
      · rfl
      · exact PEmpty.elim i.val
      · change R - glcpSumCapTotal (glcpPhaseIFaceRestrict p p) = (a (Sum.inr ())).value
        linarith
    · have hc := encodedLcpPhaseIFace_card_le p
      have hb := Finset.sum_le_sum (s := Finset.univ)
        (fun i (_ : i ∈ Finset.univ) ↦ hwidth (encodedLcpPhaseIFaceIndex p i))
      simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at hb
      exact hb.trans (Nat.mul_le_mul_right _ (by
        simp only [Fintype.card_sum, Fintype.card_unit] at hc ⊢
        omega))

open Classical in
/-- The encoded maximum-support point gives a strictly feasible start for the
capped reduced GLCP. The cap dominates the entire reduced feasible face, and
the retained coordinates and cap slack have polynomial total encoding width. -/
theorem exists_encodedLcpPhaseIFaceStart [DecidableEq n] (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational)
    (hf : ∃ x s, LinearComplementarityFeasible (Matrix.of fun i j ↦ (M₀ i j).value)
      (fun i ↦ (q₀ i).value) x s) :
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let q := fun i ↦ (q₀ i).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    let D := encodedLcpPhaseIProgram M₀ q₀
    let R := D.phaseICap
    ∃ p : GlcpPotentialPoint n PEmpty.{1}, p ∈ glcpFeasible M (-1) C (-q) ∧
      (∀ i, glcpPotentialCoordinates p i = 0 →
        ∀ u ∈ glcpFeasible M (-1) C (-q), glcpPotentialCoordinates u i = 0) ∧
      let A' := glcpPhaseIPairedMatrix p M
      let B' := glcpPhaseIPairedMatrix p (-1 : Matrix n n ℝ)
      let C' := glcpPhaseIFreeMatrix p M (-1) C
      let z := glcpSumCapLift R (glcpPhaseIFaceRestrict p p)
      glcpSumCapDominates A' B' C' (-q) R ∧
      glcpInteriorStart (glcpSumCapBlock A') (glcpSumCapBlock B') (glcpSumCapFreeBlock C')
        (glcpSumCapRhs (-q) R) z ∧
      ∃ a : GlcpPhaseIPaired p ⊕ GlcpPhaseIPaired p ⊕ (GlcpPhaseIFree p ⊕ Unit) → BinaryRational,
        (∀ i, glcpPotentialCoordinates z i = (a i).value) ∧
        (∑ i, (a i).bitSize) ≤ (2 * Fintype.card n + 1) * D.phaseIStartWidth := by
  obtain ⟨a, ha, hs, he, hxM, hsM, hwidth⟩ := exists_encodedLcpPhaseIStart M₀ q₀ hf
  exact ⟨_, encodedLcpPhaseIFaceStart_of_encodedPoint M₀ q₀ a ha hs he hxM hsM hwidth⟩

/-- An encoded positive start and an encoded cap give a polynomial
bound for the iteration budget on the reduced nonempty paired face. -/
theorem glcpPotentialIterationBound_le_of_encodedCappedStart [Nonempty n]
    {z : GlcpPotentialPoint n d} (a : n ⊕ n ⊕ d → BinaryRational)
    (ha : ∀ i, glcpPotentialCoordinates z i = (a i).value)
    (hpos : ∀ i, 0 < glcpPotentialCoordinates z i)
    {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {N S L : ℕ} (hN : 2 * Fintype.card n + Fintype.card d ≤ N)
    (hS : (∑ i, (a i).bitSize) ≤ S) (hL : Real.log R ≤ (L : ℝ)) :
    let K : ℝ := 2 * Fintype.card n + Fintype.card d
    let ρ := (K + Real.sqrt K) / ε - Fintype.card n
    let V := 2 * (N : ℝ) * (1 / ε)
    (glcpPotentialIterationBound z ρ R ε : ℝ) ≤
      2 + 4 * V ^ 2 * (1 / ε) + 4 * V * (V * (N + 2 * S) + S + N * L) := by
  let k : ℝ := Fintype.card n
  let j : ℝ := Fintype.card d
  let K := 2 * k + j
  let ρ := (K + Real.sqrt K) / ε - k
  let ν := k + ρ
  let V := 2 * (N : ℝ) * (1 / ε)
  let σ := V * ((N : ℝ) + 2 * S) + S
  have hk : 1 ≤ k := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt
      (Fintype.card_pos : 0 < Fintype.card n))
    simpa only [Nat.cast_one] using h
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have hK : 2 ≤ K := by dsimp [K]; linarith
  have hKN : K ≤ (N : ℝ) := by
    dsimp [K, k, j]
    exact_mod_cast hN
  have hjN : j ≤ N := by dsimp [K] at hKN; linarith
  have hkN : k ≤ N := by dsimp [K] at hKN; linarith
  have hν : ν = (K + Real.sqrt K) / ε := by dsimp [ν, ρ]; ring
  have hνK : K ≤ ν := by
    rw [hν]
    have hprod : K * ε ≤ K := mul_le_of_le_one_right (by linarith) hε₁
    exact (le_div_iff₀ hε).2 (hprod.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  have hνV : ν ≤ V := by
    have hsqrt : Real.sqrt K ≤ K := (Real.sqrt_le_iff).2
      ⟨by linarith, le_self_pow₀ (by linarith) (by norm_num)⟩
    rw [hν]
    change (K + Real.sqrt K) / ε ≤ 2 * (N : ℝ) * (1 / ε)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hε.le
  have hρ : 0 ≤ ρ := by dsimp [ν, K] at hνK; linarith [show 0 ≤ j by positivity]
  have hν₂ : 2 ≤ ν := hK.trans hνK
  have hν₀ : 0 ≤ ν := by linarith
  have hV₀ : 0 ≤ V := hν₀.trans hνV
  have hS' : ((∑ i, (a i).bitSize : ℕ) : ℝ) ≤ S := by exact_mod_cast hS
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hstart := glcpPotential_le_encoded_width a ha hpos hν₀
  have hb : glcpPotential ρ z ≤ k * Real.log k + σ := by
    have hbar := mul_le_mul hνV (show k + 2 * ((∑ i, (a i).bitSize : ℕ) : ℝ) ≤
      (N : ℝ) + 2 * S by linarith) (by positivity) hV₀
    have hlogk := Real.log_nonneg hk
    change glcpPotential ρ z ≤ ν * (k + 2 * ((∑ i, (a i).bitSize : ℕ) : ℝ)) +
      ((∑ i, (a i).bitSize : ℕ) : ℝ) at hstart
    dsimp [σ]
    nlinarith only [hbar, hS', hstart, mul_nonneg (by linarith : 0 ≤ k) hlogk]
  have hbudget := theorem_9_23_iteration_bound hρ hR hε hε₁ hσ hν₂ hb
  have hlogR := Real.log_nonneg hR
  have hlogε := Real.log_nonneg ((one_le_div hε).2 hε₁)
  have hT : Real.log (1 / ε) ≤ (1 / ε) :=
    (Real.log_le_sub_one_of_pos (one_div_pos.mpr hε)).trans (sub_le_self _ zero_le_one)
  change (glcpPotentialIterationBound z ρ R ε : ℝ) ≤
    2 + 4 * V ^ 2 * (1 / ε) + 4 * V * (σ + (N : ℝ) * L)
  refine hbudget.trans ?_
  change 2 + 4 * ν ^ 2 * Real.log (1 / ε) + 4 * ν * (σ + j * Real.log R) ≤ _
  have h₁ := mul_le_mul
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hν₀ hV₀).2 hνV) (by norm_num : (0 : ℝ) ≤ 4))
    hT hlogε (by positivity)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hνV (by norm_num : (0 : ℝ) ≤ 4))
    (add_le_add_left (mul_le_mul hjN hL hlogR (by positivity)) σ)
    (by positivity) (by positivity)
  linarith only [h₁, h₂]

/-- The encoded Phase I start gives a polynomial iteration bound for the
capped projected algorithm, including the case with no retained pair. -/
theorem exists_encodedCappedLcpStationarity [DecidableEq n]
    (M₀ : n → n → BinaryRational) (q₀ : n → BinaryRational)
    (hf : ∃ x s, LinearComplementarityFeasible (Matrix.of fun i j ↦ (M₀ i j).value)
      (fun i ↦ (q₀ i).value) x s) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let q := fun i ↦ (q₀ i).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    let D := encodedLcpPhaseIProgram M₀ q₀
    let N : ℕ := 2 * Fintype.card n + 1
    let S := N * D.phaseIStartWidth
    let L := D.sumCapExponent + 1
    let V := 2 * (N : ℝ) * (1 / ε)
    ∃ z ∈ glcpFeasible M (-1) C (-q), ∃ k : ℕ,
      (k : ℝ) ≤ 2 + 4 * V ^ 2 * (1 / ε) + 4 * V * (V * (N + 2 * S) + S + N * L) ∧
      (glcpObjective z < ε ∨ ∃ π, IsApproxGlcpKKTPoint M (-1) C (-q) z π ε) := by
  classical
  dsimp only
  let M := Matrix.of fun i j ↦ (M₀ i j).value
  let q := fun i ↦ (q₀ i).value
  let C : Matrix n PEmpty.{1} ℝ := 0
  let D := encodedLcpPhaseIProgram M₀ q₀
  let R := D.phaseICap
  let N := 2 * Fintype.card n + 1
  let S := N * D.phaseIStartWidth
  let L := D.sumCapExponent + 1
  let V := 2 * (N : ℝ) * (1 / ε)
  obtain ⟨p, hp, hmax, hdom, hstart, a, henc, hsize⟩ :=
    exists_encodedLcpPhaseIFaceStart M₀ q₀ hf
  rcases isEmpty_or_nonempty (GlcpPhaseIPaired p) with hempty | hpair
  · let := hempty
    have he := glcpPhaseIFace_objective p (glcpPhaseIFaceRestrict p p)
    rw [glcpPhaseIFaceRecover_restrict hp hmax hp] at he
    have hzero : glcpObjective p = 0 := by simpa [glcpObjective, dotProduct] using he
    refine ⟨p, hp, 0, ?_, Or.inl ?_⟩
    · simp only [Nat.cast_zero]
      positivity
    · simpa [hzero] using hε
  · let := hpair
    let A' := glcpPhaseIPairedMatrix p M
    let B' := glcpPhaseIPairedMatrix p (-1 : Matrix n n ℝ)
    let C' := glcpPhaseIFreeMatrix p M (-1) C
    let z := glcpSumCapLift R (glcpPhaseIFaceRestrict p p)
    let K : ℝ := 2 * Fintype.card (GlcpPhaseIPaired p) + Fintype.card (GlcpPhaseIFree p ⊕ Unit)
    let ρ := (K + Real.sqrt K) / ε - Fintype.card (GlcpPhaseIPaired p)
    let run := glcpPotentialIterate (glcpSumCapBlock A') (glcpSumCapBlock B')
      (glcpSumCapFreeBlock C') z ρ
    have hparam : (Fintype.card (GlcpPhaseIPaired p) : ℝ) + ρ = (K + Real.sqrt K) / ε := by
      dsimp [ρ]
      ring
    have hB : glcpFreeBlockBound (glcpSumCapBlock A') (glcpSumCapBlock B') (glcpSumCapFreeBlock C')
        (glcpSumCapRhs (-q) R) R := glcpSumCap_freeBlockBound A' B' C' (-q) R
    obtain ⟨k, hk, hfeas, hstop, _⟩ := theorem_9_23 hstart hB hε hε₁ hparam
    have hR : 1 ≤ R := by dsimp [R, EncodedLinearProgram.phaseICap]; linarith [show
      (0 : ℝ) ≤ (2 : ℝ) ^ D.sumCapExponent by positivity]
    have hRlog : Real.log R ≤ (L : ℝ) := by
      have hr : R ≤ (2 : ℝ) ^ L := by
        dsimp [L, R, EncodedLinearProgram.phaseICap]
        rw [pow_succ]
        linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ D.sumCapExponent from one_le_pow₀ (by norm_num)]
      have hh := Real.log_le_log (zero_lt_one.trans_le hR) hr
      rw [Real.log_pow] at hh
      have h2 : Real.log (2 : ℝ) ≤ 1 := by
        have hh₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith only [hh₂]
      exact hh.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h2)
    have hbudget := glcpPotentialIterationBound_le_of_encodedCappedStart a henc
      ((glcpPotentialCoordinates_pos_iff _).2 hstart.2) hR hε hε₁
      (encodedLcpPhaseIFace_card_le p) hsize hRlog
    have hkr : (k : ℝ) ≤ glcpPotentialIterationBound z ρ R ε := by exact_mod_cast hk
    have hbudget' : (k : ℝ) ≤ 2 + 4 * V ^ 2 * (1 / ε) +
        4 * V * (V * (N + 2 * S) + S + N * L) := hkr.trans hbudget
    let rz := glcpSumCapDrop (run k)
    have hrz : rz ∈ glcpFeasible A' B' C' (-q) :=
      (glcpSumCap_feasible_iff A' B' C' (-q) R _).mp hfeas.1 |>.1
    refine ⟨glcpPhaseIFaceRecover p rz, (glcpPhaseIFace_feasible_iff p M (-1) C (-q) _).1 hrz,
      k, hbudget', ?_⟩
    rcases hstop with hgap | hcert
    · exact Or.inl ((glcpPhaseIFace_objective p rz).symm ▸ hgap)
    · obtain ⟨π, hπ⟩ := glcpSumCap_drop_approxKKT hdom hcert.2.2.2.2
      exact Or.inr (glcpPhaseIFace_recover_approxKKT hp hmax hπ)

end Ye
