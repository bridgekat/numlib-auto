import NumlibSurface.Ye.Chapter09.Section03.RationalLcpPhaseI
import NumlibSurface.Ye.Chapter09.Section03.GlcpNativeCappedRun

/-! # Exact rational index layout of a maximum-support LCP face -/

open Matrix

namespace Ye

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Start" => ((n ⊕ n) ⊕ Unit) → BinaryRational
local notation "OrigRow" => (n ⊕ Unit) ⊕ ((n ⊕ n) ⊕ Unit)

/-- The GLCP point whose support determines the reduced capped system. -/
noncomputable def encodedLcpPhaseIPoint (a : Start) : GlcpPotentialPoint n PEmpty.{1} :=
  lcpPotentialPoint ((fun i ↦ (a (Sum.inl (Sum.inl i))).value),
    fun i ↦ (a (Sum.inl (Sum.inr i))).value)

private def encodedPositive (a : BinaryRational) : Decidable (0 < a.value) :=
  decidable_of_iff (0 < a.toRat) (by rw [← a.toRat_cast]; exact Rat.cast_pos.symm)

private def encodedLcpPrimalPositive (a : Start) (i : n) :
    Decidable (0 < (encodedLcpPhaseIPoint a).1 i) :=
  encodedPositive (a (Sum.inl (Sum.inl i)))

private def encodedLcpSlackPositive (a : Start) (i : n) :
    Decidable (0 < (encodedLcpPhaseIPoint a).2.1 i) :=
  encodedPositive (a (Sum.inl (Sum.inr i)))

@[instance_reducible]
private def encodedLcpPairPred (a : Start) : DecidablePred
    (fun i : n ↦ 0 < (encodedLcpPhaseIPoint a).1 i ∧ 0 < (encodedLcpPhaseIPoint a).2.1 i) :=
  fun i ↦
    letI := encodedLcpPrimalPositive a i
    letI := encodedLcpSlackPositive a i
    inferInstance

@[instance_reducible]
private def encodedLcpPrimalOnlyPred (a : Start) : DecidablePred
    (fun i : n ↦ 0 < (encodedLcpPhaseIPoint a).1 i ∧ ¬ 0 < (encodedLcpPhaseIPoint a).2.1 i) :=
  fun i ↦
    letI := encodedLcpPrimalPositive a i
    letI := encodedLcpSlackPositive a i
    inferInstance

@[instance_reducible]
private def encodedLcpSlackOnlyPred (a : Start) : DecidablePred
    (fun i : n ↦ ¬ 0 < (encodedLcpPhaseIPoint a).1 i ∧ 0 < (encodedLcpPhaseIPoint a).2.1 i) :=
  fun i ↦
    letI := encodedLcpPrimalPositive a i
    letI := encodedLcpSlackPositive a i
    inferInstance

/-- The retained paired rows can be enumerated using rational comparisons. -/
@[instance_reducible]
def encodedLcpPhaseIPairedFintype (a : Start) :
    Fintype (GlcpPhaseIPaired (encodedLcpPhaseIPoint a)) :=
  letI := encodedLcpPairPred a
  Subtype.fintype _

@[instance_reducible]
private def encodedLcpPhaseIPrimalOnlyFintype (a : Start) :
    Fintype (GlcpPhaseIPrimalOnly (encodedLcpPhaseIPoint a)) :=
  letI := encodedLcpPrimalOnlyPred a
  Subtype.fintype _

@[instance_reducible]
private def encodedLcpPhaseISlackOnlyFintype (a : Start) :
    Fintype (GlcpPhaseISlackOnly (encodedLcpPhaseIPoint a)) :=
  letI := encodedLcpSlackOnlyPred a
  Subtype.fintype _

@[instance_reducible]
private def encodedLcpPhaseIExtraFintype (a : Start) :
    Fintype (GlcpPhaseIRetainedFree (encodedLcpPhaseIPoint a)) :=
  letI : DecidablePred (fun i : PEmpty.{1} ↦ 0 < (encodedLcpPhaseIPoint a).2.2 i) :=
    fun i ↦ PEmpty.elim i
  Subtype.fintype _

/-- The promoted and free coordinates have a computable finite enumeration. -/
@[instance_reducible]
def encodedLcpPhaseIFreeFintype (a : Start) : Fintype (GlcpPhaseIFree (encodedLcpPhaseIPoint a)) :=
  letI := encodedLcpPhaseIPrimalOnlyFintype a
  letI := encodedLcpPhaseISlackOnlyFintype a
  letI := encodedLcpPhaseIExtraFintype a
  inferInstance

/-- Equality of promoted indices uses their original indices, and the
original LCP contributes no free coordinates. -/
@[instance_reducible]
def encodedLcpPhaseIFreeDecidableEq (a : Start) :
    DecidableEq (GlcpPhaseIFree (encodedLcpPhaseIPoint a)) :=
  letI : DecidableEq (GlcpPhaseIRetainedFree (encodedLcpPhaseIPoint a)) :=
    fun i _ ↦ PEmpty.elim i.val
  inferInstance

/-- The native reduced coefficients use the same original columns as the
strictly feasible face. -/
def encodedLcpPhaseIReducedCoefficients (M : n → n → BinaryRational) (a : Start) :
    n × (GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕
      GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕
      GlcpPhaseIFree (encodedLcpPhaseIPoint a)) → BinaryRational
  | (i, .inl j) => M i j.val
  | (i, .inr (.inl j)) => ⟨if i = j.val then -1 else 0, 1, Nat.one_pos⟩
  | (i, .inr (.inr (.inl j))) => M i j.val
  | (i, .inr (.inr (.inr (.inl j)))) => ⟨if i = j.val then -1 else 0, 1, Nat.one_pos⟩
  | (_, .inr (.inr (.inr (.inr j)))) => PEmpty.elim j.val

omit [Fintype n] in
/-- The native coefficients agree pointwise with the mathematical reduction. -/
theorem encodedLcpPhaseIReducedCoefficients_eq (M : n → n → BinaryRational) (a : Start) :
    encodedLcpPhaseIReducedCoefficients M a =
      encodedLcpReducedCoefficients M (encodedLcpPhaseIPoint a) := by
  funext ij
  rcases ij with ⟨i, j | j | (j | j | j)⟩
  all_goals rfl

private def encodedLcpFaceStartIndex (a : Start) :
    GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕ GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕
      (GlcpPhaseIFree (encodedLcpPhaseIPoint a) ⊕ Unit) → (n ⊕ n) ⊕ Unit
  | .inl i => .inl (.inl i.val)
  | .inr (.inl i) => .inl (.inr i.val)
  | .inr (.inr (.inl (.inl i))) => .inl (.inl i.val)
  | .inr (.inr (.inl (.inr (.inl i)))) => .inl (.inr i.val)
  | .inr (.inr (.inl (.inr (.inr i)))) => PEmpty.elim i.val
  | .inr (.inr (.inr _)) => .inr ()

/-- Restrict the computed capped start by selecting the surviving coordinates. -/
def encodedLcpFaceStartCoordinates (a : Start) :
    GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕ GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕
      (GlcpPhaseIFree (encodedLcpPhaseIPoint a) ⊕ Unit) → BinaryRational :=
  a ∘ encodedLcpFaceStartIndex a

private def encodedLcpOriginalIndices (rows : List OrigRow) : List n :=
  rows.filterMap fun j ↦ match j with
    | .inl (.inl i) => some i
    | _ => none

omit [Fintype n] [DecidableEq n] in
private theorem mem_encodedLcpOriginalIndices (rows : List OrigRow)
    (hrows : ∀ i : OrigRow, i ∈ rows) (i : n) : i ∈ encodedLcpOriginalIndices rows :=
  List.mem_filterMap.mpr ⟨.inl (.inl i), hrows (.inl (.inl i)), rfl⟩

/-- The original rows followed by the additional cap equation. -/
def encodedLcpFaceRowOrder (rows : List OrigRow) : List (n ⊕ Unit) :=
  (encodedLcpOriginalIndices rows).map Sum.inl ++ [.inr ()]

omit [Fintype n] [DecidableEq n] in
/-- The capped row order covers every original row and the cap. -/
theorem mem_encodedLcpFaceRowOrder (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (i : n ⊕ Unit) : i ∈ encodedLcpFaceRowOrder rows := by
  rcases i with i | ⟨⟩ <;> simp [encodedLcpFaceRowOrder, mem_encodedLcpOriginalIndices rows hrows]

private def listedSubtypeIndices {P : n → Prop} [DecidablePred P] (xs : List n) :
    List {i // P i} :=
  xs.filterMap fun i ↦ if h : P i then some ⟨i, h⟩ else none

omit [Fintype n] [DecidableEq n] in
private theorem mem_listedSubtypeIndices {P : n → Prop} [DecidablePred P] (xs : List n)
    (hx : ∀ i, i ∈ xs) (i : {i // P i}) : i ∈ listedSubtypeIndices xs :=
  List.mem_filterMap.mpr ⟨i.val, hx i.val, by simp [i.property]⟩

/-- The column order evaluates each retained signed column and the cap slack. -/
def encodedLcpFaceColumnOrder (a : Start) (rows : List OrigRow) :
    List (GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕
      GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕
      (GlcpPhaseIFree (encodedLcpPhaseIPoint a) ⊕ Unit)) :=
  letI := encodedLcpPairPred a
  letI := encodedLcpPrimalOnlyPred a
  letI := encodedLcpSlackOnlyPred a
  let xs := encodedLcpOriginalIndices rows
  let pp : List (GlcpPhaseIPaired (encodedLcpPhaseIPoint a)) := listedSubtypeIndices xs
  let pu : List (GlcpPhaseIPrimalOnly (encodedLcpPhaseIPoint a)) := listedSubtypeIndices xs
  let su : List (GlcpPhaseISlackOnly (encodedLcpPhaseIPoint a)) := listedSubtypeIndices xs
  pp.map Sum.inl ++ pp.map (fun i ↦ .inr (.inl i)) ++
    pu.map (fun i ↦ .inr (.inr (.inl (.inl i)))) ++
    su.map (fun i ↦ .inr (.inr (.inl (.inr (.inl i))))) ++ [.inr (.inr (.inr ()))]

omit [Fintype n] [DecidableEq n] in
/-- The native column enumeration is exhaustive. -/
theorem mem_encodedLcpFaceColumnOrder (a : Start) (rows : List OrigRow)
    (hrows : ∀ i : OrigRow, i ∈ rows)
    (i : GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕ GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕
      (GlcpPhaseIFree (encodedLcpPhaseIPoint a) ⊕ Unit)) :
    i ∈ encodedLcpFaceColumnOrder a rows := by
  rcases i with i | i | ( (i | i | i) | ⟨⟩)
  all_goals first
    | exact PEmpty.elim i.val
    | simp [encodedLcpFaceColumnOrder,
        mem_listedSubtypeIndices _ (mem_encodedLcpOriginalIndices rows hrows)]

/-- Restore the original primal and slack coordinates from the native
capped face, placing exact zeros at removed coordinates. -/
def encodedLcpFaceRecover (a : Start)
    (w : GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕ GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕
      (GlcpPhaseIFree (encodedLcpPhaseIPoint a) ⊕ Unit) → BinaryRational) :
    n ⊕ n → BinaryRational :=
  letI (i : n) : Decidable (0 < (encodedLcpPhaseIPoint a).1 i) := encodedLcpPrimalPositive a i
  letI (i : n) : Decidable (0 < (encodedLcpPhaseIPoint a).2.1 i) := encodedLcpSlackPositive a i
  let zero : BinaryRational := ⟨0, 1, Nat.one_pos⟩
  fun j ↦ match j with
    | .inl i =>
      if hx : 0 < (encodedLcpPhaseIPoint a).1 i then
        if hs : 0 < (encodedLcpPhaseIPoint a).2.1 i then
          w (.inl ⟨i, hx, hs⟩)
        else w (.inr (.inr (.inl (.inl ⟨i, hx, hs⟩))))
      else zero
    | .inr i =>
      if hs : 0 < (encodedLcpPhaseIPoint a).2.1 i then
        if hx : 0 < (encodedLcpPhaseIPoint a).1 i then
          w (.inr (.inl ⟨i, hx, hs⟩))
        else w (.inr (.inr (.inl (.inr (.inl ⟨i, hx, hs⟩)))))
      else zero

omit [Fintype n] [DecidableEq n] in
/-- Decoding the restored rational entries gives mathematical recovery
after dropping the cap slack. -/
theorem encodedLcpFaceRecover_decode (a : Start)
    (w : GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕ GlcpPhaseIPaired (encodedLcpPhaseIPoint a) ⊕
      (GlcpPhaseIFree (encodedLcpPhaseIPoint a) ⊕ Unit) → BinaryRational) :
    lcpPotentialPoint ((fun i ↦ (encodedLcpFaceRecover a w (.inl i)).value),
      fun i ↦ (encodedLcpFaceRecover a w (.inr i)).value) =
      glcpPhaseIFaceRecover (encodedLcpPhaseIPoint a) (glcpSumCapDrop (glcpEncodedPoint w)) := by
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ PEmpty.elim i))
  · rw [glcpPhaseIFaceRecover_primal_eq]
    by_cases hx : 0 < (encodedLcpPhaseIPoint a).1 i <;>
      by_cases hs : 0 < (encodedLcpPhaseIPoint a).2.1 i <;>
      simp [encodedLcpFaceRecover, lcpPotentialPoint, glcpSumCapDrop, glcpEncodedPoint,
        BinaryRational.value, hx, hs]
  · rw [glcpPhaseIFaceRecover_slack_eq]
    by_cases hx : 0 < (encodedLcpPhaseIPoint a).1 i <;>
      by_cases hs : 0 < (encodedLcpPhaseIPoint a).2.1 i <;>
      simp [encodedLcpFaceRecover, lcpPotentialPoint, glcpSumCapDrop, glcpEncodedPoint,
        BinaryRational.value, hx, hs]

omit [DecidableEq n] in
/-- With the cap slack equation, the selected native coordinates decode
to the strict capped start of the retained face. -/
theorem encodedLcpFaceStartCoordinates_decode (a : Start) (R : ℝ) :
    letI := encodedLcpPhaseIPairedFintype a
    letI := encodedLcpPhaseIFreeFintype a
    let p := encodedLcpPhaseIPoint a
    glcpSumCapTotal (glcpPhaseIFaceRestrict p p) + (a (.inr ())).value = R →
    glcpEncodedPoint (encodedLcpFaceStartCoordinates a) =
      glcpSumCapLift R (glcpPhaseIFaceRestrict p p) := by
  intro p hR
  refine Prod.ext rfl (Prod.ext rfl (funext fun j ↦ ?_))
  rcases j with (i | i | i) | i
  · rfl
  · rfl
  · exact PEmpty.elim i.val
  · cases i
    simp only [glcpEncodedPoint, glcpSumCapLift, Sum.elim_inr, encodedLcpFaceStartCoordinates,
      Function.comp_apply, encodedLcpFaceStartIndex]
    linarith only [hR]

end Ye
