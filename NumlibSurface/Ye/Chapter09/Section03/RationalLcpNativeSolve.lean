import NumlibSurface.Ye.Chapter09.Section03.RationalLcpFaceLayout
import NumlibSurface.Ye.Chapter09.Section03.RationalLcpLinearizedDual

/-! # Executable rounded LCP with Phase I and original rational recovery -/

open Matrix

namespace Ye

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

local notation "Start" => ((n ⊕ n) ⊕ Unit) → BinaryRational
local notation "OrigRow" => (n ⊕ Unit) ⊕ ((n ⊕ n) ⊕ Unit)
local notation "CapRow" => ((n ⊕ Unit) ⊕ Unit) ⊕ (((n ⊕ n) ⊕ Unit) ⊕ Unit)
local notation "Pair" a => GlcpPhaseIPaired (encodedLcpPhaseIPoint a)
local notation "Free" a => GlcpPhaseIFree (encodedLcpPhaseIPoint a)

private def encodeRational (x : ℚ) : BinaryRational := ⟨x.num, x.den, x.den_pos⟩

@[simp] private theorem encodeRational_value (x : ℚ) : (encodeRational x).value = (x : ℝ) := by
  change (x.num : ℝ) / x.den = (x : ℝ)
  rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]

private def encodedLcpCap (M : n → n → BinaryRational) (q : n → BinaryRational) : BinaryRational :=
  ⟨((2 ^ (encodedLcpPhaseIProgram M q).sumCapExponent + 1 : ℕ) : ℤ), 1, Nat.one_pos⟩

omit [Nonempty n] in
private theorem encodedLcpCap_value (M : n → n → BinaryRational) (q : n → BinaryRational) :
    (encodedLcpCap M q).value = (encodedLcpPhaseIProgram M q).phaseICap := by
  simp [encodedLcpCap, EncodedLinearProgram.phaseICap, BinaryRational.value]

omit [Nonempty n] in
private theorem encodedLcpCap_one_le (M : n → n → BinaryRational)
    (q : n → BinaryRational) : 1 ≤ (encodedLcpCap M q).value := by
  rw [encodedLcpCap_value]
  unfold EncodedLinearProgram.phaseICap
  linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (encodedLcpPhaseIProgram M q).sumCapExponent]

private def encodedLcpCappedFaceProgram (M : n → n → BinaryRational)
    (q : n → BinaryRational) (a : Start) :
    EncodedLinearProgram (n ⊕ Unit) ((Pair a) ⊕ (Pair a) ⊕ ((Free a) ⊕ Unit)) :=
  encodedGlcpSumCap (encodedLcpPhaseIReducedCoefficients M a)
    (encodedLcpPhaseIProgram M q).b (encodedLcpCap M q)

omit [Fintype n] [Nonempty n] in
private theorem encodedLcpCappedFace_rhs (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) :
    (fun i ↦ ((encodedLcpPhaseIProgram M₀ q₀).b i).value) = -(fun i ↦ (q₀ i).value) := by
  exact (encodedLcpPhaseIProgram_eq M₀ q₀).2

private theorem encodedLcpNativeFaceStart (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    {u : (n ⊕ n) ⊕ Unit → ℚ}
    (hu : encodedRationalLcpPhaseI M₀ q₀ rowsCap hrowsCap rows hrows = some (.inl u)) :
    let a : Start := encodeRational ∘ u
    letI := encodedLcpPhaseIPairedFintype a
    letI := encodedLcpPhaseIFreeFintype a
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let q := fun i ↦ (q₀ i).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    let p := encodedLcpPhaseIPoint a
    let R := (encodedLcpCap M₀ q₀).value
    let A' := glcpPhaseIPairedMatrix p M
    let B' := glcpPhaseIPairedMatrix p (-1 : Matrix n n ℝ)
    let C' := glcpPhaseIFreeMatrix p M (-1) C
    p ∈ glcpFeasible M (-1) C (-q) ∧
    (∀ i, glcpPotentialCoordinates p i = 0 →
      ∀ w ∈ glcpFeasible M (-1) C (-q), glcpPotentialCoordinates w i = 0) ∧
    glcpSumCapDominates A' B' C' (-q) R ∧
    glcpInteriorStart (glcpSumCapBlock A') (glcpSumCapBlock B') (glcpSumCapFreeBlock C')
      (glcpSumCapRhs (-q) R) (glcpEncodedPoint (encodedLcpFaceStartCoordinates a)) := by
  intro a M q C p R A' B' C'
  let _ := encodedLcpPhaseIPairedFintype a
  let _ := encodedLcpPhaseIFreeFintype a
  obtain ⟨hp, hmax, hdom, hstart, _⟩ :=
    encodedRationalLcpPhaseI_faceStart M₀ q₀ rowsCap hrowsCap rows hrows hu
  obtain ⟨ans, hans, hraw⟩ := encodedRationalLcpPhaseI_correct M₀ q₀ rowsCap hrowsCap rows hrows
  rw [hu] at hans
  cases hans
  have hSum : glcpSumCapTotal (glcpPhaseIFaceRestrict p p) = glcpSumCapTotal p := by
    convert glcpSumCapTotal_phaseIFaceRestrict_eq hp hp hmax using 2 <;> rfl
  have hMass : glcpSumCapTotal (glcpPhaseIFaceRestrict p p) + (a (.inr ())).value = R := by
    rw [hSum]
    rw [show R = _ from encodedLcpCap_value M₀ q₀]
    simpa [p, a, encodedLcpPhaseIPoint, lcpPotentialPoint, glcpSumCapTotal] using hraw.2.2.1
  have hs := encodedLcpFaceStartCoordinates_decode a R hMass
  rw [hs]
  refine ⟨hp, hmax, ?_, ?_⟩
  · change glcpSumCapDominates A' B' C' (-q) (encodedLcpCap M₀ q₀).value
    rw [encodedLcpCap_value]
    convert hdom using 2 <;> rfl
  · change glcpInteriorStart (glcpSumCapBlock A') (glcpSumCapBlock B') (glcpSumCapFreeBlock C')
      (glcpSumCapRhs (-q) (encodedLcpCap M₀ q₀).value)
      (glcpSumCapLift (encodedLcpCap M₀ q₀).value (glcpPhaseIFaceRestrict p p))
    rw [encodedLcpCap_value]
    convert hstart using 2 <;> rfl

private theorem encodedLcpCappedFaceCompatible (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    {u : (n ⊕ n) ⊕ Unit → ℚ}
    (hu : encodedRationalLcpPhaseI M₀ q₀ rowsCap hrowsCap rows hrows = some (.inl u)) :
    let a : Start := encodeRational ∘ u
    letI := encodedLcpPhaseIPairedFintype a
    letI := encodedLcpPhaseIFreeFintype a
    letI := encodedLcpPhaseIFreeDecidableEq a
    let D := encodedLcpCappedFaceProgram M₀ q₀ a
    ∃ x, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ x =
      D.toIntegerLinearProgram.toLinearProgram.b := by
  intro a D
  let _ := encodedLcpPhaseIPairedFintype a
  let _ := encodedLcpPhaseIFreeFintype a
  let _ := encodedLcpPhaseIFreeDecidableEq a
  let p := encodedLcpPhaseIPoint a
  let w := glcpEncodedPoint (encodedLcpFaceStartCoordinates a)
  let M := Matrix.of fun i j ↦ (M₀ i j).value
  let C : Matrix n PEmpty.{1} ℝ := 0
  let A' := glcpPhaseIPairedMatrix p M
  let B' := glcpPhaseIPairedMatrix p (-1 : Matrix n n ℝ)
  let C' := glcpPhaseIFreeMatrix p M (-1) C
  have ha : ∀ i j, (encodedLcpPhaseIReducedCoefficients M₀ a (i, j)).value =
      glcpPotentialConstraint A' B' C' i j := by
    rw [encodedLcpPhaseIReducedCoefficients_eq]
    exact encodedLcpReducedCoefficients_value M₀ p
  have hA := encodedGlcpSumCap_A _ (encodedLcpPhaseIProgram M₀ q₀).b
    (encodedLcpCap M₀ q₀) ha
  have hB := encodedGlcpSumCap_b (encodedLcpPhaseIReducedCoefficients M₀ a)
    (encodedLcpPhaseIProgram M₀ q₀).b (encodedLcpCap M₀ q₀)
  have hf := (encodedLcpNativeFaceStart M₀ q₀ rowsCap hrowsCap rows hrows hu).2.2.2.1
  refine ⟨glcpPotentialCoordinates w, ?_⟩
  rw [D.toIntegerLinearProgram_A, D.toIntegerLinearProgram_b, smul_mulVec]
  congr 1
  change (encodedGlcpSumCap (encodedLcpPhaseIReducedCoefficients M₀ a)
    (encodedLcpPhaseIProgram M₀ q₀).b (encodedLcpCap M₀ q₀)).toLinearProgram.A *ᵥ
      glcpPotentialCoordinates w = _
  rw [hA, show D.toLinearProgram.b = _ from hB, encodedLcpCappedFace_rhs]
  exact (glcpPhaseIProgram_feasible_iff.2 hf).1

private def encodedLcpRoundedFacePoint (M : n → n → BinaryRational) (q : n → BinaryRational)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) (u : (n ⊕ n) ⊕ Unit → ℚ)
    (hu : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = some (.inl u)) :
    let a : Start := encodeRational ∘ u
    (Pair a) ⊕ (Pair a) ⊕ ((Free a) ⊕ Unit) → BinaryRational :=
  let a : Start := encodeRational ∘ u
  letI := encodedLcpPhaseIPairedFintype a
  letI := encodedLcpPhaseIFreeFintype a
  letI := encodedLcpPhaseIFreeDecidableEq a
  glcpNativeCappedSolve (encodedLcpCappedFaceProgram M q a) (encodedLcpFaceRowOrder rows)
    (mem_encodedLcpFaceRowOrder rows hrows) (encodedLcpFaceColumnOrder a rows)
    (encodedLcpCappedFaceCompatible M q rowsCap hrowsCap rows hrows hu)
    (encodedLcpFaceStartCoordinates a) (encodedLcpCap M q) ε hε

private def encodedLcpNativeGap (w : n ⊕ n → BinaryRational) : ℚ :=
  ∑ i, (w (.inl i)).toRat * (w (.inr i)).toRat

omit [DecidableEq n] [Nonempty n] in
private theorem encodedLcpNativeGap_value (w : n ⊕ n → BinaryRational) :
    (encodedLcpNativeGap w : ℝ) =
      glcpObjective (lcpPotentialPoint
        ((fun i ↦ (w (.inl i)).value), fun i ↦ (w (.inr i)).value)) := by
  simp [encodedLcpNativeGap, glcpObjective, lcpPotentialPoint, dotProduct, Rat.cast_mul,
    BinaryRational.toRat_cast]

private theorem encodedLcpRoundedFacePoint_correct
    (M₀ : n → n → BinaryRational) (q₀ : n → BinaryRational)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1)
    (u : (n ⊕ n) ⊕ Unit → ℚ)
    (hu : encodedRationalLcpPhaseI M₀ q₀ rowsCap hrowsCap rows hrows = some (.inl u))
    (hpair : Nonempty (Pair (encodeRational ∘ u))) :
    let a : Start := encodeRational ∘ u
    let w := encodedLcpRoundedFacePoint M₀ q₀ rowsCap hrowsCap rows hrows ε hε u hu
    let out := encodedLcpFaceRecover a w
    let p := lcpPotentialPoint ((fun i ↦ (out (.inl i)).value), fun i ↦ (out (.inr i)).value)
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let q := fun i ↦ (q₀ i).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    p ∈ glcpFeasible M (-1) C (-q) ∧
      (glcpObjective p < ε.value ∨ ∃ π, IsApproxGlcpKKTPoint M (-1) C (-q) p π ε.value) := by
  intro a w out p M q C
  let _ := encodedLcpPhaseIPairedFintype a
  let _ := encodedLcpPhaseIFreeFintype a
  let _ := encodedLcpPhaseIFreeDecidableEq a
  let _ : Nonempty (Pair a) := hpair
  let p₀ := encodedLcpPhaseIPoint a
  let A' := glcpPhaseIPairedMatrix p₀ M
  let B' := glcpPhaseIPairedMatrix p₀ (-1 : Matrix n n ℝ)
  let C' := glcpPhaseIFreeMatrix p₀ M (-1) C
  let R := encodedLcpCap M₀ q₀
  let b := (encodedLcpPhaseIProgram M₀ q₀).b
  let G := encodedLcpPhaseIReducedCoefficients M₀ a
  have hG : ∀ i j, (G (i, j)).value = glcpPotentialConstraint A' B' C' i j := by
    change ∀ i j, (encodedLcpPhaseIReducedCoefficients M₀ a (i, j)).value = _
    rw [encodedLcpPhaseIReducedCoefficients_eq]
    exact encodedLcpReducedCoefficients_value M₀ p₀
  have hb : (fun i ↦ (b i).value) = -q := encodedLcpCappedFace_rhs M₀ q₀
  obtain ⟨hp₀, hmax, hdom, hstart⟩ := encodedLcpNativeFaceStart M₀ q₀ rowsCap hrowsCap rows hrows hu
  have hstart' : glcpInteriorStart (glcpSumCapBlock A') (glcpSumCapBlock B')
      (glcpSumCapFreeBlock C') (glcpSumCapRhs (fun i ↦ (b i).value) R.value)
      (glcpEncodedPoint (encodedLcpFaceStartCoordinates a)) := by
    rw [hb]
    exact hstart
  have hRun := glcpNativeCappedSolve_correct G b R hG (encodedLcpFaceRowOrder rows)
    (mem_encodedLcpFaceRowOrder rows hrows) (encodedLcpFaceColumnOrder a rows)
    (encodedLcpFaceStartCoordinates a) hstart' (encodedLcpCap_one_le M₀ q₀) ε hε hε₁
    (encodedLcpCappedFaceCompatible M₀ q₀ rowsCap hrowsCap rows hrows hu)
  change glcpInteriorStart _ _ _ _ (glcpEncodedPoint w) ∧ _ at hRun
  rw [hb] at hRun
  let z := glcpSumCapDrop (glcpEncodedPoint w)
  have he : p = glcpPhaseIFaceRecover p₀ z := encodedLcpFaceRecover_decode a w
  have hz : z ∈ glcpFeasible A' B' C' (-q) :=
    ((glcpSumCap_feasible_iff A' B' C' (-q) R.value _).mp hRun.1.1).1
  have hFeas := (glcpPhaseIFace_feasible_iff p₀ M (-1) C (-q) z).1
    (by convert hz using 2)
  refine ⟨he.symm ▸ hFeas, ?_⟩
  rcases hRun.2 with hg | ⟨π, hπ⟩
  · left
    rw [he, glcpPhaseIFace_objective]
    have hg' : glcpObjective z < ε.value := hg
    convert hg' using 1
    exact congrArg (fun f : Fintype (Pair a) ↦ @glcpObjective (Pair a) (Free a) f z)
      (Subsingleton.elim _ _)
  · right
    obtain ⟨π', hπ'⟩ := glcpSumCap_drop_approxKKT hdom hπ
    rw [he]
    exact glcpPhaseIFace_recover_approxKKT (u := z) hp₀ hmax
      (by
        convert hπ' using 2
        rfl)

/-- The native routine returns primal and slack encodings with an optional
original multiplier, or a normalized rational separating witness. -/
abbrev EncodedLcpNativeAnswer (n : Type*) :=
  ((n ⊕ n → BinaryRational) × Option (n → ℚ)) ⊕ (n → ℚ)

private def encodedLcpNativeRunFromPhase (M : n → n → BinaryRational) (q : n → BinaryRational)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value)
    (ans : Option (((n ⊕ n) ⊕ Unit → ℚ) ⊕ (n → ℚ)))
    (hphase : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = ans) :
    Option (EncodedLcpNativeAnswer n) :=
  match ans, hphase with
  | none, _ => none
  | some (.inr y), _ => some (.inr y)
  | some (.inl u), hu =>
    let a : Start := encodeRational ∘ u
    letI := encodedLcpPhaseIPairedFintype a
    if Fintype.card (Pair a) = 0 then some (.inl (a ∘ Sum.inl, none))
    else
      let w := encodedLcpRoundedFacePoint M q rowsCap hrowsCap rows hrows ε hε u hu
      let out := encodedLcpFaceRecover a w
      if encodedLcpNativeGap out < ε.toRat then some (.inl (out, none))
      else (encodedLcpLinearizedMultiplier M q out rows hrows).map
        (fun π ↦ .inl (out, some π))

/-- Execute Phase I, solve on its capped support face, and recover the
original rational certificate when the absolute gap test fails. -/
def encodedLcpNativeRun (M : n → n → BinaryRational) (q : n → BinaryRational)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) : Option (EncodedLcpNativeAnswer n) :=
  encodedLcpNativeRunFromPhase M q rowsCap hrowsCap rows hrows ε hε
    (encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows) rfl

/-- Verify the exact feasibility, small-gap, KKT, and Farkas alternatives
in the original data's coordinates. -/
def IsEncodedLcpNativeAnswer (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) (ε : ℝ) : EncodedLcpNativeAnswer n → Prop :=
  let M := Matrix.of fun i j ↦ (M₀ i j).value
  let q := fun i ↦ (q₀ i).value
  let C : Matrix n PEmpty.{1} ℝ := 0
  fun ans ↦ match ans with
  | .inr y =>
    let z := fun i ↦ (y i : ℝ)
    (¬ ∃ x s, LinearComplementarityFeasible M q x s) ∧
      0 ≤ z ∧ Mᵀ *ᵥ z ≤ 0 ∧ q ⬝ᵥ z = -1
  | .inl (w, π) =>
    let p := lcpPotentialPoint ((fun i ↦ (w (.inl i)).value), fun i ↦ (w (.inr i)).value)
    p ∈ glcpFeasible M (-1) C (-q) ∧
      match π with
      | none => glcpObjective p < ε
      | some y => IsApproxGlcpKKTPoint M (-1) C (-q) p (fun i ↦ (y i : ℝ)) ε

/-- The complete native rational procedure returns a feasible small-gap
or approximate KKT point, or a normalized rational Farkas certificate. -/
theorem encodedLcpNativeRun_correct (M₀ : n → n → BinaryRational) (q₀ : n → BinaryRational)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1) :
    ∃ ans, encodedLcpNativeRun M₀ q₀ rowsCap hrowsCap rows hrows ε hε = some ans ∧
      IsEncodedLcpNativeAnswer M₀ q₀ ε.value ans := by
  obtain ⟨ans, hret, hcert⟩ := encodedRationalLcpPhaseI_correct M₀ q₀ rowsCap hrowsCap rows hrows
  have heval {value} (hv : encodedRationalLcpPhaseI M₀ q₀ rowsCap hrowsCap rows hrows = value) :
      encodedLcpNativeRun M₀ q₀ rowsCap hrowsCap rows hrows ε hε =
        encodedLcpNativeRunFromPhase M₀ q₀ rowsCap hrowsCap rows hrows ε hε value hv := by
    cases hv
    rfl
  cases ans with
  | inr y =>
    refine ⟨.inr y, ?_, hcert⟩
    rw [heval hret]
    rfl
  | inl u =>
    let a : Start := encodeRational ∘ u
    let _ := encodedLcpPhaseIPairedFintype a
    let _ := encodedLcpPhaseIFreeFintype a
    let p₀ := encodedLcpPhaseIPoint a
    by_cases hzero : Fintype.card (Pair a) = 0
    · let _ : IsEmpty (Pair a) := Fintype.card_eq_zero_iff.mp hzero
      obtain ⟨hp, hmax, _, _⟩ :=
        encodedLcpNativeFaceStart M₀ q₀ rowsCap hrowsCap rows hrows hret
      have he : glcpPhaseIFaceRecover p₀ (glcpPhaseIFaceRestrict p₀ p₀) = p₀ :=
        glcpPhaseIFaceRecover_restrict hp hmax hp
      have hg := glcpPhaseIFace_objective p₀ (glcpPhaseIFaceRestrict p₀ p₀)
      rw [he] at hg
      have hgap : glcpObjective p₀ = 0 := by
        rw [hg]
        simp [glcpObjective, dotProduct]
      refine ⟨.inl (a ∘ Sum.inl, none), ?_, ⟨hp, hgap ▸ hε⟩⟩
      rw [heval hret]
      simp [encodedLcpNativeRunFromPhase, a]
    · have hpair : Nonempty (Pair a) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hzero)
      let w := encodedLcpRoundedFacePoint M₀ q₀ rowsCap hrowsCap rows hrows ε hε u hret
      let out := encodedLcpFaceRecover a w
      let p := lcpPotentialPoint ((fun i ↦ (out (.inl i)).value), fun i ↦ (out (.inr i)).value)
      obtain ⟨hp, hstop⟩ := encodedLcpRoundedFacePoint_correct M₀ q₀ rowsCap hrowsCap rows hrows
        ε hε hε₁ u hret hpair
      by_cases hg : encodedLcpNativeGap out < ε.toRat
      · have hg' : glcpObjective p < ε.value := by
          rw [← encodedLcpNativeGap_value out, ← BinaryRational.toRat_cast]
          exact Rat.cast_lt.mpr hg
        refine ⟨.inl (out, none), ?_, ⟨hp, hg'⟩⟩
        rw [heval hret]
        simp [encodedLcpNativeRunFromPhase, a, w, out, hzero, hg]
      · have hge : ε.value ≤ glcpObjective p := by
          rw [← encodedLcpNativeGap_value out, ← BinaryRational.toRat_cast]
          exact Rat.cast_le.mpr (le_of_not_gt hg)
        have hΔ := hε.trans_le hge
        have hlin := (exists_isApproxGlcpKKTPoint_iff_linearized hp hΔ).1
          (hstop.resolve_left (not_lt_of_ge hge))
        obtain ⟨π, hπ, hπcert, _⟩ := encodedLcpLinearizedMultiplier_correct M₀ q₀ out rows hrows
          ε.value hp hΔ hlin
        refine ⟨.inl (out, some π), ?_, ⟨hp, hπcert⟩⟩
        rw [heval hret]
        simp [encodedLcpNativeRunFromPhase, a, w, out, hzero, hg, hπ]

private def homogeneousRowOrder {m n : Type*} (ys : List m) (xs : List n) :
    List ((m ⊕ Unit) ⊕ (n ⊕ Unit)) :=
  ys.map (fun i ↦ .inl (.inl i)) ++ [.inl (.inr ())] ++
    xs.map (fun i ↦ .inr (.inl i)) ++ [.inr (.inr ())]

private theorem mem_homogeneousRowOrder {m n : Type*} (ys : List m) (xs : List n)
    (hy : ∀ i, i ∈ ys) (hx : ∀ i, i ∈ xs) (i : (m ⊕ Unit) ⊕ (n ⊕ Unit)) :
    i ∈ homogeneousRowOrder ys xs := by
  rcases i with ((i | ⟨⟩) | (i | ⟨⟩)) <;> simp [homogeneousRowOrder, hx, hy]

private def phaseILcpColumnOrder (N : ℕ) : List (Fin N ⊕ Fin N) :=
  (List.finRange N).map Sum.inl ++ (List.finRange N).map Sum.inr

private theorem mem_phaseILcpColumnOrder (N : ℕ) (i : Fin N ⊕ Fin N) :
    i ∈ phaseILcpColumnOrder N := by
  cases i <;> simp [phaseILcpColumnOrder]

/-- Canonical Phase I row orders for a problem encoded in dense ordinal arrays. -/
def encodedLcpCanonicalRowOrders (N : ℕ) :
    List (((Fin N ⊕ Unit) ⊕ Unit) ⊕ (((Fin N ⊕ Fin N) ⊕ Unit) ⊕ Unit)) ×
      List ((Fin N ⊕ Unit) ⊕ ((Fin N ⊕ Fin N) ⊕ Unit)) :=
  (homogeneousRowOrder ((List.finRange N).map Sum.inl ++ [.inr ()])
      ((phaseILcpColumnOrder N).map Sum.inl ++ [.inr ()]),
    homogeneousRowOrder (List.finRange N) (phaseILcpColumnOrder N))

/-- Both canonical row orders cover their corresponding homogeneous systems. -/
theorem encodedLcpCanonicalRowOrders_mem (N : ℕ) :
    (∀ i, i ∈ (encodedLcpCanonicalRowOrders N).1) ∧
      ∀ i, i ∈ (encodedLcpCanonicalRowOrders N).2 := by
  constructor
  · apply mem_homogeneousRowOrder
    · rintro (i | ⟨⟩) <;> simp
    · rintro (i | ⟨⟩) <;> simp [mem_phaseILcpColumnOrder]
  · exact mem_homogeneousRowOrder _ _ (fun _ ↦ by simp) (mem_phaseILcpColumnOrder N)

/-- The canonical enumeration lengths are linear in the dense problem dimension. -/
theorem encodedLcpCanonicalRowOrders_lengths (N : ℕ) :
    (encodedLcpCanonicalRowOrders N).1.length = 3 * N + 4 ∧
      (encodedLcpCanonicalRowOrders N).2.length = 3 * N + 2 := by
  unfold encodedLcpCanonicalRowOrders homogeneousRowOrder phaseILcpColumnOrder
  simp
  omega

/-- The complete native rational procedure on dense ordinal arrays. -/
def encodedLcpNativeFinSolve {N : ℕ} (hN : 0 < N) (M : Fin N → Fin N → BinaryRational)
    (q : Fin N → BinaryRational) (ε : BinaryRational) (hε : 0 < ε.value) :
    Option (EncodedLcpNativeAnswer (Fin N)) :=
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let rows := encodedLcpCanonicalRowOrders N
  let hrows := encodedLcpCanonicalRowOrders_mem N
  encodedLcpNativeRun M q rows.1 hrows.1 rows.2 hrows.2 ε hε

/-- The ordinal-array entry point returns a verified original rational answer. -/
theorem encodedLcpNativeFinSolve_correct {N : ℕ} (hN : 0 < N)
    (M : Fin N → Fin N → BinaryRational) (q : Fin N → BinaryRational)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1) :
    ∃ ans, encodedLcpNativeFinSolve hN M q ε hε = some ans ∧
      IsEncodedLcpNativeAnswer M q ε.value ans := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let rows := encodedLcpCanonicalRowOrders N
  let hrows := encodedLcpCanonicalRowOrders_mem N
  exact encodedLcpNativeRun_correct M q rows.1 hrows.1 rows.2 hrows.2 ε hε hε₁

end Ye
