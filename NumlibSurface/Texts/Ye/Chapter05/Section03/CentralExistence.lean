/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.CentralUniqueness
import NumlibSurface.Texts.Ye.Chapter05.Section03.StrictComplementarity
import NumlibSurface.Texts.Ye.Chapter02.Section05
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Ye, Section 5.3.2: Existence on the homogeneous central path

Theorem 5.9 of [ye1997interior]. Eliminating the free coordinates of (HSDP) with a basis of the left
null space of their columns gives an ordinary linear program with a strictly positive primal start
and a strictly positive cost. Its central point (Theorem 2.16) gives a central point of (HSDP) at
every $\mu > 0$.

## Main results

* `Ye.exists_homogeneousSelfDualCentralPoint`: a central point exists at every $\mu > 0$.
* Theorem 5.9, `Ye.theorem_5_9`: the central point is unique, and feasible directions satisfy
  $d_x^Td_s + d_\tau d_\kappa = 0$.

## Deviations from the source

* **Theorem 5.9(i)** (correction). Uniqueness assumes independent rows of $A$; no counterexample has
  been formalized. See `Ye.theorem_5_9`.
-/

namespace Ye

open Matrix Set

variable {ι f : Type*} [Fintype ι] [Fintype f]

private abbrev freeColumnAnnihilator (F : Matrix ι f ℝ) :=
  LinearMap.ker (Fᵀ.mulVecLin)

private abbrev freeColumnAnnihilatorIndex (F : Matrix ι f ℝ) :=
  Fin (Module.finrank ℝ (freeColumnAnnihilator F))

private noncomputable def freeColumnAnnihilatorBasis (F : Matrix ι f ℝ) :
    Module.Basis (freeColumnAnnihilatorIndex F) ℝ (freeColumnAnnihilator F) :=
  Module.finBasis ℝ (freeColumnAnnihilator F)

private noncomputable def freeColumnAnnihilatorMatrix (F : Matrix ι f ℝ) :
    Matrix (freeColumnAnnihilatorIndex F) ι ℝ :=
  fun j ↦ (freeColumnAnnihilatorBasis F j).val

omit [Fintype f] in
private theorem freeColumnAnnihilatorMatrix_mul (F : Matrix ι f ℝ) :
    freeColumnAnnihilatorMatrix F * F = 0 := by
  ext j i
  have h := (freeColumnAnnihilatorBasis F j).property
  change Fᵀ *ᵥ (freeColumnAnnihilatorBasis F j).val = 0 at h
  have hi := congrFun h i
  change (Fᵀ i) ⬝ᵥ (freeColumnAnnihilatorBasis F j).val = 0 at hi
  rw [dotProduct_comm] at hi
  exact hi

private theorem freeColumnAnnihilatorMatrix_mulVec_eq_zero_iff
    (F : Matrix ι f ℝ) (w : ι → ℝ) :
    freeColumnAnnihilatorMatrix F *ᵥ w = 0 ↔ ∃ u, F *ᵥ u = w := by
  constructor
  · intro h
    apply (linear_system_iff_theorem_1_8 F w).mpr
    intro y hy
    let L : freeColumnAnnihilator F →ₗ[ℝ] ℝ :=
      (dotProductBilin ℝ ℝ w).comp (freeColumnAnnihilator F).subtype
    have hL : L = (0 : freeColumnAnnihilator F →ₗ[ℝ] ℝ) := by
      apply (freeColumnAnnihilatorBasis F).ext
      intro j
      change w ⬝ᵥ (freeColumnAnnihilatorBasis F j).val = 0
      rw [dotProduct_comm]
      exact congrFun h j
    let y' : freeColumnAnnihilator F := ⟨y, hy⟩
    exact LinearMap.congr_fun hL y'
  · rintro ⟨u, rfl⟩
    rw [mulVec_mulVec, freeColumnAnnihilatorMatrix_mul, zero_mulVec]

omit [Fintype f] in
private theorem freeColumnAnnihilatorMatrix_transpose_mulVec
    (F : Matrix ι f ℝ) (y : freeColumnAnnihilatorIndex F → ℝ) :
    Fᵀ *ᵥ ((freeColumnAnnihilatorMatrix F)ᵀ *ᵥ y) = 0 := by
  rw [mulVec_mulVec, ← transpose_mul, freeColumnAnnihilatorMatrix_mul,
    transpose_zero, zero_mulVec]


variable {k : Type*} [Fintype k]

private theorem mixedSkew_mulVec_split (H : Matrix (f ⊕ k) (f ⊕ k) ℝ)
    (z : f ⊕ k → ℝ) :
    H *ᵥ z = H.submatrix id Sum.inl *ᵥ (z ∘ Sum.inl) +
      H.submatrix id Sum.inr *ᵥ (z ∘ Sum.inr) := by
  have h : fromCols (H.submatrix id Sum.inl) (H.submatrix id Sum.inr) = H := by
    ext i (j | j) <;> rfl
  calc
    _ = fromCols (H.submatrix id Sum.inl) (H.submatrix id Sum.inr) *ᵥ z :=
      congrArg (· *ᵥ z) h.symm
    _ = _ := fromCols_mulVec _ _ _

omit [Fintype f] in
private theorem mixedSkew_slack_embedding [DecidableEq (f ⊕ k)] (s : k → ℝ) :
    ((1 : Matrix (f ⊕ k) (f ⊕ k) ℝ).submatrix id Sum.inr) *ᵥ s =
      Sum.elim (0 : f → ℝ) s := by
  classical
  ext (i | i) <;> simp [Matrix.mulVec, dotProduct, Matrix.submatrix, Matrix.one_apply]

/-- If a mixed skew-symmetric linear program has strictly positive variables
and surpluses in its constrained blocks, it has a central point at every
positive complementarity parameter. -/
theorem exists_mixedSkew_centralPoint {H : Matrix (f ⊕ k) (f ⊕ k) ℝ} (hH : Hᵀ = -H)
    {b z₀ : f ⊕ k → ℝ} {s₀ : k → ℝ} (h₀ : H *ᵥ z₀ = b + Sum.elim (0 : f → ℝ) s₀)
    (hx₀ : ∀ i, 0 < z₀ (Sum.inr i)) (hs₀ : ∀ i, 0 < s₀ i)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ z : f ⊕ k → ℝ, ∃ s : k → ℝ,
      H *ᵥ z = b + Sum.elim (0 : f → ℝ) s ∧
        (∀ i, 0 < z (Sum.inr i)) ∧ (∀ i, 0 < s i) ∧ ∀ i, z (Sum.inr i) * s i = μ := by
  classical
  let F := H.submatrix id Sum.inl
  let J := H.submatrix id Sum.inr
  let E := (1 : Matrix (f ⊕ k) (f ⊕ k) ℝ).submatrix id Sum.inr
  let G := fromCols J (-E)
  let N := freeColumnAnnihilatorMatrix F
  let c : k ⊕ k → ℝ := Sum.elim s₀ (z₀ ∘ Sum.inr)
  let P : LinearProgram (freeColumnAnnihilatorIndex F) (k ⊕ k) := ⟨N * G, N *ᵥ b, c⟩
  have hG (v : k ⊕ k → ℝ) : G *ᵥ v = J *ᵥ (v ∘ Sum.inl) - Sum.elim (0 : f → ℝ) (v ∘ Sum.inr) := by
    unfold G
    rw [fromCols_mulVec, neg_mulVec, ← sub_eq_add_neg]
    exact congrArg (J *ᵥ (v ∘ Sum.inl) - ·) (mixedSkew_slack_embedding (v ∘ Sum.inr))
  have hpr (v : k ⊕ k → ℝ) : P.A *ᵥ v = P.b ↔ ∃ a, F *ᵥ a + G *ᵥ v = b := by
    change (N * G) *ᵥ v = N *ᵥ b ↔ _
    rw [← mulVec_mulVec]
    have he : (N *ᵥ (G *ᵥ v) = N *ᵥ b) ↔ N *ᵥ (b - G *ᵥ v) = 0 := by
      rw [mulVec_sub, sub_eq_zero]
      exact eq_comm
    rw [he, freeColumnAnnihilatorMatrix_mulVec_eq_zero_iff]
    exact exists_congr fun a ↦ eq_sub_iff_add_eq
  let v₀ : k ⊕ k → ℝ := Sum.elim (z₀ ∘ Sum.inr) s₀
  have hPp : P.primalInterior.Nonempty := by
    refine ⟨v₀, P.mem_primalInterior.mpr ⟨(hpr v₀).mpr ⟨z₀ ∘ Sum.inl, ?_⟩, ?_⟩⟩
    · rw [hG]
      change F *ᵥ (z₀ ∘ Sum.inl) + (J *ᵥ (z₀ ∘ Sum.inr) - Sum.elim (0 : f → ℝ) s₀) = b
      rw [← add_sub_assoc, ← mixedSkew_mulVec_split, h₀, add_sub_cancel_right]
    · rintro (i | i)
      · exact hx₀ i
      · exact hs₀ i
  have hPd : P.dualInterior.Nonempty := by
    refine ⟨(0, c), P.mem_dualInterior.mpr ⟨?_, ?_⟩⟩
    · change P.Aᵀ *ᵥ 0 + c = c
      rw [mulVec_zero, zero_add]
    · rintro (i | i)
      · exact hs₀ i
      · exact hx₀ i
  obtain ⟨v, ⟨yP, w⟩, hcen⟩ := exists_isLPCentralPoint hμ hPp hPd
  obtain ⟨hveq, hv⟩ := P.mem_primalInterior.mp hcen.1
  obtain ⟨hweq, hw⟩ := P.mem_dualInterior.mp hcen.2.1
  obtain ⟨a, ha⟩ := (hpr v).mp hveq
  let z : f ⊕ k → ℝ := Sum.elim a (v ∘ Sum.inl)
  let s : k → ℝ := v ∘ Sum.inr
  have hz : H *ᵥ z = b + Sum.elim (0 : f → ℝ) s := by
    rw [mixedSkew_mulVec_split]
    rw [hG, ← add_sub_assoc, sub_eq_iff_eq_add] at ha
    exact ha
  let u := Nᵀ *ᵥ yP
  let y := z₀ + u
  let t : k → ℝ := w ∘ Sum.inl
  have hdual : Gᵀ *ᵥ u + w = c := by
    change (N * G)ᵀ *ᵥ yP + w = c at hweq
    rwa [transpose_mul, ← mulVec_mulVec] at hweq
  have hleft (i : k) : (Hᵀ *ᵥ u) (Sum.inr i) + t i = s₀ i :=
    congrFun hdual (Sum.inl i)
  have hright (i : k) : -u (Sum.inr i) + w (Sum.inr i) = z₀ (Sum.inr i) := by
    have he := congrFun hdual (Sum.inr i)
    change ((-E)ᵀ *ᵥ u) i + w (Sum.inr i) = z₀ (Sum.inr i) at he
    rw [transpose_neg, neg_mulVec, Pi.neg_apply] at he
    change -(((1 : Matrix (f ⊕ k) (f ⊕ k) ℝ)ᵀ *ᵥ u) (Sum.inr i)) +
      w (Sum.inr i) = z₀ (Sum.inr i) at he
    simpa using he
  have hUfree (i : f) : (Hᵀ *ᵥ u) (Sum.inl i) = 0 :=
    congrFun (freeColumnAnnihilatorMatrix_transpose_mulVec F yP) i
  have hu : H *ᵥ u = Sum.elim (0 : f → ℝ) (t - s₀) := by
    rw [← neg_neg H, ← hH, neg_mulVec]
    ext (i | i)
    · change -((Hᵀ *ᵥ u) (Sum.inl i)) = 0
      rw [hUfree, neg_zero]
    · change -((Hᵀ *ᵥ u) (Sum.inr i)) = t i - s₀ i
      linarith only [hleft i]
  have hy : H *ᵥ y = b + Sum.elim (0 : f → ℝ) t := by
    unfold y
    rw [mulVec_add, h₀, hu]
    ext (i | i)
    · simp
    · change b (Sum.inr i) + s₀ i + (t i - s₀ i) = b (Sum.inr i) + t i
      ring
  have hyt (i : k) : y (Sum.inr i) = w (Sum.inr i) := by
    change z₀ (Sum.inr i) + u (Sum.inr i) = w (Sum.inr i)
    linarith only [hright i]
  have hpst (i : k) : z (Sum.inr i) * t i = μ := hcen.2.2.2 (Sum.inl i)
  have hyps (i : k) : y (Sum.inr i) * s i = μ := by
    rw [hyt, mul_comm]
    exact hcen.2.2.2 (Sum.inr i)
  have hzero : ∑ i, (z (Sum.inr i) - y (Sum.inr i)) * (s i - t i) = 0 := by
    let d := z - y
    have he : H *ᵥ d = Sum.elim (0 : f → ℝ) (s - t) := by
      unfold d
      rw [mulVec_sub, hz, hy]
      ext (i | i) <;> simp
    have hh : d ⬝ᵥ (Hᵀ *ᵥ d) = d ⬝ᵥ (H *ᵥ d) := by
      rw [dotProduct_transpose_mulVec, dotProduct_comm]
    rw [hH, neg_mulVec, dotProduct_neg, he] at hh
    have hh' : d ⬝ᵥ Sum.elim (0 : f → ℝ) (s - t) = 0 := by linarith only [hh]
    simpa [d, dotProduct, Fintype.sum_sum_type] using hh'
  have hformula (i : k) :
      (z (Sum.inr i) - y (Sum.inr i)) * (s i - t i) =
        (μ / (s i * t i)) * (s i - t i) ^ 2 := by
    have hs : s i ≠ 0 := (hv (Sum.inr i)).ne'
    have ht : t i ≠ 0 := (hw (Sum.inl i)).ne'
    rw [(eq_div_iff ht).mpr (hpst i), (eq_div_iff hs).mpr (hyps i)]
    field_simp [hs, ht]
  have hterm (i : k) : s i = t i := by
    have hn (j : k) : 0 ≤ (z (Sum.inr j) - y (Sum.inr j)) * (s j - t j) := by
      rw [hformula]
      exact mul_nonneg (div_nonneg hμ.le (mul_nonneg (hv (Sum.inr j)).le (hw (Sum.inl j)).le))
        (sq_nonneg _)
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hn j)).mp hzero i (Finset.mem_univ i)
    rw [hformula] at he
    have hh : 0 < μ / (s i * t i) := div_pos hμ (mul_pos (hv (Sum.inr i)) (hw (Sum.inl i)))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hh.ne'))
  refine ⟨z, s, hz, fun i ↦ hv (Sum.inl i), fun i ↦ hv (Sum.inr i), fun i ↦ ?_⟩
  rw [hterm]
  exact hpst i


variable {m n : Type*} [Fintype m] [Fintype n]

/-- The homogeneous LP has a central point at every positive parameter.
Eliminating the free coordinates gives an ordinary LP with a strictly
positive starting vector and cost. -/
theorem exists_homogeneousSelfDualCentralPoint (P : LinearProgram m n)
    (x₀ : n → ℝ) (y₀ : m → ℝ) (s₀ : n → ℝ)
    (hx₀ : ∀ i, 0 < x₀ i) (hs₀ : ∀ i, 0 < s₀ i) {μ : ℝ} (hμ : 0 < μ) :
    ∃ q, IsHomogeneousSelfDualCentralPoint P (homogeneousSelfDualOffsets P x₀ y₀ s₀) μ q := by
  let o := homogeneousSelfDualOffsets P x₀ y₀ s₀
  let q₀ : HomogeneousSelfDualPoint m n := ⟨y₀, x₀, 1, 1, s₀, 1⟩
  have h₀ := (homogeneousSelfDualSkewMatrix_feasible P o q₀).mpr
    (homogeneousSelfDualStart_affine P x₀ y₀ s₀)
  have hx (i : n ⊕ Unit) : 0 < homogeneousSelfDualSkewPrimal q₀ (Sum.inr i) := by
    cases i with
    | inl i => exact hx₀ i
    | inr _ => exact one_pos
  have hs (i : n ⊕ Unit) : 0 < homogeneousSelfDualSkewSlack q₀ i := by
    cases i with
    | inl i => exact hs₀ i
    | inr _ => exact one_pos
  obtain ⟨z, s, he, hposX, hposS, hcomp⟩ :=
    exists_mixedSkew_centralPoint (homogeneousSelfDualSkewMatrix_transpose P o) h₀ hx hs hμ
  let q := homogeneousSelfDualOfSkewCoordinates z s
  have hz : homogeneousSelfDualSkewPrimal q = z :=
    homogeneousSelfDualSkewPrimal_ofSkewCoordinates z s
  have hs' : homogeneousSelfDualSkewSlack q = s :=
    homogeneousSelfDualSkewSlack_ofSkewCoordinates z s
  have hq : homogeneousSelfDualAffine P o q (-o.gap) := by
    apply (homogeneousSelfDualSkewMatrix_feasible P o q).mp
    rwa [hz, hs']
  exact ⟨q, ⟨hq, (fun j ↦ hposX (Sum.inl j)), hposX (Sum.inr ()),
    (fun j ↦ hposS (Sum.inl j)), hposS (Sum.inr ())⟩, fun j ↦ hcomp (Sum.inl j), hcomp (Sum.inr ())⟩

/-- **Theorem 5.9** of [ye1997interior]. The homogeneous central point is
unique at every positive parameter under independent original constraint
rows. Homogeneous feasible directions have zero quadratic complementarity.

**Correction.** The source asserts uniqueness of the central point in part (i) with no
assumption on $A$. Its proof gives uniqueness of $(x, \tau, s, \kappa)$, but the free
multiplier $y$ is determined only up to $\ker A^T$. Here uniqueness assumes independent rows
of $A$. The printed form is not established here, and no counterexample has been
formalized. -/
theorem theorem_5_9 (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    (x₀ : n → ℝ) (y₀ : m → ℝ) (s₀ : n → ℝ)
    (hx₀ : ∀ i, 0 < x₀ i) (hs₀ : ∀ i, 0 < s₀ i) :
    let o := homogeneousSelfDualOffsets P x₀ y₀ s₀
    (∀ μ > 0, ∃! q, IsHomogeneousSelfDualCentralPoint P o μ q) ∧
      ∀ d : HomogeneousSelfDualPoint m n, homogeneousSelfDualAffine P o d 0 →
        d.x ⬝ᵥ d.s + d.tau * d.kappa = 0 := by
  dsimp only
  let o := homogeneousSelfDualOffsets P x₀ y₀ s₀
  have ho : 0 < o.gap := add_pos_of_nonneg_of_pos
    (dotProduct_nonneg_of_nonneg (fun j ↦ (hx₀ j).le) (fun j ↦ (hs₀ j).le)) one_pos
  refine ⟨?_, fun _ hd ↦ homogeneousSelfDualDirection_orthogonal hd⟩
  intro μ hμ
  obtain ⟨q, hq⟩ := exists_homogeneousSelfDualCentralPoint P x₀ y₀ s₀ hx₀ hs₀ hμ
  exact ⟨q, hq, fun r hr ↦ homogeneousSelfDualCentralPoint_unique hA ho hμ hr hq⟩

end Ye
