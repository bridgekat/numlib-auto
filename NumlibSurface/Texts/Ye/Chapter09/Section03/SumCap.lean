/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.ProjectedStep

/-!
# Ye, Section 9.3.3: Bounding the additional GLCP coordinates

Append a single sum constraint and its slack. A cap strictly greater
than the starting sum keeps the augmented start strictly feasible.
-/

open Matrix

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

/-- The sum of all original GLCP coordinates. -/
def glcpSumCapTotal (p : GlcpPotentialPoint n d) : ℝ :=
  (∑ i, p.1 i) + (∑ i, p.2.1 i) + ∑ j, p.2.2 j

/-- The added cap row sums a complementary block. -/
def glcpSumCapBlock (A : Matrix m n ℝ) : Matrix (m ⊕ Unit) n ℝ :=
  fromRows A (fun _ _ ↦ 1)

/-- The added cap row sums the extra coordinates and the new slack. -/
def glcpSumCapFreeBlock (C : Matrix m d ℝ) : Matrix (m ⊕ Unit) (d ⊕ Unit) ℝ :=
  fromRows (fromCols C 0) (fun _ _ ↦ 1)

/-- Append the cap value to the GLCP right-hand side. -/
def glcpSumCapRhs (q : m → ℝ) (R : ℝ) : m ⊕ Unit → ℝ :=
  Sum.elim q (fun _ ↦ R)

/-- Append the amount of slack remaining in the sum constraint. -/
def glcpSumCapLift (R : ℝ) (p : GlcpPotentialPoint n d) : GlcpPotentialPoint n (d ⊕ Unit) :=
  (p.1, p.2.1, Sum.elim p.2.2 (fun _ ↦ R - glcpSumCapTotal p))

/-- Recover the original coordinates by forgetting the cap slack. -/
def glcpSumCapDrop (p : GlcpPotentialPoint n (d ⊕ Unit)) : GlcpPotentialPoint n d :=
  (p.1, p.2.1, fun j ↦ p.2.2 (Sum.inl j))

omit [Fintype m] [Fintype n] [Fintype d] in
private theorem glcpSumCapDrop_lift [Fintype n] [Fintype d] (R : ℝ) (p : GlcpPotentialPoint n d) :
    glcpSumCapDrop (glcpSumCapLift R p) = p := by
  rcases p with ⟨x, s, z⟩
  rfl

omit [Fintype m] [Fintype d] in
private theorem glcpSumCapBlock_mulVec (A : Matrix m n ℝ) (x : n → ℝ) :
    glcpSumCapBlock A *ᵥ x = Sum.elim (A *ᵥ x) (fun _ ↦ ∑ i, x i) := by
  funext i
  rcases i with i | i
  · rfl
  · change (∑ j, 1 * x j) = ∑ j, x j
    simp

omit [Fintype m] [Fintype n] in
private theorem glcpSumCapFreeBlock_mulVec (C : Matrix m d ℝ) (z : d ⊕ Unit → ℝ) :
    glcpSumCapFreeBlock C *ᵥ z =
      Sum.elim (C *ᵥ (fun j ↦ z (Sum.inl j))) (fun _ ↦ (∑ j, z (Sum.inl j)) + z (Sum.inr ())) := by
  funext i
  rcases i with i | i
  · change (∑ j : d ⊕ Unit, (fromCols C (0 : Matrix m Unit ℝ)) i j * z j) =
      ∑ j : d, C i j * z (Sum.inl j)
    rw [Fintype.sum_sum_type]
    change (∑ j : d, C i j * z (Sum.inl j)) + (∑ j : Unit, 0 * z (Sum.inr j)) = _
    simp
  · change (∑ j : d ⊕ Unit, 1 * z j) = _
    simp [Fintype.sum_sum_type]

omit [Fintype m] in
/-- The augmented feasible system is the original system with the
sum constraint and a nonnegative slack. -/
theorem glcpSumCap_feasible_iff (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (q : m → ℝ) (R : ℝ) (p : GlcpPotentialPoint n (d ⊕ Unit)) :
    p ∈ glcpFeasible (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C)
      (glcpSumCapRhs q R) ↔
    glcpSumCapDrop p ∈ glcpFeasible A B C q ∧
      0 ≤ p.2.2 (Sum.inr ()) ∧ glcpSumCapTotal (glcpSumCapDrop p) + p.2.2 (Sum.inr ()) = R := by
  have ha :
      glcpSumCapBlock A *ᵥ p.1 + glcpSumCapBlock B *ᵥ p.2.1 +
        glcpSumCapFreeBlock C *ᵥ p.2.2 = glcpSumCapRhs q R ↔
      (A *ᵥ p.1 + B *ᵥ p.2.1 + C *ᵥ (fun j ↦ p.2.2 (Sum.inl j)) = q) ∧
        glcpSumCapTotal (glcpSumCapDrop p) + p.2.2 (Sum.inr ()) = R := by
    simp only [glcpSumCapBlock_mulVec, glcpSumCapFreeBlock_mulVec, glcpSumCapRhs]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · ext i
        exact congrFun h (Sum.inl i)
      · simpa only [Pi.add_apply, Sum.elim_inr, glcpSumCapTotal, glcpSumCapDrop, add_assoc] using
          congrFun h (Sum.inr ())
    · rintro ⟨h₁, h₂⟩
      ext i
      rcases i with i | ⟨⟩
      · exact congrFun h₁ i
      · simpa only [Pi.add_apply, Sum.elim_inr, glcpSumCapTotal, glcpSumCapDrop, add_assoc] using h₂
  have hn : 0 ≤ p.2.2 ↔ (∀ j, 0 ≤ p.2.2 (Sum.inl j)) ∧ 0 ≤ p.2.2 (Sum.inr ()) := by
    constructor
    · intro h
      exact ⟨fun j ↦ h (Sum.inl j), h (Sum.inr ())⟩
    · rintro ⟨hl, hr⟩ (j | ⟨⟩)
      · exact hl j
      · exact hr
  change (_ ∧ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) ↔
    ((_ ∧ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ ∀ j, 0 ≤ p.2.2 (Sum.inl j)) ∧ _ ∧ _)
  rw [ha, hn]
  tauto

omit [Fintype m] in
/-- A cap strictly above the starting sum preserves strict feasibility
when the extra slack is appended. -/
theorem glcpSumCapLift_interior {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    {q : m → ℝ} {R : ℝ} {p : GlcpPotentialPoint n d}
    (hp : glcpInteriorStart A B C q p) (hR : glcpSumCapTotal p < R) :
    glcpInteriorStart (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C)
      (glcpSumCapRhs q R) (glcpSumCapLift R p) := by
  refine ⟨(glcpSumCap_feasible_iff A B C q R _).mpr ?_, hp.2.1, hp.2.2.1, ?_⟩
  · rw [glcpSumCapDrop_lift]
    change p ∈ glcpFeasible A B C q ∧
      0 ≤ R - glcpSumCapTotal p ∧ glcpSumCapTotal p + (R - glcpSumCapTotal p) = R
    exact ⟨hp.1, sub_nonneg.mpr hR.le, by ring⟩
  · rintro (i | ⟨⟩)
    · exact hp.2.2.2 i
    · exact sub_pos.mpr hR

omit [Fintype m] in
/-- The sum constraint bounds all added coordinates by its right-hand side. -/
theorem glcpSumCap_freeBlockBound (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (q : m → ℝ) (R : ℝ) :
    glcpFreeBlockBound (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C)
      (glcpSumCapRhs q R) R := by
  intro p hp i
  obtain ⟨hdrop, hslack, hcap⟩ := (glcpSumCap_feasible_iff A B C q R p).mp hp
  let u := glcpSumCapDrop p
  have hx : 0 ≤ ∑ i, u.1 i := Finset.sum_nonneg fun _ _ ↦ hdrop.2.1 _
  have hs : 0 ≤ ∑ i, u.2.1 i := Finset.sum_nonneg fun _ _ ↦ hdrop.2.2.1 _
  have hz : 0 ≤ ∑ j, u.2.2 j := Finset.sum_nonneg fun _ _ ↦ hdrop.2.2.2 _
  change (∑ i, u.1 i) + (∑ i, u.2.1 i) + (∑ j, u.2.2 j) + p.2.2 (Sum.inr ()) = R at hcap
  rcases i with i | ⟨⟩
  · have hi : u.2.2 i ≤ ∑ j, u.2.2 j :=
      Finset.single_le_sum (fun j _ ↦ hdrop.2.2.2 j) (Finset.mem_univ i)
    change u.2.2 i ≤ R
    linarith only [hi, hx, hs, hslack, hcap]
  · linarith only [hx, hs, hz, hcap]

end Ye
