/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Numlib.Analysis.Calculus.ContDiff.Operations

/-!
# Complementarity functions

A complementarity function is a scalar function on the plane whose zeros are exactly the
two nonnegative semiaxes. Applying it to each pair of coordinates of two vectors turns
componentwise complementarity into a vector equation.

## Main definitions

* `Complementarity.IsComplementarityFunction` specifies the zeros of a complementarity function.
* `Complementarity.residual` applies a scalar function to each pair of coordinates.
* `Complementarity.slackResidual` gives a constrained equation formulation with a slack vector.
* `Complementarity.mangasarian` and `Complementarity.ltkyf` are two families of complementarity
  functions. The LTKYF family uses continuous penalties vanishing on nonpositive inputs.

## Main results

* `Complementarity.IsComplementarityFunction.residual_eq_zero_iff` characterizes the zeros of the
  coordinatewise residual.
* The minimum, Mangasarian, and LTKYF functions satisfy the complementarity function property.
-/

namespace Complementarity

/-- A **complementarity function** on the real plane vanishes at $(a,b)$ exactly when $a,b\ge 0$
and $ab=0$. -/
def IsComplementarityFunction (ψ : ℝ × ℝ → ℝ) : Prop :=
  ∀ a b, ψ (a, b) = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0

/-- At each index $i$, the **residual** of two maps $G,H$ at $x$ is
$\psi(G_i(x),H_i(x))$. -/
def residual {α ι : Type*} (ψ : ℝ × ℝ → ℝ) (G H : α → ι → ℝ) (x : α) : ι → ℝ :=
  fun i ↦ ψ (G x i, H x i)

@[simp]
theorem residual_apply {α ι : Type*} (ψ : ℝ × ℝ → ℝ) (G H : α → ι → ℝ) (x : α) (i : ι) :
    residual ψ G H x i = ψ (G x i, H x i) := rfl

/-- The **slack residual** for a vector map $F$ sends $(x,w)$ to $(w-F(x),w\circ x)$, where
$\circ$ is the coordinatewise product. -/
def slackResidual {ι : Type*} (F : (ι → ℝ) → ι → ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (p.2 - F p.1, p.2 * p.1)

/-- For a complementarity function $\psi$, its coordinatewise residual vanishes at $x$ if and only
if $G_i(x),H_i(x)\ge 0$ and $G_i(x)H_i(x)=0$ at every index $i$. -/
theorem IsComplementarityFunction.residual_eq_zero_iff {α ι : Type*} {ψ : ℝ × ℝ → ℝ}
    (hψ : IsComplementarityFunction ψ) (G H : α → ι → ℝ) (x : α) :
    residual ψ G H x = 0 ↔ ∀ i, 0 ≤ G x i ∧ 0 ≤ H x i ∧ G x i * H x i = 0 := by
  constructor
  · intro h i
    exact (hψ _ _).1 (congrFun h i)
  · intro h
    ext i
    exact (hψ _ _).2 (h i)

/-- A vector $x$ has a nonnegative slack $w$ making the slack residual vanish, with $x$ also
nonnegative, exactly when $x$ and $F(x)$ satisfy componentwise complementarity. -/
theorem exists_nonneg_slackResidual_eq_zero_iff {ι : Type*} (F : (ι → ℝ) → ι → ℝ)
    (x : ι → ℝ) :
    (∃ w, 0 ≤ (x, w) ∧ slackResidual F (x, w) = 0) ↔
      ∀ i, 0 ≤ x i ∧ 0 ≤ F x i ∧ x i * F x i = 0 := by
  constructor
  · rintro ⟨w, ⟨hx, hw⟩, he⟩ i
    change (0 : ι → ℝ) ≤ x at hx
    change (0 : ι → ℝ) ≤ w at hw
    have hF : w = F x := sub_eq_zero.mp (congrArg Prod.fst he)
    have hm : w i * x i = 0 := congrFun (congrArg Prod.snd he) i
    rw [hF, mul_comm] at hm
    exact ⟨hx i, hF ▸ hw i, hm⟩
  · intro h
    refine ⟨F x, ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1⟩, Prod.ext (sub_self _) ?_⟩
    funext i
    exact (mul_comm (F x i) (x i)).trans (h i).2.2

/-- The minimum of two real numbers vanishes exactly when they are nonnegative and their
product vanishes. -/
theorem isComplementarityFunction_min : IsComplementarityFunction (fun p ↦ min p.1 p.2) := by
  intro a b
  change min a b = 0 ↔ _
  constructor
  · intro h
    refine ⟨h ▸ min_le_left a b, h ▸ min_le_right a b, ?_⟩
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab] at h
      rw [h, zero_mul]
    · rw [min_eq_right hba] at h
      rw [h, mul_zero]
  · rintro ⟨ha, hb, h⟩
    rcases mul_eq_zero.mp h with rfl | rfl
    · exact min_eq_left hb
    · exact min_eq_right ha

/-- The **Mangasarian function** built from $\zeta : \mathbb R \to \mathbb R$ sends $(a,b)$ to
$\zeta(|a-b|)-\zeta(b)-\zeta(a)$. -/
def mangasarian (ζ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ζ |p.1 - p.2| - ζ p.2 - ζ p.1

private theorem mangasarian_eq_zero_iff_left {ζ : ℝ → ℝ}
    (hζ : StrictMono ζ) (hzero : ζ 0 = 0) {a b : ℝ} (hab : a ≤ b) :
    mangasarian ζ (a, b) = 0 ↔ a = 0 := by
  have hs : mangasarian ζ (a, b) = ζ (b - a) - ζ b - ζ a := by
    simp only [mangasarian, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
  rw [hs]
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with ha | ha
    · have h₁ := hζ ha
      have h₂ := hζ (show b < b - a by linarith)
      linarith
    · have h₁ := hζ ha
      have h₂ := hζ (show b - a < b by linarith)
      linarith
  · rintro rfl
    simp [hzero]

/-- If $\zeta$ is strictly increasing and $\zeta(0)=0$, the Mangasarian function built from
$\zeta$ is a complementarity function. -/
theorem isComplementarityFunction_mangasarian {ζ : ℝ → ℝ}
    (hζ : StrictMono ζ) (hzero : ζ 0 = 0) : IsComplementarityFunction (mangasarian ζ) := by
  intro a b
  rw [← isComplementarityFunction_min a b]
  change mangasarian ζ (a, b) = 0 ↔ min a b = 0
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact mangasarian_eq_zero_iff_left hζ hzero hab
  · have hsymm : mangasarian ζ (a, b) = mangasarian ζ (b, a) := by
      simp only [mangasarian, abs_sub_comm a b]
      ring
    rw [hsymm, min_eq_right hba]
    exact mangasarian_eq_zero_iff_left hζ hzero hba

/-- Taking $\zeta(t)=t$ in the Mangasarian family gives $-2\min(a,b)$. -/
theorem mangasarian_id (a b : ℝ) : mangasarian id (a, b) = -2 * min a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    simp only [mangasarian, id, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    ring
  · rw [min_eq_right hba]
    simp only [mangasarian, id, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

/-- A **nonpositive penalty** on an ordered topological space with zero is a continuous,
nonnegative, real-valued function that vanishes exactly on the set of nonpositive points. -/
structure IsNonpositivePenalty {α : Type*} [TopologicalSpace α] [Preorder α] [Zero α]
    (φ : α → ℝ) : Prop where
  /-- The penalty is continuous. -/
  continuous : Continuous φ
  /-- All values of the penalty are nonnegative. -/
  nonneg (t : α) : 0 ≤ φ t
  /-- The penalty at $t$ vanishes exactly when $t\le 0$. -/
  eq_zero_iff_le_zero (t : α) : φ t = 0 ↔ t ≤ 0

/-- The **LTKYF function** associated with $\phi_1:\mathbb R\to\mathbb R$ and
$\phi_2:\mathbb R^2\to\mathbb R$ sends $(a,b)$ to $\phi_1(ab)+\phi_2(-a,-b)$. -/
def ltkyf (φ₁ : ℝ → ℝ) (φ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  φ₁ (p.1 * p.2) + φ₂ (-p.1, -p.2)

/-- The LTKYF function built from two nonpositive penalties is a complementarity function. -/
theorem isComplementarityFunction_ltkyf {φ₁ : ℝ → ℝ} {φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsNonpositivePenalty φ₁) (h₂ : IsNonpositivePenalty φ₂) :
    IsComplementarityFunction (ltkyf φ₁ φ₂) := by
  intro a b
  change φ₁ (a * b) + φ₂ (-a, -b) = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (h₁.nonneg _) (h₂.nonneg _), h₁.eq_zero_iff_le_zero,
    h₂.eq_zero_iff_le_zero]
  change a * b ≤ 0 ∧ (-a ≤ 0 ∧ -b ≤ 0) ↔ _
  simp only [neg_nonpos]
  exact ⟨fun ⟨hab, ha, hb⟩ ↦ ⟨ha, hb, le_antisymm hab (mul_nonneg ha hb)⟩,
    fun ⟨ha, hb, hab⟩ ↦ ⟨hab.le, ha, hb⟩⟩

/-- The absolute product plus the two negative parts is a complementarity function. -/
theorem isComplementarityFunction_abs_mul_add_max :
    IsComplementarityFunction (fun p ↦ |p.1 * p.2| + max 0 (-p.1) + max 0 (-p.2)) := by
  intro a b
  change |a * b| + max 0 (-a) + max 0 (-b) = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (by positivity) (le_max_left ..),
    add_eq_zero_iff_of_nonneg (abs_nonneg _) (le_max_left ..), abs_eq_zero,
    max_eq_left_iff, max_eq_left_iff, neg_nonpos, neg_nonpos]
  exact ⟨fun ⟨⟨hab, ha⟩, hb⟩ ↦ ⟨ha, hb, hab⟩,
    fun ⟨ha, hb, hab⟩ ↦ ⟨⟨hab, ha⟩, hb⟩⟩

/-- The positive part is a nonpositive penalty on $\mathbb R$. -/
theorem isNonpositivePenalty_max : IsNonpositivePenalty (fun t : ℝ ↦ max 0 t) :=
  ⟨continuous_const.max continuous_id, fun _ ↦ le_max_left .., fun _ ↦ max_eq_left_iff⟩

/-- The sum of the positive parts of the coordinates is a nonpositive penalty on $\mathbb R^2$. -/
theorem isNonpositivePenalty_sum_max :
    IsNonpositivePenalty (fun p : ℝ × ℝ ↦ max 0 p.1 + max 0 p.2) := by
  refine ⟨by fun_prop, fun p ↦ add_nonneg (le_max_left ..) (le_max_left ..), fun p ↦ ?_⟩
  rw [add_eq_zero_iff_of_nonneg (le_max_left ..) (le_max_left ..), max_eq_left_iff, max_eq_left_iff]
  rfl

/-- A positive integer power of the sum of the squared positive parts of the coordinates is a
nonpositive penalty on $\mathbb R^2$. -/
theorem isNonpositivePenalty_sum_sq_max_pow {r : ℕ} (hr : 0 < r) :
    IsNonpositivePenalty (fun p : ℝ × ℝ ↦ (max 0 p.1 ^ 2 + max 0 p.2 ^ 2) ^ r) := by
  refine ⟨by fun_prop, fun p ↦ by positivity, fun p ↦ ?_⟩
  rw [pow_eq_zero_iff hr.ne', add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0),
    max_eq_left_iff, max_eq_left_iff]
  rfl

open Filter in
open scoped Topology in
private theorem contDiff_one_sq_posPart : ContDiff ℝ 1 (fun t : ℝ ↦ max 0 t ^ 2) := by
  have hL : LocallyLipschitz (fun t : ℝ ↦ max 0 t) := LocallyLipschitz.id.const_max 0
  refine hL.contDiff_one_sq_of_ne_zero fun x hx ↦ ?_
  have hpos : 0 < x := by
    by_contra! h
    exact hx (max_eq_left h)
  apply contDiffAt_id.congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt continuousAt_id hpos] with y hy
  exact max_eq_right hy.le

/-- Every integer power of the sum of the squared positive parts of two real coordinates is
continuously differentiable. -/
theorem contDiff_one_sum_sq_max_pow (r : ℕ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (max 0 p.1 ^ 2 + max 0 p.2 ^ 2) ^ r) :=
  ((contDiff_one_sq_posPart.comp contDiff_fst).add
    (contDiff_one_sq_posPart.comp contDiff_snd)).pow r

end Complementarity
