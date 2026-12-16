/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul

/-!
# Ye, Section 6.1.2: Geometry of the random-subspace decomposition

This module proves the deterministic identities behind (6.1)–(6.3) of [ye1997interior]. For every
orthogonal splitting $r = p + q$ with $r = 2g$, the vector $p$ lies on the sphere with center $g$
and radius $\|g\|$, and the coordinate product $Pq$ has the expansion (6.2). Distributional
assumptions enter only when the transverse direction is bounded.
-/

open Matrix
open scoped Matrix

namespace Ye

variable {ι : Type*}

section

variable [Fintype ι]

/-- The decomposition angle parameter of an orthogonal splitting of `2g`. -/
def projectionAngle (g p : ι → ℝ) : ℝ := g ⬝ᵥ p - 1

/-- The component of the projected vector orthogonal to the unit vector `g`. -/
def projectionTransverse (g p : ι → ℝ) : ι → ℝ :=
  p - (1 + projectionAngle g p) • g

/-- The transverse component is orthogonal to `g` and its squared length
is one minus the squared angle parameter. -/
theorem projectionTransverse_spec {g p q : ι → ℝ} (hg : g ⬝ᵥ g = 1)
    (hpq : p + q = (2 : ℝ) • g) (horth : p ⬝ᵥ q = 0) :
    g ⬝ᵥ projectionTransverse g p = 0 ∧
      projectionTransverse g p ⬝ᵥ projectionTransverse g p = 1 - projectionAngle g p ^ 2 := by
  have hpp : p ⬝ᵥ p = 2 * (g ⬝ᵥ p) := by
    calc
      p ⬝ᵥ p = p ⬝ᵥ (p + q) := by rw [dotProduct_add, horth, add_zero]
      _ = 2 * (g ⬝ᵥ p) := by rw [hpq, dotProduct_smul, dotProduct_comm p g]; rfl
  have hθ : 1 + projectionAngle g p = g ⬝ᵥ p := by unfold projectionAngle; ring
  constructor
  · rw [projectionTransverse, dotProduct_sub, dotProduct_smul, hg, hθ]
    simp
  · rw [projectionTransverse, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      hpp, hg, hθ, dotProduct_comm p g]
    simp only [smul_eq_mul, projectionAngle]
    ring

/-- An orthogonal projection and its residual give an orthogonal splitting. -/
theorem projector_split_orthogonal {P : Matrix ι ι ℝ} (hs : Pᵀ = P) (hP : P * P = P)
    (r : ι → ℝ) : (P *ᵥ r) ⬝ᵥ (r - P *ᵥ r) = 0 := by
  have hid : P *ᵥ (P *ᵥ r) = P *ᵥ r := by rw [mulVec_mulVec, hP]
  rw [dotProduct_sub, ← hs, dotProduct_transpose_mulVec, hs, hid,
    dotProduct_comm (P *ᵥ r) r, sub_self]

/-- The projection angle always lies in the interval from minus one to one. -/
theorem projectionAngle_sq_le_one {g p q : ι → ℝ} (hg : g ⬝ᵥ g = 1)
    (hpq : p + q = (2 : ℝ) • g) (horth : p ⬝ᵥ q = 0) :
    projectionAngle g p ^ 2 ≤ 1 := by
  have h := (projectionTransverse_spec hg hpq horth).2
  have hnonneg : 0 ≤ projectionTransverse g p ⬝ᵥ projectionTransverse g p := by
    unfold dotProduct
    exact Finset.sum_nonneg (fun _ _ ↦ mul_self_nonneg _)
  linarith only [h, hnonneg]

/-- Geometric part of Lemma 6.4. Away from the two endpoints, the projection
splits into an axial part and a unit transverse direction. -/
theorem projection_exists_unit_transverse {g p q : ι → ℝ} (hg : g ⬝ᵥ g = 1)
    (hpq : p + q = (2 : ℝ) • g) (horth : p ⬝ᵥ q = 0)
    (hζ : projectionAngle g p ^ 2 < 1) :
    ∃ v : ι → ℝ, g ⬝ᵥ v = 0 ∧ v ⬝ᵥ v = 1 ∧
      p = (1 + projectionAngle g p) • g +
        Real.sqrt (1 - projectionAngle g p ^ 2) • v := by
  let η := Real.sqrt (1 - projectionAngle g p ^ 2)
  let w := projectionTransverse g p
  have hη : 0 < η := Real.sqrt_pos.mpr (sub_pos.mpr hζ)
  have hη₂ : η ^ 2 = 1 - projectionAngle g p ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hζ.le)
  obtain ⟨hw, hw₂⟩ := projectionTransverse_spec hg hpq horth
  refine ⟨η⁻¹ • w, ?_, ?_, ?_⟩
  · rw [dotProduct_smul, show g ⬝ᵥ w = 0 from hw, smul_zero]
  · rw [smul_dotProduct, dotProduct_smul,
      show w ⬝ᵥ w = 1 - projectionAngle g p ^ 2 from hw₂, ← hη₂]
    simp only [smul_eq_mul]
    field_simp [hη.ne']
  · change p = (1 + projectionAngle g p) • g + η • (η⁻¹ • w)
    rw [smul_smul, mul_inv_cancel₀ hη.ne', one_smul]
    exact (add_sub_cancel _ _).symm

end

/-- Equations (6.2)–(6.3). The product has a completed-square form, giving
a componentwise lower bound by the negative square of the transverse coordinate. -/
theorem projection_product_eq {g v : ι → ℝ} {ζ η : ℝ}
    (hη : η ^ 2 + ζ ^ 2 = 1) (i : ι) :
    ((1 + ζ) * g i + η * v i) * ((1 - ζ) * g i - η * v i) =
      η ^ 2 * g i ^ 2 - 2 * ζ * η * g i * v i - η ^ 2 * v i ^ 2 ∧
    ((1 + ζ) * g i + η * v i) * ((1 - ζ) * g i - η * v i) =
      -(v i) ^ 2 + (η * g i - ζ * v i) ^ 2 := by
  constructor
  · have hv := congrArg (· * (g i) ^ 2) hη
    nlinarith only [hv]
  · have hg := congrArg (· * (g i) ^ 2) hη
    have hv := congrArg (· * (v i) ^ 2) hη
    nlinarith only [hg, hv]

/-- The negative componentwise product is dominated by the square of its
transverse coordinate in the spherical decomposition. -/
theorem projection_product_lower_bound {g v : ι → ℝ} {ζ η : ℝ}
    (hη : η ^ 2 + ζ ^ 2 = 1) (i : ι) :
    -(v i) ^ 2 ≤ ((1 + ζ) * g i + η * v i) * ((1 - ζ) * g i - η * v i) := by
  rw [(projection_product_eq (g := g) (v := v) hη i).2]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Formula (6.3) applied to the components of the actual orthogonal splitting. -/
theorem projection_product_lower_of_decomposition [Fintype ι]
    {g p q v : ι → ℝ} {η t : ℝ}
    (hpq : p + q = (2 : ℝ) • g)
    (hp : p = (1 + projectionAngle g p) • g + η • v)
    (hη : η ^ 2 + projectionAngle g p ^ 2 = 1) (hv : ∀ i, |v i| ≤ t) :
    ∀ i, -(t ^ 2) ≤ p i * q i := by
  intro i
  have hpi : p i = (1 + projectionAngle g p) * g i + η * v i := congrFun hp i
  have hqi : q i = (1 - projectionAngle g p) * g i - η * v i := by
    have he : p i + q i = 2 * g i := congrFun hpq i
    rw [hpi] at he
    linarith only [he]
  have hi : v i ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs (v i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  rw [hpi, hqi]
  exact (neg_le_neg hi).trans (projection_product_lower_bound hη i)

end Ye
