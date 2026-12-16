/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.LinearAlgebra.Matrix.Decomposition.QR
import NumlibSurface.Texts.Ye.Chapter06.Section01.RandomSubspaces
import NumlibSurface.Texts.Ye.Chapter06.Section01.SphericalConcentration

/-!
# Ye, Section 6.1.2: Spherical and Gaussian laws of a projected direction

This module relates the orthogonal group to the uniform law on the sphere, for the proof of
Lemma 6.4 of [ye1997interior]. Orthogonal matrices act transitively on each sphere, and a random
orthogonal matrix with invariant law carries a fixed unit vector to a uniformly distributed
direction. Consequently the axial mass $x^T P x$ of the random projector of Assumption 6.1 has the
law of the sum of the first $d$ squared coordinates of a uniform direction.
-/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Ye

/-- The action of an orthogonal matrix on Euclidean coordinates. -/
noncomputable def orthogonalVectorAction {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (U.val *ᵥ WithLp.ofLp x)

/-- The action of a product $UV$ of orthogonal matrices is the action of $V$ followed by that of
$U$. -/
theorem orthogonalVectorAction_mul {n : ℕ} (U V : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    orthogonalVectorAction (U * V) x = orthogonalVectorAction U (orthogonalVectorAction V x) := by
  change WithLp.toLp 2 ((U.val * V.val) *ᵥ WithLp.ofLp x) =
    WithLp.toLp 2 (U.val *ᵥ (V.val *ᵥ WithLp.ofLp x))
  rw [mulVec_mulVec]

/-- The action $(U, x) \mapsto Ux$ is jointly continuous in the orthogonal matrix and the vector. -/
theorem continuous_orthogonalVectorAction {n : ℕ} :
    Continuous (fun x : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      orthogonalVectorAction x.1 x.2) := by
  unfold orthogonalVectorAction
  exact (PiLp.continuous_toLp 2 _).comp
    ((continuous_subtypeVal.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

/-- The action of an orthogonal matrix is the corresponding linear isometry equivalence. -/
theorem orthogonalVectorAction_eq_isometry {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    orthogonalVectorAction U x = Matrix.unitaryLinearIsometryEquiv U.property x := rfl

/-- Orthogonal transformations are transitive on each Euclidean sphere. -/
theorem exists_orthogonalVectorAction_of_norm_eq {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) (hxy : ‖x‖ = ‖y‖) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ, orthogonalVectorAction U x = y := by
  let v := WithLp.ofLp x - WithLp.ofLp y
  refine ⟨⟨Matrix.reflector v, Matrix.reflector_mem_orthogonalGroup v⟩, ?_⟩
  change WithLp.toLp 2 (Matrix.reflector v *ᵥ WithLp.ofLp x) = y
  suffices h : Matrix.reflector v *ᵥ WithLp.ofLp x = WithLp.ofLp y by rw [h]
  by_cases hv : v = 0
  · rw [hv, reflector_zero, one_mulVec]
    exact sub_eq_zero.mp hv
  have hvv : v ⬝ᵥ v ≠ 0 := by
    rw [Matrix.dotProduct_self_eq_norm_sq]
    have hz : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
      fun h ↦ hv (WithLp.toLp_injective 2 h)
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hxx : WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = WithLp.ofLp y ⬝ᵥ WithLp.ofLp y := by
    rw [Matrix.dotProduct_self_eq_norm_sq, Matrix.dotProduct_self_eq_norm_sq]
    exact congrArg (· ^ 2) hxy
  have hratio : 2 / (v ⬝ᵥ v) * (v ⬝ᵥ WithLp.ofLp x) = 1 := by
    field_simp [hvv]
    simp only [v, sub_dotProduct, dotProduct_sub, dotProduct_comm (WithLp.ofLp x) (WithLp.ofLp y)]
    linarith only [hxx]
  rw [Matrix.reflector_mulVec, star_trivial, hratio, one_smul]
  exact sub_sub_cancel _ _

/-- On a Euclidean unit sphere, the orbit of a fixed point under a random
orthogonal matrix with right-invariant law has the normalized Gaussian law. -/
theorem orthogonalOrbit_eq_gaussianSphereLaw {n : ℕ}
    (κ : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    [IsProbabilityMeasure κ] [κ.IsMulRightInvariant]
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    κ.map (fun U ↦ orthogonalVectorAction U x) = gaussianSphereLaw n := by
  have hn : 0 < n := by
    by_contra! h
    have he : n = 0 := by omega
    subst n
    have hz : x = 0 := by ext i; exact Fin.elim0 i
    simp [hz] at hx
  have hμ (U : Matrix.orthogonalGroup (Fin n) ℝ) :
      (gaussianSphereLaw n).map (orthogonalVectorAction U) = gaussianSphereLaw n := by
    rw [show orthogonalVectorAction U = ⇑(Matrix.unitaryLinearIsometryEquiv U.property)
      from funext (orthogonalVectorAction_eq_isometry U)]
    exact gaussianSphereLaw_map _
  have hOrbit : ∀ᵐ v ∂gaussianSphereLaw n,
      v ∈ Set.range (fun U ↦ orthogonalVectorAction U x) := by
    filter_upwards [gaussianSphereLaw_ae_norm_eq_one hn] with v hv
    exact exists_orthogonalVectorAction_of_norm_eq x v (hx.trans hv.symm)
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  exact (invariantProbability_eq_map_of_orbit κ (gaussianSphereLaw n)
    orthogonalVectorAction x continuous_orthogonalVectorAction.measurable
    orthogonalVectorAction_mul (fun V ↦ (continuous_id.mul continuous_const).measurable)
    (fun V ↦ (measurePreserving_mul_right κ V).map_eq) hμ hOrbit).symm

/-- The action of a Haar orthogonal matrix on a fixed unit vector is uniform. -/
theorem orthogonalHaarProbability_map_unitVector {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    (orthogonalHaarProbability n).map (fun U ↦ orthogonalVectorAction U x) =
      gaussianSphereLaw n := by
  let : (orthogonalHaarProbability n).IsMulRightInvariant :=
    ⟨orthogonalHaarProbability_map_mul_right⟩
  exact orthogonalOrbit_eq_gaussianSphereLaw _ x hx

/-- The inverse Haar orthogonal matrix also sends a fixed unit vector to a
uniform direction. -/
theorem orthogonalHaarProbability_map_inverse_unitVector {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    (orthogonalHaarProbability n).map (fun U ↦ orthogonalVectorAction U⁻¹ x) =
      gaussianSphereLaw n := by
  let κ := (orthogonalHaarProbability n).inv
  have hκ : IsProbabilityMeasure κ :=
    (Measure.isProbabilityMeasure_map_iff continuous_inv.measurable.aemeasurable).2
      (orthogonalHaarProbability_isProbabilityMeasure n)
  let := hκ
  have h := orthogonalOrbit_eq_gaussianSphereLaw κ x hx
  have hM : Measurable (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
      orthogonalVectorAction U x) :=
    (continuous_orthogonalVectorAction.comp (continuous_id.prodMk continuous_const)).measurable
  rw [show κ = (orthogonalHaarProbability n).map Inv.inv from rfl,
    Measure.map_map hM continuous_inv.measurable] at h
  exact h

/-- The axial mass of a projector at a fixed unit vector. -/
def projectorAxialMass {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) :
    ℝ :=
  WithLp.ofLp x ⬝ᵥ (P *ᵥ WithLp.ofLp x)

/-- The squared length of the first `d` coordinates of a spherical direction. -/
def coordinateSphereMass {n : ℕ} (d : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, if i.val < d then x i ^ 2 else 0

/-- The sum of the selected squared coordinates is measurable. -/
theorem measurable_coordinateSphereMass {n : ℕ} (d : ℕ) :
    Measurable (coordinateSphereMass (n := n) d) := by
  unfold coordinateSphereMass
  exact Finset.measurable_sum _ (fun i _ ↦ by
    by_cases hi : i.val < d <;> simp only [hi, ite_true, ite_false] <;> fun_prop)

private theorem coordinateSphereMass_eq_axialMass {n d : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    coordinateSphereMass d x = projectorAxialMass x (coordinateProjector n d) := by
  unfold coordinateSphereMass projectorAxialMass dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [coordinateProjector, Matrix.mulVec_diagonal]
  by_cases hi : i.val < d <;> simp [hi, pow_two]

/-- The axial mass of the random projector has the law of the sum of the
first `d` squared coordinates of a uniform direction. -/
theorem randomSubspaceLaw_map_projectorAxialMass {n d : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    (randomSubspaceLaw n d).map (projectorAxialMass x) =
      (gaussianSphereLaw n).map (coordinateSphereMass d) := by
  let G := Matrix.orthogonalGroup (Fin n) ℝ
  let E := EuclideanSpace ℝ (Fin n)
  let D := coordinateProjector n d
  let f : G → Matrix (Fin n) (Fin n) ℝ := fun U ↦ orthogonalConjugation U D
  let k : G → E := fun U ↦ orthogonalVectorAction U⁻¹ x
  have hP : Measurable (projectorAxialMass x) := by
    unfold projectorAxialMass
    exact (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).measurable
  have hf : Measurable f := by
    change Measurable (fun U : G ↦ U.val * D * U.valᵀ)
    exact ((continuous_subtypeVal.mul continuous_const).mul
      continuous_subtypeVal.matrix_transpose).measurable
  have hk : Measurable k :=
    (continuous_orthogonalVectorAction.comp (continuous_inv.prodMk continuous_const)).measurable
  have hD := measurable_coordinateSphereMass (n := n) d
  rw [randomSubspaceLaw, Measure.map_map hP hf,
    ← orthogonalHaarProbability_map_inverse_unitVector x hx, Measure.map_map hD hk]
  congr 1
  funext U
  change projectorAxialMass x (orthogonalConjugation U D) =
    coordinateSphereMass d (orthogonalVectorAction U⁻¹ x)
  rw [coordinateSphereMass_eq_axialMass]
  have hU : (U⁻¹).val = U.valᵀ := by
    change star U.val = U.valᵀ
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [projectorAxialMass, orthogonalConjugation, orthogonalVectorAction, hU]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  calc
    _ = (D *ᵥ (U.valᵀ *ᵥ WithLp.ofLp x)) ⬝ᵥ (U.valᵀ *ᵥ WithLp.ofLp x) := by
      simpa only [Matrix.transpose_transpose] using
        (Matrix.dotProduct_transpose_mulVec U.valᵀ (WithLp.ofLp x)
          (D *ᵥ (U.valᵀ *ᵥ WithLp.ofLp x)))
    _ = _ := dotProduct_comm _ _

/-- The normalized coordinate mass is a ratio of squared Gaussian lengths. -/
theorem coordinateSphereMass_gaussianUnitDirection {n : ℕ} (d : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordinateSphereMass d (gaussianUnitDirection x) =
      coordinateSphereMass d x / ‖x‖ ^ 2 := by
  unfold coordinateSphereMass gaussianUnitDirection
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (if i.val < d then (‖x‖⁻¹ * x i) ^ 2 else 0) =
    (if i.val < d then x i ^ 2 else 0) * (‖x‖ ^ 2)⁻¹
  by_cases hi : i.val < d <;> simp [hi, mul_pow, inv_pow, mul_comm]

/-- The random projection mass has the law of a sum of `d` independent
squared Gaussian coordinates divided by the sum of all `n` squares. -/
theorem assumption_6_1_map_projectorAxialMass_gaussianRatio {n d : ℕ}
    {μ : Measure (Matrix (Fin n) (Fin n) ℝ)} (hμ : assumption_6_1 d μ)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    μ.map (projectorAxialMass x) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun v ↦ coordinateSphereMass d v / ‖v‖ ^ 2) := by
  rw [assumption_6_1_eq_randomSubspaceLaw hμ, randomSubspaceLaw_map_projectorAxialMass x hx,
    gaussianSphereLaw]
  have hD := measurable_coordinateSphereMass (n := n) d
  rw [Measure.map_map hD measurable_gaussianUnitDirection]
  congr 1
  funext v
  exact coordinateSphereMass_gaussianUnitDirection d v

end Ye
