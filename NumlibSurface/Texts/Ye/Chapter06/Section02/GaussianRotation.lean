import Numlib.MeasureTheory.Constructions.PiCurry
import NumlibSurface.Texts.Ye.Chapter06.Section01.OrthogonalSphere
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianGeneralPosition

/-!
# Ye, §6.2.2. Orthogonal changes of Gaussian matrix coordinates
-/

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Matrix

namespace Ye

/-- The Gaussian column law also consists of independent standard scalar entries arranged by
rows. -/
theorem gaussianColumnMatrixLaw_eq_independent_rows (m n : Type*) [Fintype m] [Fintype n] :
    gaussianColumnMatrixLaw m n = Measure.pi (fun _ : m ↦
      Measure.pi (fun _ : n ↦ gaussianReal 0 1)) := by
  rw [gaussianColumnMatrixLaw_eq_independent_entries]
  exact (measurePreserving_piTranspose (fun (_ : n) (_ : m) ↦ gaussianReal 0 1)).map_eq

private theorem gaussianScalarVectorLaw_mulVec {n : ℕ}
    (F : orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (fun v : Fin n → ℝ ↦ F.val *ᵥ v)
      (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))
      (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) := by
  let μ := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let L := Matrix.unitaryLinearIsometryEquiv F.property
  have he : MeasurePreserving e μ (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨e.measurable, map_pi_eq_stdGaussian⟩
  have hL : MeasurePreserving L (stdGaussian (EuclideanSpace ℝ (Fin n)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := ⟨L.continuous.measurable, stdGaussian_map L⟩
  exact he.symm.comp (hL.comp he)

/-- Right multiplication by the transpose of a fixed orthogonal matrix preserves the standard
Gaussian matrix law. -/
theorem gaussianColumnMatrixLaw_right_orthogonal (m : Type*) [Fintype m] {n : ℕ}
    (F : orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (fun A : Matrix m (Fin n) ℝ ↦ A * F.valᵀ)
      (gaussianColumnMatrixLaw m (Fin n)) (gaussianColumnMatrixLaw m (Fin n)) := by
  rw [gaussianColumnMatrixLaw_eq_independent_rows]
  have h := measurePreserving_pi
    (fun _ : m ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))
    (fun _ : m ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))
    (fun _ : m ↦ gaussianScalarVectorLaw_mulVec F)
  have hr : (fun A : Matrix m (Fin n) ℝ ↦ A * F.valᵀ) =
      (fun (A : m → Fin n → ℝ) i ↦ F.val *ᵥ A i) := by
    funext A i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl (fun k _ ↦ mul_comm _ _)
  rw [hr]
  exact h

end Ye
