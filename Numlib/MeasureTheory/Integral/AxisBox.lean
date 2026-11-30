/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Pi
import Numlib.Analysis.Sobolev.Extension.AxisBoxExtension

/-!
# Product integrals over Cartesian boxes in Euclidean space
-/

namespace EuclideanSpace

open MeasureTheory Set

noncomputable section

/-- A Cartesian box integral of a coordinatewise product separates into
one-dimensional integrals over the physical open side intervals. -/
theorem integral_axisBox_prod {d : ℕ} (a b : Fin d → ℝ) (f : Fin d → ℝ → ℝ) :
    (∫ x in (axisBox a b : Set (EuclideanSpace ℝ (Fin d))), ∏ i, f i (x i)) =
      ∏ i, ∫ t in Ioo (a i) (b i), f i t := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let s : Set (Fin d → ℝ) := Set.pi Set.univ (fun i => Ioo (a i) (b i))
  have he : e ⁻¹' s = (axisBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp [s, e]
  rw [← he]
  calc
    _ = (∫ x in s, ∏ i, f i (x i)) :=
      (PiLp.volume_preserving_ofLp (Fin d)).setIntegral_preimage_emb
        e.measurableEmbedding (fun x => ∏ i, f i (x i)) s
    _ = _ := by
      have hm : (volume : Measure (Fin d → ℝ)) =
          Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := volume_pi
      dsimp only [s]
      rw [hm, Measure.restrict_pi_pi]
      exact integral_fintype_prod_eq_prod f

end
end EuclideanSpace
