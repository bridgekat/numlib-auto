/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianPressureKernel

/-! # Localized checkerboard pressure work at a Cartesian outlet -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Matrix MeasureTheory Set TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

set_option maxHeartbeats 2200000 in
-- Compare physical fluxes on cells where the pressure coefficient can be nonzero.
/-- The physical interior transpose row still gives the pressure work when
the right side is free, provided the pressure vanishes in the cells touching
that side. No constraint is imposed on the velocity values on the right. -/
theorem stokesQ1P0CartesianOutletPressureForm_eq_stencil
    {D : Opens V} {nx ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (Fin (nx + 1) × Fin (ny + 1)))
    (R : PoissonRectangleSideRefinement M)
    (P : Fin (nx + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (nx + 2) × Fin (ny + 2) => P z.1 z.2))
    {hx hy : ℝ}
    (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (p : Fin (nx + 1) × Fin (ny + 1) → ℝ) (hp : ∀ j, p (Fin.last nx, j) = 0)
    (v : Fin 2 → V → ℝ)
    (hleft : ∀ a j, v a (P 0 j) = 0)
    (hwall : ∀ a i, v a (P i 0) = 0 ∧ v a (P i (Fin.last (ny + 1))) = 0) :
    stokesPressureForm D (stokesRectanglePZeroExpansion M p)
      (WithLp.toLp 2 fun k => M.q1Interp (v k)) =
      ∑ i : Fin nx, ∑ j : Fin ny, ∑ a : Fin 2,
        q1p0CartesianPressureTranspose hx hy p (i, j) a *
          v a (P i.succ.castSucc j.succ.castSucc) := by
  classical
  let outlet : Set V := Set.range (P (Fin.last (nx + 1)))
  let w (a : Fin 2) (x : V) := if x ∈ outlet then 0 else v a x
  have hkeep (a : Fin 2) (i : Fin (nx + 2)) (j : Fin (ny + 2))
      (hi : i ≠ Fin.last (nx + 1)) : w a (P i j) = v a (P i j) := by
    unfold w
    rw [ite_eq_right]
    rintro ⟨j', he⟩
    have he' : (Fin.last (nx + 1), j') = (i, j) := hP he
    exact hi (congrArg Prod.fst he').symm
  have hright (a : Fin 2) (j : Fin (ny + 2)) : w a (P (Fin.last (nx + 1)) j) = 0 := by
    exact ite_eq_left ⟨j, rfl⟩
  have hl (a : Fin 2) (j : Fin (ny + 2)) : w a (P 0 j) = 0 := by
    unfold w
    split_ifs
    · rfl
    · exact hleft a j
  have hy' (a : Fin 2) (i : Fin (nx + 2)) :
      w a (P i 0) = 0 ∧ w a (P i (Fin.last (ny + 1))) = 0 := by
    unfold w
    simp [hwall]
  let U (g : Fin 2 → V → ℝ) : StokesVelocity D := WithLp.toLp 2 (fun k => M.q1Interp (g k))
  have hwork :
      stokesPressureForm D (stokesRectanglePZeroExpansion M p) (U v) =
      stokesPressureForm D (stokesRectanglePZeroExpansion M p) (U w) := by
    rw [stokesRectanglePZeroExpansion_apply]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
      stokesRectanglePressureBasis_pressureForm_eq_cellIntegral]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases c with ⟨i, j⟩
    by_cases hi : i = Fin.last nx
    · rw [hi, hp, zero_mul, zero_mul]
    · have hi₀ : i.castSucc ≠ Fin.last (nx + 1) := by
        intro h
        have h' := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at h'
        omega
      have hi₁ : i.succ ≠ Fin.last (nx + 1) := by
        have hip : i.val ≠ nx := fun he => hi (Fin.ext he)
        intro h
        have h' := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_last] at h'
        omega
      unfold U
      rw [stokesRectangleQ1_integral_divergence_eq_nodalFlux M R (i, j) v,
        stokesRectangleQ1_integral_divergence_eq_nodalFlux M R (i, j) w]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      fin_cases a <;>
        simp [PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd, hcorner,
          hkeep _ _ _ hi₀, hkeep _ _ _ hi₁]
  have hz (i : Fin nx) : i.succ.castSucc ≠ Fin.last (nx + 1) := by
    intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at h'
    omega
  calc
    _ = stokesPressureForm D (stokesRectanglePZeroExpansion M p) (U w) := hwork
    _ = _ := by
      simpa only [U, hkeep _ _ _ (hz _)] using
        stokesQ1P0CartesianPressureForm_eq_stencil M R P hw hh hcorner p w
          (fun a j => ⟨hl a j, hright a j⟩) hy'

end

end ElmanSilvesterWathen.Chapter03
