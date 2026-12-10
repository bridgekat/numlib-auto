/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementPressure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideMeans
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleQ1SideTrace
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleBounds

/-!
# Elman, Silvester and Wathen, Chapter 3: Cell fluxes of fitted Stokes velocities

A smooth representative on one cell identifies the integrated weak divergence with its signed
outward flux. For a fitted rectangular $Q_1$ velocity, the side fluxes use the physical endpoint
values. This material accompanies Chapter 3 of [elman2014finite].
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

open Chapter01

local notation "V" => FlowSpace 2

/-- The weak divergence integrated on a fitted rectangle is the sum
of the integrated coordinate derivatives of its smooth component
representatives on that rectangle. -/
theorem stokesRectangle_integral_divergence_of_cellRepresentative {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (i : I) (u : StokesVelocity Ω)
    (F : Fin 2 → V → ℝ) (hF : ∀ k, ContDiff ℝ 1 (F k))
    (hu : ∀ k, fn (u k) =ᵐ[volume.restrict ((M.cells i).cell : Set V)] F k) :
    (∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω u x) =
      ∑ k : Fin 2, ∫ x in ((M.cells i).cell : Set V),
        fderiv ℝ (F k) x (EuclideanSpace.single k 1) := by
  let T := (M.cells i).cell
  let μ := volume.restrict (T : Set V)
  let A := stokesRectangleElementPartition M
  let v : StokesVelocity T := stokesCellVelocityRestrict A i u
  have hvol : (stokesDivergence Ω u : V → ℝ) =ᵐ[μ] (stokesDivergence T v : V → ℝ) :=
    (stokesCellVelocityRestrict_divergence_ae A i u).symm
  let D (k : Fin 2) (x : V) := fderiv ℝ (F k) x (EuclideanSpace.single k 1)
  let d (k : Fin 2) := weakDeriv (v k) (MultiIndexLE.single k)
  have hD (k : Fin 2) : (d k : V → ℝ) =ᵐ[μ] D k := by
    have hr : fn (v k) =ᵐ[μ] F k := (fn_restrictL (M.cell_le i) (u k)).trans (hu k)
    exact Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T (hF k).contDiffOn hr k
  have hC (k : Fin 2) : Continuous (D k) :=
    ((hF k).continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
  have hbounded : Bornology.IsBounded (T : Set V) :=
    M.triangulation.isBounded.subset (M.cell_le i)
  have hInt (k : Fin 2) : Integrable (D k) μ :=
    memLp_one_iff_integrable.mp
      ((hC k).memLp_restrict_of_isCompact_closure hbounded.isCompact_closure)
  have hae : (stokesDivergence Ω u : V → ℝ) =ᵐ[μ] fun x => ∑ k : Fin 2, D k x := by
    refine hvol.trans ?_
    rw [stokesDivergence_apply]
    refine (Lp.coeFn_fun_finsetSum _ d).trans ?_
    filter_upwards [ae_all_iff.2 hD] with x hx
    exact Finset.sum_congr rfl fun k _ => hx k
  rw [integral_congr_ae hae]
  exact integral_finsetSum _ (fun k _ => hInt k)

/-- The integrated weak divergence of a fitted velocity with smooth cell
representatives is the signed sum of their normal-component side integrals. -/
theorem stokesRectangle_integral_divergence_eq_side_flux {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (i : I) (u : StokesVelocity Ω)
    (F : Fin 2 → V → ℝ) (hF : ∀ k, ContDiff ℝ 1 (F k))
    (hu : ∀ k, fn (u k) =ᵐ[volume.restrict ((M.cells i).cell : Set V)] F k) :
    (∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω u x) =
      ∑ a : Fin 4, poissonRectangleSideNormalSign a *
        ∫ x, F (![1, 0, 1, 0] a) x ∂poissonRectangleSideMeasure M (i, a) := by
  rw [stokesRectangle_integral_divergence_of_cellRepresentative M i u F hF hu]
  simp only [Fin.sum_univ_two]
  rw [poissonRectangle_integral_partial_eq_side_flux (M.cells i) 0 (hF 0),
    poissonRectangle_integral_partial_eq_side_flux (M.cells i) 1 (hF 1)]
  simp only [Fin.sum_univ_succ]
  simp [poissonRectangleSideMeasure, poissonRectangleSideNormalSign]
  ring

/-- The integrated weak divergence of the fitted nodal velocity is
the signed sum of side lengths times the means of its endpoint values. -/
theorem stokesRectangleQ1_integral_divergence_eq_nodalFlux {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (i : I) (v : Fin 2 → V → ℝ) :
    (∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω
      (WithLp.toLp 2 fun k => M.q1Interp (v k)) x) =
      ∑ a : Fin 4,
        let P := (M.cells i).vertex (PoissonRectangle.edgeStart a)
        let Q := (M.cells i).vertex (PoissonRectangle.edgeEnd a)
        let j := (![1, 0, 1, 0] : Fin 4 → Fin 2) a
        poissonRectangleSideNormalSign a * (‖Q - P‖ * ((v j P + v j Q) / 2)) := by
  let F (k : Fin 2) := (M.cells i).interpolate (v k)
  have hF (k : Fin 2) : ContDiff ℝ 1 (F k) := by
    obtain ⟨a, b, c, d, h⟩ :=
      Chapter06.poissonRectangle_interpolate_eq_rectangularQ1 (M.cells i) (v k)
    change ContDiff ℝ 1 ((M.cells i).interpolate (v k))
    rw [h]
    unfold Chapter06.rectangularQ1
    fun_prop
  rw [stokesRectangle_integral_divergence_eq_side_flux M i _ F hF
    (fun k => M.fn_q1Interp_on_cell (v k) i)]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  let j := (![1, 0, 1, 0] : Fin 4 → Fin 2) a
  have hTrace := poissonRectangleSideTrace_of_representative M R (i, a) (M.q1Interp (v j))
    (M.continuousOn_glued (v j)) (M.fn_q1Interp (v j))
  have hEq : M.glued (v j) =ᵐ[poissonRectangleSideMeasure M (i, a)] F j := by
    let P := (M.cells i).vertex (PoissonRectangle.edgeStart a)
    let Q := (M.cells i).vertex (PoissonRectangle.edgeEnd a)
    change M.glued (v j) =ᵐ[edgeMeasure P Q] F j
    exact (ae_mem_segment P Q).mono fun _ hx =>
      M.glued_on_cell (v j) i ((M.cells i).edge_subset_closure_cell a hx)
  exact (integral_congr_ae (hTrace.trans hEq)).symm.trans
    (poissonRectangle_q1Interp_side_integral M R (v j) (i, a))

end
end ElmanSilvesterWathen.Chapter03
