/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.SegmentDomainCompactness
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBoundaryBasics
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousCellRows
import NumlibSurface.ElmanSilvesterWathen.Chapter09.MixedPCD

/-! # Conservative pressure Green identity on an individual rectangular cell

The characteristic cell test is realized as a constant in the cell's
Sobolev space. It gives the total outward pressure transport and diffusion
flux, including the volume contribution from the wind divergence.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter06 EuclideanSpace MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" T "]" => volume.restrict (PoissonRectangle.cell T : Set V)
local notation "H₁[" T "]" => SobolevEuclidean 2 1 2 (PoissonRectangle.cell T)
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 (PoissonRectangle.cell T)
local notation "B[" T "]" => stokesRectangleCellBoundaryData T
local notation "tr[" T "]" => stokesRectangleCellTraceFamily T

private def cellOne (T : PoissonRectangle) : H₁[T] :=
  (SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 1) (p := 2) (B[T]).isBounded
    (contDiff_const : ContDiff ℝ ∞ (fun _ : V => (1 : ℝ)))).choose

private theorem fn_cellOne (T : PoissonRectangle) :
    fn (cellOne T) =ᵐ[μ[T]] (fun _ => (1 : ℝ)) :=
  (SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 1) (p := 2) (B[T]).isBounded
    (contDiff_const : ContDiff ℝ ∞ (fun _ : V => (1 : ℝ)))).choose_spec

private theorem cellOne_weakDeriv (T : PoissonRectangle) (i : Fin 2) :
    weakDeriv (cellOne T) (MultiIndexLE.single i) = 0 := by
  apply Lp.ext
  have h := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T.cell contDiffOn_const
    (fn_cellOne T) i
  filter_upwards [h, Lp.coeFn_zero (α := V) (E := ℝ) (p := 2) (μ := μ[T])] with x hx hz
  rw [hx, hz]
  simp

private theorem cellOne_gradFn (T : PoissonRectangle) :
    gradFn (cellOne T) =ᵐ[μ[T]] (fun _ => (0 : V)) := by
  have h (i : Fin 2) : (weakDeriv (cellOne T) (MultiIndexLE.single i) : V → ℝ) =ᵐ[μ[T]]
      (fun _ => (0 : ℝ)) := by
    rw [cellOne_weakDeriv]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply PiLp.ext
  intro i
  simp only [gradFn_apply, PiLp.zero_apply, hx i]

/-- The conservative volume expression tested against the unit cell pressure. -/
def pcdRectangleCellConservativeLoad (T : PoissonRectangle) (ν : ℝ) (W : V → V)
    (p : H₂[T]) : ℝ :=
  ν * (∫ x, (-sobolevLaplacianL T.cell p : Lp ℝ 2 μ[T]) x ∂μ[T]) +
    (∫ x, ⟪W x, gradFn (poissonH2ToH1 p) x⟫_ℝ ∂μ[T]) +
    (∫ x, EuclideanSpace.div W x * fn (poissonH2ToH1 p) x ∂μ[T])

/-- The physical outward Robin flux integrated over a whole cell side. -/
def pcdRectangleCellRobinSide (T : PoissonRectangle) (ν : ℝ) (W : V → V)
    (p : H₂[T]) (a : Fin 4) : ℝ :=
  ∫ x, pcdPressureRobinFlux (tr[T]) ν W p x ∂edgeMeasure
    (T.vertex (PoissonRectangle.edgeStart a)) (T.vertex (PoissonRectangle.edgeEnd a))

set_option maxHeartbeats 2600000 in
-- The cell unit test is constant in the volume and in its physical boundary trace.
/-- **Equations (9.35)–(9.37)** of [elman2014finite], before choosing an
interior numerical flux. For a physical rectangular cell the outward
Robin flux integrates to the conservative differential expression. The
wind and pressure may be defined on this cell alone. -/
theorem pcdRectangleCell_robinFlux_green (T : PoissonRectangle) (ν : ℝ)
    {W : V → V} (hW₀ : ContinuousOn W (closure (T.cell : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (T.cell : Set V)) (p : H₂[T]) :
    (∫ x, pcdPressureRobinFlux (tr[T]) ν W p x ∂(B[T]).σ) =
      pcdRectangleCellConservativeLoad T ν W p := by
  let u := poissonH2ToH1 p
  let c := cellOne T
  let w := closureWindLp (B[T]) hW₀
  have hD : Elliptic.dirichletForm T.cell u c = 0 := by
    rw [Elliptic.dirichletForm_apply_inner]
    simp [c, cellOne_weakDeriv]
  have hC₀ : convectionForm T.cell w c u = 0 := by
    rw [convectionForm_apply, ← integral_zero]
    exact integral_congr_ae ((cellOne_gradFn T).mono fun _ hx => by simp [c, hx])
  have hc : pcdPressureConservativeForm T.cell ν w u c = 0 := by
    rw [pcdPressureConservativeForm_apply, hD, hC₀, mul_zero, sub_zero]
  have htr : ((tr[T]).traceL 2 ENNReal.ofNat_ne_top c : V → ℝ) =ᵐ[(B[T]).σ]
      (fun _ => (1 : ℝ)) :=
    (tr[T]).traceL_ae_eq 2 ENNReal.ofNat_ne_top c _ (fn_cellOne T) continuousOn_const
  have hbd :
      (∫ x, pcdPressureRobinFlux (tr[T]) ν W p x * (tr[T]).traceL 2 ENNReal.ofNat_ne_top c x
        ∂(B[T]).σ) = ∫ x, pcdPressureRobinFlux (tr[T]) ν W p x ∂(B[T]).σ :=
    integral_congr_ae (htr.mono fun _ hx => by simp only [hx, mul_one])
  have hload : Elliptic.load T.cell (-sobolevLaplacianL T.cell p) c =
      ∫ x, (-sobolevLaplacianL T.cell p : Lp ℝ 2 μ[T]) x ∂μ[T] := by
    rw [Elliptic.load_apply]
    exact integral_congr_ae ((fn_cellOne T).mono fun x hx => by
      simp only [show fn c x = 1 from hx, mul_one])
  have hC₁ : convectionForm T.cell w u c =
      ∫ x, ⟪W x, gradFn u x⟫_ℝ ∂μ[T] := by
    rw [convectionForm_apply]
    apply integral_congr_ae
    filter_upwards [coeFn_closureWindLp (B[T]) hW₀, fn_cellOne T] with x hw hcx
    rw [show w x = W x from hw, show fn c x = 1 from hcx, mul_one]
  have hdiv :
      (∫ x, EuclideanSpace.div W x * fn u x * fn c x ∂μ[T]) =
        ∫ x, EuclideanSpace.div W x * fn u x ∂μ[T] :=
    integral_congr_ae ((fn_cellOne T).mono fun x hx => by
      simp only [show fn c x = 1 from hx, mul_one])
  have hne : (T.cell : Set V).Nonempty := by
    refine ⟨T.center, ?_⟩
    rw [T.mem_cell_iff_coords]
    intro i
    fin_cases i <;>
      dsimp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper, mem_Ioo] <;>
      constructor <;> linarith [T.width_pos, T.height_pos]
  have hd : SobolevEuclidean.HasSmoothDensity 2 2 T.cell :=
    Convex.hasSmoothDensity (B[T]).isBounded T.convex_cell hne ENNReal.ofNat_ne_top
  have h := pcdPressureOseen_green (tr[T]) hd hW₀ hW ν p c
  change pcdPressureConservativeForm T.cell ν w u c + _ =
    ν * Elliptic.load T.cell _ c + convectionForm T.cell w u c +
      (∫ x, EuclideanSpace.div W x * fn u x * fn c x ∂μ[T]) at h
  rwa [hc, zero_add, hbd, hload, hC₁, hdiv] at h

/-- The exact cell volume expression is the sum of the four physical boundary fluxes. -/
theorem pcdRectangleCell_robinSides_eq_volume (T : PoissonRectangle) (ν : ℝ)
    {W : V → V} (hW₀ : ContinuousOn W (closure (T.cell : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (T.cell : Set V)) (p : H₂[T]) :
    (∑ a : Fin 4, pcdRectangleCellRobinSide T ν W p a) =
      pcdRectangleCellConservativeLoad T ν W p := by
  let f := pcdPressureRobinFlux (tr[T]) ν W p
  let μ (a : Fin 4) := edgeMeasure
    (T.vertex (PoissonRectangle.edgeStart a)) (T.vertex (PoissonRectangle.edgeEnd a))
  have hf : Integrable f (B[T]).σ :=
    (memLp_pcdPressureRobinFlux (tr[T]) ν hW₀ p).integrable (by norm_num)
  have hμ : (B[T]).σ = ∑ a, μ a := stokesRectangleCellBoundaryData_measure_eq_sum_sides T
  rw [hμ] at hf
  have hsum := pcdRectangleCell_robinFlux_green T ν hW₀ hW p
  calc
    (∑ a : Fin 4, pcdRectangleCellRobinSide T ν W p a) =
        ∫ x, f x ∂(∑ a, μ a) :=
      (integral_finsetSum_measure (integrable_finsetSum_measure.mp hf)).symm
    _ = pcdRectangleCellConservativeLoad T ν W p := hμ ▸ hsum


end

end ElmanSilvesterWathen.Chapter09
