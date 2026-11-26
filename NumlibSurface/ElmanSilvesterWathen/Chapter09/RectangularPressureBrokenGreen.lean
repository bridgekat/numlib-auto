/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.RectangularPressureCellFlux

/-! # Physical Green rows for broken pressure tests

The conservative Green identity admits arbitrary cellwise Sobolev tests,
so it supplies the face and volume moments needed by the discontinuous
affine pressure element.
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

private def rectangleArclength (T : PoissonRectangle) (a : Fin 4) : Measure V :=
  edgeMeasure (T.vertex (PoissonRectangle.edgeStart a)) (T.vertex (PoissonRectangle.edgeEnd a))

/-- The outward pressure Robin flux paired with the trace of a cell test on one side. -/
def pcdRectanglePressureSideRobinPairing (T : PoissonRectangle) (ν : ℝ) (W : V → V)
    (p : H₂[T]) (v : H₁[T]) (a : Fin 4) : ℝ :=
  ∫ x, pcdPressureRobinFlux (tr[T]) ν W p x *
    (tr[T]).traceL 2 ENNReal.ofNat_ne_top v x ∂rectangleArclength T a

/-- The conservative strong differential expression paired against a weak cell test. -/
def pcdRectanglePressureVolumePairing (T : PoissonRectangle) (ν : ℝ) {W : V → V}
    (hW₀ : ContinuousOn W (closure (T.cell : Set V))) (p : H₂[T]) (v : H₁[T]) : ℝ :=
  ν * Elliptic.load T.cell (-sobolevLaplacianL T.cell p) v +
    convectionForm T.cell (closureWindLp (B[T]) hW₀) (poissonH2ToH1 p) v +
    ∫ x, EuclideanSpace.div W x * fn (poissonH2ToH1 p) x * fn v x ∂μ[T]

set_option maxHeartbeats 1400000 in
-- The boundary integral decomposes into the physical whole-side measures.
/-- The raw Robin terms and the conservative weak volume form give the
strong differential expression tested against any cellwise H¹ pressure. -/
theorem pcdRectanglePressure_conservativeGreen_bySides (T : PoissonRectangle) (ν : ℝ)
    {W : V → V} (hW₀ : ContinuousOn W (closure (T.cell : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (T.cell : Set V)) (p : H₂[T]) (v : H₁[T]) :
    pcdPressureConservativeForm T.cell ν (closureWindLp (B[T]) hW₀) (poissonH2ToH1 p) v +
      (∑ a : Fin 4, pcdRectanglePressureSideRobinPairing T ν W p v a) =
      pcdRectanglePressureVolumePairing T ν hW₀ p v := by
  have hne : (T.cell : Set V).Nonempty := by
    refine ⟨T.center, ?_⟩
    rw [T.mem_cell_iff_coords]
    intro i
    fin_cases i <;>
      dsimp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper, mem_Ioo] <;>
      constructor <;> linarith [T.width_pos, T.height_pos]
  have hd : SobolevEuclidean.HasSmoothDensity 2 2 T.cell :=
    Convex.hasSmoothDensity (B[T]).isBounded T.convex_cell hne ENNReal.ofNat_ne_top
  let tv := (tr[T]).traceL 2 ENNReal.ofNat_ne_top v
  let f (x : V) := pcdPressureRobinFlux (tr[T]) ν W p x * tv x
  have hf : Integrable f (B[T]).σ :=
    (memLp_pcdPressureRobinFlux (tr[T]) ν hW₀ p).integrable_mul (Lp.memLp tv)
  have hμ : (B[T]).σ = ∑ a : Fin 4, rectangleArclength T a :=
    stokesRectangleCellBoundaryData_measure_eq_sum_sides T
  rw [hμ] at hf
  have hsplit : (∫ x, f x ∂(B[T]).σ) =
      ∑ a : Fin 4, pcdRectanglePressureSideRobinPairing T ν W p v a := by
    rw [hμ]
    exact integral_finsetSum_measure (integrable_finsetSum_measure.mp hf)
  have h := pcdPressureOseen_green (tr[T]) hd hW₀ hW ν p v
  change pcdPressureConservativeForm T.cell ν (closureWindLp (B[T]) hW₀)
    (poissonH2ToH1 p) v + (∫ x, f x ∂(B[T]).σ) = pcdRectanglePressureVolumePairing T ν hW₀ p v at h
  exact hsplit ▸ h

/-- The centered affine test polynomial used by the physical discontinuous pressure basis. -/
def pcdRectangleAffinePressureShape (T : PoissonRectangle) (b : Fin 3) : V → ℝ :=
  stokesRectPMinusOneShape (T.coordLower 0, T.coordLower 1) T.width T.height b

private theorem affinePressureShape_smooth (T : PoissonRectangle) (b : Fin 3) :
    ContDiff ℝ ∞ (pcdRectangleAffinePressureShape T b) := by
  fin_cases b
  · exact contDiff_const
  · change ContDiff ℝ ∞ (fun x : V => 2 * (x 0 - T.coordLower 0) / T.width - 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : V => 2 * (x 1 - T.coordLower 1) / T.height - 1)
    fun_prop

/-- The physical discontinuous pressure basis polynomial realized in the
weak H² space of its own rectangle. -/
def pcdRectangleAffinePressureTest (T : PoissonRectangle) (b : Fin 3) : H₂[T] :=
  (SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 2) (p := 2) (B[T]).isBounded
    (affinePressureShape_smooth T b)).choose

/-- The weak cell representative agrees almost everywhere with the physical polynomial. -/
theorem fn_pcdRectangleAffinePressureTest (T : PoissonRectangle) (b : Fin 3) :
    fn (pcdRectangleAffinePressureTest T b) =ᵐ[μ[T]] pcdRectangleAffinePressureShape T b :=
  (SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 2) (p := 2) (B[T]).isBounded
    (affinePressureShape_smooth T b)).choose_spec

/-- The cellwise Sobolev realization represents exactly the same pressure
basis as the global zero-extended physical affine element. -/
theorem pcdRectangleAffinePressureTest_ae_eq_basis {D : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh D I) (i : I) (b : Fin 3) :
    fn (pcdRectangleAffinePressureTest (M.cells i) b) =ᵐ[μ[M.cells i]]
      (stokesRectPhysicalPressureBasis M i b : V → ℝ) := by
  apply (fn_pcdRectangleAffinePressureTest (M.cells i) b).trans
  have h := ae_restrict_of_ae_restrict_of_subset (M.cell_le i)
    (stokesRectPhysicalPressureBasis_ae M i b)
  filter_upwards [h, ae_restrict_mem (M.cells i).cell.isOpen.measurableSet] with x hx hxmem
  symm
  simpa only [indicator_of_mem hxmem, pcdRectangleAffinePressureShape] using hx

end

end ElmanSilvesterWathen.Chapter09
