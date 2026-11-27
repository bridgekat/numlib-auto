/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Trace
import Numlib.Analysis.Sobolev.Boundary.Density
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickPhysicalFaceMeasure

/-! # The Sobolev trace and Green formulas on a physical Cartesian brick -/

namespace ElmanSilvesterWathen.Chapter03.StokesBrickCartesianCell

open Chapter01 EuclideanSpace Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "Side" => Fin 3 × Bool
variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {i : I}
  (C : StokesBrickCartesianCell M i)
local notation "K" => M.partition.cell i

set_option maxHeartbeats 1200000 in
-- Comparing the two integrals elaborates both the product and the Euclidean volume measures.
private theorem integral_div_eq_coordinateFlux (F : V → V)
    (hF : ContinuousOn F (closure (K : Set V)))
    (hd : ContDiffOnClosure ℝ 1 F (K : Set V)) :
    (∫ x in (K : Set V), EuclideanSpace.div F x) =
      ∑ a : Fin 3, ((∫ y in C.traceParameterBox a, F (C.tracePoint a true y) a) -
        ∫ y in C.traceParameterBox a, F (C.tracePoint a false y) a) := by
  obtain ⟨hDiff, _, G, hG, he⟩ := contDiffOnClosure_one_iff.1 hd
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  let lo := C.lower
  let hi := C.lower + C.width
  let U := Set.pi univ fun a => Ioo (lo a) (hi a)
  let f (a : Fin 3) (y : Fin 3 → ℝ) : ℝ := F (L y) a
  let d (a : Fin 3) (y : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (EuclideanSpace.proj a).comp ((G (L y)).comp L.toContinuousLinearMap)
  let q (y : Fin 3 → ℝ) : ℝ := ∑ a, d a y (Pi.single a 1)
  have hlt (a : Fin 3) : lo a < hi a := by
    change C.lower a < C.lower a + C.width a
    linarith only [C.width_pos a]
  have hpre : e ⁻¹' U = (K : Set V) := by
    rw [C.cell_eq]
    ext x
    change e x ∈ U ↔ x ∈ (axisBox lo hi : Set V)
    have hb : x ∈ (axisBox lo hi : Set V) ↔ ∀ a, x a ∈ Ioo (lo a) (hi a) := mem_axisBox
    rw [hb]
    simp [U, e]
  have hopen : MapsTo L U (K : Set V) := by
    intro y hy
    rw [← hpre]
    exact hy
  have hclosed : MapsTo L (Icc lo hi) (closure (K : Set V)) := by
    intro y hy
    rw [C.cell_eq, mem_closure_axisBox_iff _ _ hlt]
    exact fun a => ⟨hy.1 a, hy.2 a⟩
  have hf (a : Fin 3) : ContinuousOn (f a) (Icc lo hi) :=
    (EuclideanSpace.proj a).continuous.comp_continuousOn (hF.comp L.continuous.continuousOn hclosed)
  have hq : ContinuousOn q (Icc lo hi) := by
    unfold q
    refine continuousOn_finsetSum _ fun a _ => ?_
    change ContinuousOn (fun y => G (L y) (L (Pi.single a 1)) a) _
    exact (EuclideanSpace.proj a).continuous.comp_continuousOn
      ((hG.comp L.continuous.continuousOn hclosed).clm_apply continuousOn_const)
  have hd' (y : Fin 3 → ℝ) (hy : y ∈ U) (a : Fin 3) : HasFDerivAt (f a) (d a y) y := by
    have hx := hopen hy
    have h := ((hDiff.differentiableOn (by norm_num) (L y) hx).differentiableAt
      ((M.partition.cell i).isOpen.mem_nhds hx)).hasFDerivAt
    change HasFDerivAt ((EuclideanSpace.proj a) ∘ (F ∘ L)) _ y
    simpa only [d, he hx] using
      (EuclideanSpace.proj a).hasFDerivAt.comp y (h.comp y L.hasFDerivAt)
  have h := integral_divergence_of_hasFDerivAt_off_countable' lo hi (fun a => (hlt a).le)
    f d ∅ countable_empty hf (fun y hy a => hd' y hy.1 a)
    (hq.integrableOn_compact isCompact_Icc)
  have hmatch (y : Fin 3 → ℝ) (hy : y ∈ U) : EuclideanSpace.div F (L y) = q y := by
    unfold EuclideanSpace.div q
    apply Finset.sum_congr rfl
    intro a _
    change fderiv ℝ F (L y) (single a 1) a = G (L y) (L (Pi.single a 1)) a
    rw [he (hopen hy)]
    rfl
  calc
    _ = ∫ y in U, EuclideanSpace.div F (L y) := by
      rw [← hpre]
      exact (PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_preimage_emb
        e.measurableEmbedding (fun y => EuclideanSpace.div F (L y)) _
    _ = ∫ y in U, q y := setIntegral_congr_fun
      (MeasurableSet.pi (to_countable univ) (fun _ _ => measurableSet_Ioo)) hmatch
    _ = ∫ y in Icc lo hi, q y := by
      apply setIntegral_congr_set
      simpa only [U, volume_pi] using (Measure.univ_pi_Ioo_ae_eq_Icc (f := lo) (g := hi))
    _ = _ := by
      have hL (y : Fin 3 → ℝ) : L y = WithLp.toLp 2 y := rfl
      simpa only [q, f, hL, tracePoint, traceParameterBox, lo, hi, Pi.add_apply, Bool.false_eq_true,
        ite_true, ite_false, add_zero] using h

private theorem ae_mem_frontier_surfaceMeasure :
    ∀ᵐ x ∂C.surfaceMeasure, x ∈ frontier (K : Set V) := by
  rw [surfaceMeasure, ae_finsetSum_measure_iff]
  exact fun s _ => (C.ae_mem_relativeOpenFace s).mono fun _ hx =>
    C.relativeOpenFace_subset_frontier s hx

/-- On each face the boundary normal agrees almost everywhere with its coordinate normal. -/
theorem ae_outwardNormal_eq (s : Side) :
    C.outwardNormal =ᵐ[C.faceMeasure s] fun _ => faceNormal s :=
  (C.ae_mem_relativeOpenFace s).mono fun _ hx => C.outwardNormal_eq_faceNormal hx

private theorem integral_outwardNormal_eq_coordinateFlux (F : V → V)
    (hF : ContinuousOn F (closure (K : Set V))) :
    (∫ x, ⟪F x, C.outwardNormal x⟫_ℝ ∂C.surfaceMeasure) =
      ∑ a : Fin 3, ((∫ y in C.traceParameterBox a, F (C.tracePoint a true y) a) -
        ∫ y in C.traceParameterBox a, F (C.tracePoint a false y) a) := by
  have hcomp (a : Fin 3) : ContinuousOn (fun x => F x a) (closure (K : Set V)) :=
    (EuclideanSpace.proj a).continuous.comp_continuousOn hF
  have hnormal (s : Side) : (fun x => ⟪F x, C.outwardNormal x⟫_ℝ) =ᵐ[C.faceMeasure s]
      fun x => if s.2 then F x s.1 else -F x s.1 :=
    (C.ae_outwardNormal_eq s).mono fun x hx => by
      change ⟪F x, C.outwardNormal x⟫_ℝ = if s.2 then F x s.1 else -F x s.1
      rw [hx, faceNormal, EuclideanSpace.inner_single_right]
      rcases s with ⟨a, b⟩
      cases b <;> simp
  rw [surfaceMeasure, integral_finsetSum_measure, Fintype.sum_prod_type]
  · apply Finset.sum_congr rfl
    intro a _
    simp only [Fintype.sum_bool]
    rw [integral_congr_ae (hnormal (a, false)), integral_congr_ae (hnormal (a, true))]
    change (∫ x, F x a ∂C.faceMeasure (a, true)) +
      (∫ x, -F x a ∂C.faceMeasure (a, false)) = _
    rw [integral_neg, C.integral_faceMeasure_of_continuousOn (a, false) (hcomp a),
      C.integral_faceMeasure_of_continuousOn (a, true) (hcomp a)]
    rfl
  · intro s _
    apply Integrable.congr _ (hnormal s).symm
    rcases s with ⟨a, b⟩
    cases b
    · exact (C.integrable_faceMeasure_of_continuousOn (a, false) (hcomp a)).neg
    · exact C.integrable_faceMeasure_of_continuousOn (a, true) (hcomp a)

/-- Physical area and normal on the six faces satisfy classical Gauss–Green on the brick. -/
def boundaryData : BoundaryData K where
  σ := C.surfaceMeasure
  ν := C.outwardNormal
  isBounded := M.bounded.subset (M.partition.cell_le i)
  isFiniteMeasure := inferInstance
  measure_compl_frontier := ae_iff.1 C.ae_mem_frontier_surfaceMeasure
  aestronglyMeasurable_ν := by
    rw [surfaceMeasure]
    exact aestronglyMeasurable_finsetSum_measure fun s _ =>
      aestronglyMeasurable_const.congr (C.ae_outwardNormal_eq s).symm
  ae_norm_ν := by
    rw [surfaceMeasure, ae_finsetSum_measure_iff]
    exact fun s _ => (C.ae_outwardNormal_eq s).mono fun x hx =>
      (congrArg norm hx).trans (norm_faceNormal s)
  integral_div_eq F hF hd := (C.integral_div_eq_coordinateFlux F hF hd).trans
    (C.integral_outwardNormal_eq_coordinateFlux F hF).symm

/-- The boundary measure is the sum of the six physical face area measures. -/
theorem boundaryData_measure : C.boundaryData.σ = ∑ s : Side, C.faceMeasure s := rfl

/-- The boundary normal agrees with the outward coordinate normal on each face. -/
theorem boundaryData_normal_ae_eq (s : Side) :
    C.boundaryData.ν =ᵐ[C.faceMeasure s] fun _ => faceNormal s :=
  C.ae_outwardNormal_eq s

private theorem hasTransversalField : C.boundaryData.HasTransversalField := by
  let w (x : V) : V := WithLp.toLp 2 (fun a =>
    (2 / C.width a) * (x a - (C.lower a + C.width a / 2)))
  have hw : ContDiff ℝ 1 w := by
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
    change ContDiff ℝ 1 (L ∘ fun x : V => fun a =>
      (2 / C.width a) * (x a - (C.lower a + C.width a / 2)))
    exact L.contDiff.comp (contDiff_pi.2 fun a =>
      (contDiff_const.mul (((EuclideanSpace.proj a : V →L[ℝ] ℝ).contDiff).sub contDiff_const)))
  obtain ⟨r, hr⟩ := (M.bounded.subset (M.partition.cell_le i)).closure.subset_closedBall (0 : V)
  let χ : ContDiffBump (0 : V) := ⟨max r 0 + 1, max r 0 + 2, by positivity, by linarith⟩
  refine ⟨fun x => χ x • w x, χ.contDiff.smul hw, χ.hasCompactSupport.smul_right, ?_⟩
  change ∀ᵐ x ∂C.surfaceMeasure, 1 ≤ ⟪χ x • w x, C.outwardNormal x⟫_ℝ
  rw [surfaceMeasure, ae_finsetSum_measure_iff]
  intro s _
  refine (C.ae_mem_relativeOpenFace s).mono fun x hx => ?_
  have hχ : χ x = 1 := χ.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (by linarith [le_max_left r 0])
      (hr (C.relativeOpenFace_subset_frontier s hx).1))
  rw [hχ, one_smul, C.outwardNormal_eq_faceNormal hx, faceNormal,
    EuclideanSpace.inner_single_right]
  have hx' := hx.1
  rcases s with ⟨a, b⟩
  change 1 ≤ ((if b then (1 : ℝ) else -1) * ((2 / C.width a) *
    (x a - (C.lower a + C.width a / 2))))
  rw [hx']
  cases b <;> simp only [faceEndpoint, Bool.false_eq_true, ite_true, ite_false, add_zero] <;>
    ring_nf <;> simp [(C.width_pos a).ne']

include C in
private theorem cell_convex : Convex ℝ (K : Set V) := by
  rw [C.cell_eq]
  exact convex_axisBox _ _

include C in
private theorem cell_nonempty : (K : Set V).Nonempty := by
  rw [C.cell_eq]
  refine ⟨WithLp.toLp 2 (fun a => C.lower a + C.width a / 2), mem_axisBox.2 fun a => ?_⟩
  change C.lower a < C.lower a + C.width a / 2 ∧
    C.lower a + C.width a / 2 < C.lower a + C.width a
  constructor <;> linarith only [C.width_pos a]

/-- The physical Cartesian brick has its Sobolev trace family for all finite exponents.
Its Green formulas use the actual six face measures and signed coordinate normals. -/
def traceFamily : C.boundaryData.TraceFamily :=
  C.boundaryData.traceFamily C.hasTransversalField
    (fun _ _ hp =>
      Convex.hasSmoothDensity C.boundaryData.isBounded C.cell_convex C.cell_nonempty hp)
    (fun _ _ hp =>
      Convex.hasUniformSmoothDensity C.boundaryData.isBounded C.cell_convex C.cell_nonempty hp)

/-- Restrict the physical Sobolev trace to any of the six faces. -/
def faceTraceL (s : Side) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    SobolevEuclidean 3 1 p K →L[ℝ] Lp ℝ p (C.faceMeasure s) :=
  (Lp.monoMeasureL (C.faceMeasure_le_surfaceMeasure s)).comp (C.traceFamily.traceL p hp)

/-- A continuous representative restricts to the physical face almost everywhere in area. -/
theorem faceTraceL_ae_eq_of_continuousOn (s : Side) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : SobolevEuclidean 3 1 p K) {f : V → ℝ}
    (hu : SobolevMultiIndex.fn u =ᵐ[volume.restrict (K : Set V)] f)
    (hf : ContinuousOn f (closure (K : Set V))) :
    (C.faceTraceL s p hp u : V → ℝ) =ᵐ[C.faceMeasure s] f := by
  exact (Lp.coeFn_monoMeasureL (C.faceMeasure_le_surfaceMeasure s)
    (C.traceFamily.traceL p hp u)).trans
    ((C.traceFamily.traceL_ae_eq p hp u f hu hf).filter_mono
      (ae_mono (C.faceMeasure_le_surfaceMeasure s)))

/-- Integrating the physical $H^1$ trace recovers the existing weak integrated face moment. -/
theorem integral_faceTraceL_eq_integratedTraceL (a : Fin 3) (upper : Bool)
    (u : SobolevEuclidean 3 1 2 K) :
    (∫ x, C.faceTraceL (a, upper) 2 (by norm_num) u x ∂C.faceMeasure (a, upper)) =
      C.integratedTraceL a upper u := by
  let μ := C.faceMeasure (a, upper)
  let T := C.faceTraceL (a, upper) 2 (by norm_num)
  have h₁ : MemLp (fun _ : V => (1 : ℝ)) 2 μ := memLp_const 1
  let v₁ := h₁.toLp (fun _ : V => (1 : ℝ))
  have hi : Continuous fun v : SobolevEuclidean 3 1 2 K => ∫ x, T v x ∂μ := by
    have hc := (continuous_integral_mul_prod (μ := μ) 2 2).comp
      (T.continuous.prodMk (continuous_const (y := v₁)))
    apply hc.congr
    intro v
    apply integral_congr_ae
    exact h₁.coeFn_toLp.mono fun x hx => by
      change T v x * v₁ x = T v x
      rw [show v₁ x = 1 from hx, mul_one]
  have hd : SobolevEuclidean.HasSmoothDensity 3 2 K :=
    Convex.hasSmoothDensity C.boundaryData.isBounded C.cell_convex C.cell_nonempty (by norm_num)
  refine hd.dense_smoothRestrictions.induction ?_ (isClosed_eq hi
    (C.integratedTraceL a upper).continuous) u
  intro v hv
  obtain ⟨f, hf, _, hfv⟩ := SobolevEuclidean.exists_contDiff_of_mem_smoothRestrictions hv
  have ht := C.faceTraceL_ae_eq_of_continuousOn (a, upper) (by norm_num) v hfv
    hf.continuous.continuousOn
  calc
    (∫ x, T v x ∂μ) = ∫ x, f x ∂μ := integral_congr_ae ht
    _ = ∫ y in C.traceParameterBox a, f (C.tracePoint a upper y) :=
      C.integral_faceMeasure_of_continuousOn (a, upper) hf.continuous.continuousOn
    _ = C.integratedTraceL a upper v :=
      (C.integratedTraceL_eq_of_smooth a upper v (hf.of_le (by simp)) hfv).symm

end

end ElmanSilvesterWathen.Chapter03.StokesBrickCartesianCell
