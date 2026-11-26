/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodIntegratedTrace

/-! # Physical interpretation and matching of the integrated brick traces -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff

noncomputable section

local notation "V" => FlowSpace 3
local notation "H[" U "]" => SobolevEuclidean 3 1 2 U

namespace StokesBrickCartesianCell

variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {i j : I}
  (C : StokesBrickCartesianCell M i)

local notation "K[" e "]" => M.partition.cell e
local notation "m[" e "]" => volume.restrict (M.partition.cell e : Set V)
local notation "mΩ" => volume.restrict (Ω : Set V)

/-- The two physical tangential intervals of the selected brick face. -/
def traceParameterBox (a : Fin 3) : Set (Fin 2 → ℝ) :=
  Icc (C.lower ∘ a.succAbove) ((C.lower + C.width) ∘ a.succAbove)

/-- Insert the physical normal coordinate of the selected face. -/
def tracePoint (a : Fin 3) (upper : Bool) (y : Fin 2 → ℝ) : V :=
  WithLp.toLp 2 (a.insertNth (C.lower a + if upper then C.width a else 0) y)

set_option maxHeartbeats 1900000 in
-- Use the box divergence theorem with exactly one nonzero component.
private theorem classical_partial_integral (a : Fin 3) {g : V → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ x in (K[i] : Set V), fderiv ℝ g x (single a 1)) =
      (∫ y in C.traceParameterBox a, g (C.tracePoint a true y)) -
        ∫ y in C.traceParameterBox a, g (C.tracePoint a false y) := by
  classical
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  let ylo := C.lower
  let yhi := C.lower + C.width
  let f (k : Fin 3) : (Fin 3 → ℝ) → ℝ := if k = a then g ∘ L else 0
  let d (k : Fin 3) (y : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    if k = a then (fderiv ℝ g (L y)).comp L.toContinuousLinearMap else 0
  let q : (Fin 3 → ℝ) → ℝ := fun y => fderiv ℝ g (L y) (single a 1)
  have hcont : Continuous q :=
    ((hg.continuous_fderiv (by norm_num)).comp L.continuous).clm_apply continuous_const
  have hsum (y : Fin 3 → ℝ) : ∑ k, d k y (Pi.single k 1) = q y := by
    rw [Finset.sum_eq_single a]
    · simp only [d, ite_eq_left rfl, ContinuousLinearMap.comp_apply, q]
      rfl
    · intro k _ hk
      simp [d, hk]
    · simp
  have hf (k : Fin 3) : Continuous (f k) := by
    by_cases hk : k = a
    · simpa only [f, ite_eq_left hk] using hg.continuous.comp L.continuous
    · rw [show f k = 0 by simp [f, hk]]
      exact continuous_const
  have hd (y : Fin 3 → ℝ) (k : Fin 3) : HasFDerivAt (f k) (d k y) y := by
    by_cases hk : k = a
    · simp only [f, d, ite_eq_left hk]
      exact (hg.differentiable (by norm_num) (L y)).hasFDerivAt.comp y L.hasFDerivAt
    · simp only [f, d, ite_eq_right hk]
      exact hasFDerivAt_const 0 y
  have hle : ylo ≤ yhi := fun k => by
    change C.lower k ≤ C.lower k + C.width k
    linarith only [C.width_pos k]
  have hint : IntegrableOn (fun y => ∑ k, d k y (Pi.single k 1)) (Icc ylo yhi) := by
    simp only [hsum]
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have h := integral_divergence_of_hasFDerivAt_off_countable' ylo yhi hle f d ∅
    countable_empty (fun k => (hf k).continuousOn) (fun y _ k => hd y k) hint
  simp only [hsum] at h
  rw [Finset.sum_eq_single a] at h
  · have hpre : e ⁻¹' (Set.pi univ fun k => Ioo (ylo k) (yhi k)) = (K[i] : Set V) := by
      rw [C.cell_eq]
      ext x
      have hb : x ∈ (axisBox ylo yhi : Set V) ↔ ∀ k, x k ∈ Ioo (ylo k) (yhi k) := mem_axisBox
      rw [hb]
      simp [e]
    calc
      _ = ∫ y in Set.pi univ (fun k => Ioo (ylo k) (yhi k)), q y := by
        rw [← hpre]
        exact (PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_preimage_emb
          e.measurableEmbedding q _
      _ = ∫ y in Icc ylo yhi, q y := by
        apply setIntegral_congr_set
        simpa only [volume_pi] using
          (Measure.univ_pi_Ioo_ae_eq_Icc (f := ylo) (g := yhi))
      _ = _ := by
        simp only [f, ite_eq_left rfl, Function.comp_apply] at h
        have hL (y : Fin 3 → ℝ) : L y = WithLp.toLp 2 y := rfl
        simpa only [hL, tracePoint, traceParameterBox, ylo, yhi, Pi.add_apply, Bool.false_eq_true,
          ite_true, ite_false, add_zero] using h
  · intro k _ hk
    simp [f, hk]
  · simp

private theorem traceWeight_deriv (a : Fin 3) (upper : Bool) (x : V) :
    HasFDerivAt (C.traceWeight a upper)
      ((C.width a)⁻¹ • (EuclideanSpace.proj a : V →L[ℝ] ℝ)) x := by
  have h := ((EuclideanSpace.proj a : V →L[ℝ] ℝ).hasFDerivAt (x := x)).sub_const
    (C.lower a)
  convert (h.const_smul (C.width a)⁻¹).sub_const (if upper then 0 else 1) using 1
  funext y
  change (y a - C.lower a) / C.width a - (if upper then 0 else 1) =
    (C.width a)⁻¹ * (y a - C.lower a) - (if upper then 0 else 1)
  rw [div_eq_inv_mul]

private theorem traceWeight_at_point (a : Fin 3) (upper side : Bool) (y : Fin 2 → ℝ) :
    C.traceWeight a upper (C.tracePoint a side y) =
      (if side then 1 else 0) - if upper then 0 else 1 := by
  change ((a.insertNth (α := fun _ : Fin 3 => ℝ) (C.lower a + if side then C.width a else 0) y) a -
    C.lower a) /
    C.width a - (if upper then 0 else 1) = _
  rw [Fin.insertNth_apply_same, add_sub_cancel_left]
  cases side <;> simp [div_self (C.width_pos a).ne']

set_option maxHeartbeats 1700000 in
-- The endpoint weight selects exactly one of the two physical face integrals.
/-- The weak integrated trace agrees with the classical physical face
integral of a smooth representative on the actual brick. -/
theorem integratedTraceL_eq_of_smooth (a : Fin 3) (upper : Bool) (u : H[K[i]])
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) (hu : fn u =ᵐ[m[i]] f) :
    C.integratedTraceL a upper u = ∫ y in C.traceParameterBox a, f (C.tracePoint a upper y) := by
  let g (x : V) := C.traceWeight a upper x * f x
  have hw : ContDiff ℝ 1 (C.traceWeight a upper) := by
    unfold traceWeight stokesBrickUnitCoordinates
    fun_prop
  have hg : ContDiff ℝ 1 g := hw.mul hf
  have hd := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn (K[i]) hf.contDiffOn hu a
  have hderiv (x : V) : fderiv ℝ g x (single a 1) =
      (C.width a)⁻¹ * f x + C.traceWeight a upper x * fderiv ℝ f x (single a 1) := by
    have hx := (C.traceWeight_deriv a upper x).mul
      ((hf.differentiable (by norm_num) x).hasFDerivAt)
    change HasFDerivAt g _ x at hx
    rw [hx.fderiv]
    simp [add_comm, mul_comm]
  have hK := (M.bounded.subset (M.partition.cell_le i)).isCompact_closure
  have h₀ : IntegrableOn (fun x => (C.width a)⁻¹ * f x) (K[i] : Set V) :=
    ((hf.continuous.continuousOn.integrableOn_compact hK).mono_set subset_closure).const_mul _
  have hcont : Continuous (fun x => C.traceWeight a upper x * fderiv ℝ f x (single a 1)) :=
    hw.continuous.mul ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have h₁ : IntegrableOn
      (fun x => C.traceWeight a upper x * fderiv ℝ f x (single a 1)) (K[i] : Set V) :=
    (hcont.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hweight : (∫ x in (K[i] : Set V), C.traceWeight a upper x *
        weakDeriv u (MultiIndexLE.single a) x) =
        ∫ x in (K[i] : Set V), C.traceWeight a upper x * fderiv ℝ f x (single a 1) :=
    integral_congr_ae (hd.mono fun x hx => congrArg (C.traceWeight a upper x * ·) hx)
  rw [C.integratedTraceL_apply, integral_congr_ae hu, hweight, ← integral_const_mul,
    ← integral_add h₀ h₁]
  change (∫ x in (K[i] : Set V), _) = _
  simp_rw [← hderiv]
  rw [C.classical_partial_integral a hg]
  cases upper <;> simp [g, C.traceWeight_at_point, integral_neg]

/-- The physical face interpretation for a smooth representative of a global field. -/
theorem globalIntegratedTraceL_eq_of_smooth (a : Fin 3) (upper : Bool) (u : H[Ω])
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) (hu : fn u =ᵐ[mΩ] f) :
    C.globalIntegratedTraceL a upper u =
      ∫ y in C.traceParameterBox a, f (C.tracePoint a upper y) := by
  apply C.integratedTraceL_eq_of_smooth a upper _ hf
  exact (SobolevMultiIndex.fn_restrictL (M.partition.cell_le i) u).trans
    (ae_mono (Measure.restrict_mono (M.partition.cell_le i) le_rfl) hu)

/-- The difference of the two global unsigned traces is the weak partial
integral on the physical cell. -/
theorem globalIntegratedTrace_sub_eq_integral_partial (a : Fin 3) (u : H[Ω]) :
    C.globalIntegratedTraceL a true u - C.globalIntegratedTraceL a false u =
      ∫ x in (K[i] : Set V), weakDeriv u (MultiIndexLE.single a) x := by
  rw [globalIntegratedTraceL, globalIntegratedTraceL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, C.integratedTrace_sub_eq_integral_partial]
  exact integral_congr_ae (SobolevMultiIndex.weakDeriv_restrictL (M.partition.cell_le i) u _)

/-- Actual weak Gauss–Green on a Cartesian brick for every global Sobolev velocity. -/
theorem integral_divergence_eq_faceTraces (v : StokesVelocity Ω) :
    (∫ x in (K[i] : Set V), stokesDivergence Ω v x) =
      ∑ a : Fin 3, (C.globalIntegratedTraceL a true (v a) -
        C.globalIntegratedTraceL a false (v a)) := by
  let d (a : Fin 3) := weakDeriv (v a) (MultiIndexLE.single a)
  let _ : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 M.bounded.measure_lt_top.ne
  have hm : m[i] ≤ mΩ := Measure.restrict_mono (M.partition.cell_le i) le_rfl
  rw [stokesDivergence_apply]
  simp_rw [C.globalIntegratedTrace_sub_eq_integral_partial]
  change (∫ x in (K[i] : Set V), (∑ a, d a) x) = ∑ a, ∫ x in (K[i] : Set V), d a x
  calc
    _ = ∫ x in (K[i] : Set V), ∑ a, d a x :=
      integral_congr_ae (ae_mono hm (Lp.coeFn_fun_finsetSum Finset.univ d))
    _ = _ := integral_finsetSum Finset.univ fun a _ =>
      ((Lp.memLp (d a)).integrable (by norm_num)).mono_measure hm

local notation "U" => stokesZeroBoundaryVelocity Ω

/-- Two cells with the same physical face give the same integrated trace
of each component of a global homogeneous field. -/
theorem globalIntegratedTraceL_eq_of_matching (D : StokesBrickCartesianCell M j) (a : Fin 3)
    (hn : C.lower a + C.width a = D.lower a)
    (hl : ∀ k ≠ a, C.lower k = D.lower k) (hw : ∀ k ≠ a, C.width k = D.width k)
    (u : U) (k : Fin 3) :
    C.globalIntegratedTraceL a true (u.val k) = D.globalIntegratedTraceL a false (u.val k) := by
  let S : Set U := {v |
    C.globalIntegratedTraceL a true (v.val k) = D.globalIntegratedTraceL a false (v.val k)}
  have hc : Continuous (fun v : U => v.val k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
  have hs : IsClosed S := isClosed_eq ((C.globalIntegratedTraceL a true).continuous.comp hc)
    ((D.globalIntegratedTraceL a false).continuous.comp hc)
  apply hs.closure_subset_iff.mpr ?_ (dense_stokesSmoothZeroBoundaryVelocities Ω u)
  intro v hv
  obtain ⟨f, hcont, hf, _⟩ := stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω v hv
  change C.globalIntegratedTraceL a true (v.val k) = D.globalIntegratedTraceL a false (v.val k)
  rw [C.globalIntegratedTraceL_eq_of_smooth a true _ (hcont k) (hf k),
    D.globalIntegratedTraceL_eq_of_smooth a false _ (hcont k) (hf k)]
  have hp : C.traceParameterBox a = D.traceParameterBox a := by
    have h₀ : C.lower ∘ a.succAbove = D.lower ∘ a.succAbove :=
      funext fun l => hl _ (Fin.succAbove_ne _ _)
    have h₁ : (C.lower + C.width) ∘ a.succAbove = (D.lower + D.width) ∘ a.succAbove := by
      funext l
      change C.lower (a.succAbove l) + C.width (a.succAbove l) =
        D.lower (a.succAbove l) + D.width (a.succAbove l)
      rw [hl _ (Fin.succAbove_ne _ _), hw _ (Fin.succAbove_ne _ _)]
    rw [traceParameterBox, traceParameterBox, h₀, h₁]
  rw [hp]
  simp only [tracePoint, Bool.false_eq_true, ite_true, ite_false, add_zero, hn]

/-- Every homogeneous component has zero integrated trace on a face in the
exterior frontier. -/
theorem globalIntegratedTraceL_eq_zero_of_frontier (a : Fin 3) (upper : Bool)
    (hb : ∀ y ∈ C.traceParameterBox a, C.tracePoint a upper y ∈ frontier (Ω : Set V))
    (u : U) (k : Fin 3) : C.globalIntegratedTraceL a upper (u.val k) = 0 := by
  let S : Set U := {v | C.globalIntegratedTraceL a upper (v.val k) = 0}
  have hc : Continuous (fun v : U => v.val k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
  have hs : IsClosed S :=
    isClosed_eq ((C.globalIntegratedTraceL a upper).continuous.comp hc) continuous_const
  apply hs.closure_subset_iff.mpr ?_ (dense_stokesSmoothZeroBoundaryVelocities Ω u)
  intro v hv
  obtain ⟨f, hcont, hf, hz⟩ := stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω v hv
  change C.globalIntegratedTraceL a upper (v.val k) = 0
  rw [C.globalIntegratedTraceL_eq_of_smooth a upper _ (hcont k) (hf k)]
  calc
    _ = ∫ _ : Fin 2 → ℝ in C.traceParameterBox a, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Icc fun y hy => hz k (hb y hy)
    _ = _ := integral_zero _ _

end StokesBrickCartesianCell
end
end ElmanSilvesterWathen.Chapter03
