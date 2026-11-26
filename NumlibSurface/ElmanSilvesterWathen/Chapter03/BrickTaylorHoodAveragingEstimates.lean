/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodNodalAveraging
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPhysicalTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateEnergy

/-! # Physical local estimates for incident-cell brick averaging -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff

noncomputable section

local notation "V" => FlowSpace 3
local notation "H[" U "]" => SobolevEuclidean 3 1 2 U

variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I}

local notation "U₀" => stokesZeroBoundaryVelocity Ω
local notation "B" => (Fin 3 → Fin 3)
local notation "K[" e "]" => M.partition.cell e
local notation "m[" e "]" => volume.restrict (K[e] : Set V)

namespace StokesBrickCartesianCell

variable {i j : I} (C : StokesBrickCartesianCell M i)

/-- The tangential Lebesgue measure of the physical face parameter box. -/
theorem traceParameterBox_area (a : Fin 3) :
    volume.real (C.traceParameterBox a) = C.traceArea a := by
  unfold traceParameterBox Measure.real
  rw [Real.volume_Icc_pi_toReal]
  · simp only [Function.comp_apply, Pi.add_apply, add_sub_cancel_left]
    apply mul_left_cancel₀ (C.width_pos a).ne'
    rw [C.width_mul_traceArea, C.volumeReal_eq]
    exact (Fin.prod_univ_succAbove C.width a).symm
  · intro k
    change C.lower (a.succAbove k) ≤ C.lower (a.succAbove k) + C.width (a.succAbove k)
    linarith only [C.width_pos (a.succAbove k)]

/-- The face parameterization uses the closed physical side intervals. -/
theorem tracePoint_mem_intervals (a : Fin 3) (upper : Bool) {y : Fin 2 → ℝ}
    (hy : y ∈ C.traceParameterBox a) (k : Fin 3) :
    C.tracePoint a upper y k ∈ Icc (C.lower k) (C.lower k + C.width k) := by
  by_cases h : k = a
  · subst k
    change (a.insertNth (α := fun _ : Fin 3 => ℝ)
      (C.lower a + if upper then C.width a else 0) y) a ∈ _
    rw [Fin.insertNth_apply_same]
    cases upper <;> simp [(C.width_pos a).le]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
    change (a.insertNth (α := fun _ : Fin 3 => ℝ)
      (C.lower a + if upper then C.width a else 0) y) (a.succAbove l) ∈ _
    rw [Fin.insertNth_apply_succAbove]
    exact ⟨hy.1 l, hy.2 l⟩

private theorem tracePoint_unitCoord_mem (a : Fin 3) (upper : Bool) {y : Fin 2 → ℝ}
    (hy : y ∈ C.traceParameterBox a) (k : Fin 3) :
    stokesBrickUnitCoordinates C.lower C.width (C.tracePoint a upper y) k ∈ Icc (0 : ℝ) 1 := by
  have h := C.tracePoint_mem_intervals a upper hy k
  change 0 ≤ (C.tracePoint a upper y k - C.lower k) / C.width k ∧
    (C.tracePoint a upper y k - C.lower k) / C.width k ≤ 1
  exact ⟨div_nonneg (sub_nonneg.2 h.1) (C.width_pos k).le,
    (div_le_iff₀ (C.width_pos k)).2 (by linarith only [h.2])⟩

private theorem continuous_tracePoint (a : Fin 3) (upper : Bool) :
    Continuous (C.tracePoint a upper) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  change Continuous (L ∘ fun y : Fin 2 → ℝ =>
    a.insertNth (C.lower a + if upper then C.width a else 0) y)
  exact L.continuous.comp (continuous_const.finInsertNth a continuous_id)

private theorem nodalPolynomial_abs_le (c : B → ℝ) (x : V)
    (hx : ∀ k, stokesBrickUnitCoordinates C.lower C.width x k ∈ Icc (0 : ℝ) 1) :
    |C.nodalPolynomial c x| ≤ ∑ b : B, |c b| := by
  calc
    _ ≤ ∑ b, |c b * stokesUnitBrickQ2Shape b (stokesBrickUnitCoordinates C.lower C.width x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (stokesUnitBrickQ2Shape_abs_le b _ hx)
        (abs_nonneg (c b))).trans_eq (mul_one _)

/-- A physical face integral of a local polynomial is bounded by face area
times the sum of the absolute local coefficients. -/
theorem nodalPolynomial_trace_abs_le (a : Fin 3) (upper : Bool) (c : B → ℝ) :
    |∫ y in C.traceParameterBox a, C.nodalPolynomial c (C.tracePoint a upper y)| ≤
      C.traceArea a * ∑ b : B, |c b| := by
  let f := C.nodalPolynomial c ∘ C.tracePoint a upper
  have hf : Continuous f := (C.nodalPolynomial_contDiff c).continuous.comp
    (C.continuous_tracePoint a upper)
  have hi : IntegrableOn f (C.traceParameterBox a) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  calc
    _ ≤ ∫ y in C.traceParameterBox a, |f y| := by
      simpa only [Real.norm_eq_abs, f, Function.comp_apply] using
        (norm_integral_le_integral_norm (μ := volume.restrict (C.traceParameterBox a)) f)
    _ ≤ ∫ _y in C.traceParameterBox a, ∑ b : B, |c b| := by
      apply setIntegral_mono_on hi.abs (continuous_const.continuousOn.integrableOn_compact
        isCompact_Icc) measurableSet_Icc
      intro y hy
      exact C.nodalPolynomial_abs_le c _ (C.tracePoint_unitCoord_mem a upper hy)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, C.traceParameterBox_area]

private theorem nodalPolynomial_partial (c : B → ℝ) (x : V) (a : Fin 3) :
    fderiv ℝ (C.nodalPolynomial c) x (single a 1) =
      ∑ b : B, c b * fderiv ℝ (stokesUnitBrickQ2Shape b ∘
        stokesBrickUnitCoordinates C.lower C.width) x (single a 1) := by
  let f (b : B) := stokesUnitBrickQ2Shape b ∘ stokesBrickUnitCoordinates C.lower C.width
  have hd (b : B) : DifferentiableAt ℝ (f b) x :=
    (stokesBrickScaledQ2Shape_contDiff _ _ b).differentiable (by norm_num) x
  change fderiv ℝ (fun y => ∑ b : B, c b * f b y) x (single a 1) = _
  rw [fderiv_fun_sum (fun b _ => (hd b).const_mul _), sum_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [fderiv_const_mul (hd b), smul_apply, smul_eq_mul]

/-- The local polynomial derivative is controlled by the sum of absolute coefficients. -/
theorem nodalPolynomial_partial_abs_le {h : ℝ} (hh : 0 < h)
    (hw : ∀ a, h ≤ C.width a) (c : B → ℝ) {x : V} (hx : x ∈ (K[i] : Set V)) (a : Fin 3) :
    |fderiv ℝ (C.nodalPolynomial c) x (single a 1)| ≤ (4 / h) * ∑ b : B, |c b| := by
  rw [C.nodalPolynomial_partial]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [abs_mul, mul_comm (4 / h)]
  exact mul_le_mul_of_nonneg_left
    (stokesBrickScaledQ2Shape_partial_abs_le _ _ hh hw b x (C.unitCoord_mem hx) a) (abs_nonneg _)

/-- Neighboring physical means differ by at most the two centered trace estimates.
The squared area factor leaves the normal weak derivatives on the original cells. -/
theorem cellMean_jump_sq_mul_area_le (D : StokesBrickCartesianCell M j) (a : Fin 3)
    (hn : C.lower a + C.width a = D.lower a)
    (hl : ∀ k ≠ a, C.lower k = D.lower k) (hw : ∀ k ≠ a, C.width k = D.width k)
    (u : U₀) (k : Fin 3) :
    (C.traceArea a * (stokesBrickGlobalCellMeanL M i (u.val k) -
      stokesBrickGlobalCellMeanL M j (u.val k))) ^ 2 ≤
      2 * (volume.real (K[i] : Set V) *
        ‖weakDeriv (stokesBrickCellRestrictL M i (u.val k)) (MultiIndexLE.single a)‖ ^ 2 +
      volume.real (K[j] : Set V) *
        ‖weakDeriv (stokesBrickCellRestrictL M j (u.val k)) (MultiIndexLE.single a)‖ ^ 2) := by
  let v := stokesBrickCellRestrictL M i (u.val k)
  let w := stokesBrickCellRestrictL M j (u.val k)
  have he := C.globalIntegratedTraceL_eq_of_matching D a hn hl hw u k
  change C.integratedTraceL a true v = D.integratedTraceL a false w at he
  have ha : D.traceArea a = C.traceArea a :=
    Finset.prod_congr rfl fun l h => (hw l (Finset.mem_erase.mp h).1).symm
  have hv := C.integratedTrace_sub_mean_sq_le a true v
  have hw' := D.integratedTrace_sub_mean_sq_le a false w
  rw [ha, ← he] at hw'
  change (C.traceArea a * (stokesBrickCellMeanL M i v - stokesBrickCellMeanL M j w)) ^ 2 ≤ _
  nlinarith [sq_nonneg ((C.integratedTraceL a true v - C.traceArea a * stokesBrickCellMeanL M i v) +
    (C.integratedTraceL a true v - C.traceArea a * stokesBrickCellMeanL M j w))]

/-- A homogeneous exterior face directly controls the adjacent physical cell mean. -/
theorem cellMean_sq_mul_area_le_of_frontier (a : Fin 3) (upper : Bool)
    (hb : ∀ y ∈ C.traceParameterBox a, C.tracePoint a upper y ∈ frontier (Ω : Set V))
    (u : U₀) (k : Fin 3) :
    (C.traceArea a * stokesBrickGlobalCellMeanL M i (u.val k)) ^ 2 ≤
      volume.real (K[i] : Set V) *
        ‖weakDeriv (stokesBrickCellRestrictL M i (u.val k)) (MultiIndexLE.single a)‖ ^ 2 := by
  let v := stokesBrickCellRestrictL M i (u.val k)
  have hz := C.globalIntegratedTraceL_eq_zero_of_frontier a upper hb u k
  change C.integratedTraceL a upper v = 0 at hz
  have h := C.integratedTrace_sub_mean_sq_le a upper v
  change (C.traceArea a * stokesBrickCellMeanL M i v) ^ 2 ≤ _
  simpa only [hz, zero_sub, neg_sq] using h

end StokesBrickCartesianCell

/-- Sum of absolute differences between the actual local Q₂ coefficients
and the physical mean of the brick. -/
def stokesBrickQ2AveragingDiscrepancy (i : I) (v : H[Ω]) : ℝ :=
  ∑ b : B, |stokesBrickQ2AveragingCoefficient M i v b - stokesBrickGlobalCellMeanL M i v|

namespace StokesBrickCartesianCell

variable {i : I} (C : StokesBrickCartesianCell M i) [Finite I]

local notation "Q" u => stokesBrickQ2VelocityAveragingL M u
local notation "R[" v "]" => stokesBrickCellRestrictL M i v
local notation "δ[" v "]" => stokesBrickQ2AveragingDiscrepancy (M := M) i v

set_option maxHeartbeats 2200000 in
-- Center the polynomial before differentiating its coefficients.
/-- The squared local gradient component of the actual averaged velocity is
bounded by the squared nodal discrepancy with the physical inverse-length factor. -/
theorem averaging_partial_sq_le {h : ℝ} (hh : 0 < h) (hw : ∀ a, h ≤ C.width a)
    (u : U₀) (k a : Fin 3) :
    ‖weakDeriv R[(Q u).val k] (MultiIndexLE.single a)‖ ^ 2 ≤
      volume.real (K[i] : Set V) * ((4 / h) * δ[u.val k]) ^ 2 := by
  let c := stokesBrickQ2AveragingCoefficient M i (u.val k)
  let s := stokesBrickGlobalCellMeanL M i (u.val k)
  let v := R[(Q u).val k]
  have he : fn v =ᵐ[m[i]] C.nodalPolynomial c :=
    (SobolevMultiIndex.fn_restrictL (M.partition.cell_le i) _).trans (C.velocityAveraging_ae_eq u k)
  have hd := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn (K[i])
    (C.nodalPolynomial_contDiff c).contDiffOn he a
  have hcenter : C.nodalPolynomial (fun b => c b - s) = fun x => C.nodalPolynomial c x - s :=
    funext (C.nodalPolynomial_sub_const c s)
  have hdcenter (x : V) :
      fderiv ℝ (C.nodalPolynomial (fun b => c b - s)) x = fderiv ℝ (C.nodalPolynomial c) x := by
    rw [hcenter]
    have hdiff := (C.nodalPolynomial_contDiff c).differentiable (by norm_num) x
    exact (hdiff.hasFDerivAt.sub_const s).fderiv
  let D := weakDeriv v (MultiIndexLE.single a)
  let _ : IsFiniteMeasure (m[i]) :=
    isFiniteMeasure_restrict.2 ((M.bounded.subset (M.partition.cell_le i)).measure_lt_top.ne)
  have hpoint : ∀ᵐ x ∂m[i], D x ^ 2 ≤ ((4 / h) * δ[u.val k]) ^ 2 := by
    filter_upwards [hd, ae_restrict_mem (K[i]).isOpen.measurableSet] with x hx hxK
    change D x = _ at hx
    rw [hx, ← hdcenter x, ← sq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (by unfold stokesBrickQ2AveragingDiscrepancy; positivity)).2
    exact C.nodalPolynomial_partial_abs_le hh hw _ hxK a
  change ‖D‖ ^ 2 ≤ _
  rw [L2.norm_sq_eq_integral_sq]
  exact (integral_mono_ae (Lp.memLp D).integrable_sq (integrable_const _) hpoint).trans_eq
    (by rw [setIntegral_const, smul_eq_mul])

/-- The physical facet integral of the actual interpolation error has the
volume-scaled input derivative and area-scaled nodal discrepancy bounds. -/
theorem averaging_traceResidual_sq_le (u : U₀) (k a : Fin 3) (upper : Bool) :
    (C.globalIntegratedTraceL a upper (u.val k - (Q u).val k)) ^ 2 ≤
      2 * (volume.real (K[i] : Set V) * ‖weakDeriv R[u.val k] (MultiIndexLE.single a)‖ ^ 2 +
        C.traceArea a ^ 2 * δ[u.val k] ^ 2) := by
  let c := stokesBrickQ2AveragingCoefficient M i (u.val k)
  let s := stokesBrickGlobalCellMeanL M i (u.val k)
  let tr := C.globalIntegratedTraceL a upper
  let q := (Q u).val k
  have hu := C.integratedTrace_sub_mean_sq_le a upper R[u.val k]
  change (tr (u.val k) - C.traceArea a * s) ^ 2 ≤ _ at hu
  have he : fn R[q] =ᵐ[m[i]] C.nodalPolynomial c :=
    (SobolevMultiIndex.fn_restrictL (M.partition.cell_le i) q).trans (C.velocityAveraging_ae_eq u k)
  have hq : tr q = ∫ y in C.traceParameterBox a, C.nodalPolynomial c (C.tracePoint a upper y) :=
    C.integratedTraceL_eq_of_smooth a upper _ (C.nodalPolynomial_contDiff c) he
  have hint : IntegrableOn (fun y => C.nodalPolynomial c (C.tracePoint a upper y))
      (C.traceParameterBox a) :=
    ((C.nodalPolynomial_contDiff c).continuous.comp (C.continuous_tracePoint a upper))
      |>.continuousOn.integrableOn_compact isCompact_Icc
  have hi : IntegrableOn (fun _ : Fin 2 → ℝ => s) (C.traceParameterBox a) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hcenter : tr q - C.traceArea a * s =
      ∫ y in C.traceParameterBox a, C.nodalPolynomial (fun b => c b - s) (C.tracePoint a upper y) :=
    calc
      _ = (∫ y in C.traceParameterBox a, C.nodalPolynomial c (C.tracePoint a upper y)) -
          ∫ _y in C.traceParameterBox a, s := by
        rw [hq, setIntegral_const, smul_eq_mul, C.traceParameterBox_area]
      _ = _ := by rw [← integral_sub hint hi]; simp only [C.nodalPolynomial_sub_const]
  have hqBound := C.nodalPolynomial_trace_abs_le a upper (fun b => c b - s)
  rw [← hcenter] at hqBound
  have hqSq : (tr q - C.traceArea a * s) ^ 2 ≤ C.traceArea a ^ 2 * δ[u.val k] ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    have hn : 0 ≤ δ[u.val k] := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (C.traceArea_pos a).le hn)).2 hqBound
  change (tr (u.val k - q)) ^ 2 ≤ _
  rw [map_sub]
  nlinarith [sq_nonneg ((tr (u.val k) - C.traceArea a * s) + (tr q - C.traceArea a * s))]

end StokesBrickCartesianCell
end
end ElmanSilvesterWathen.Chapter03
