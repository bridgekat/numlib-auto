/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section03
import Numlib.Analysis.Sobolev.Poincare
import Numlib.Analysis.Sobolev.Boundary.ContDiffDomain
import Numlib.Analysis.Sobolev.Boundary.PolygonTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section04
import Numlib.Geometry.Euclidean.TriangleShape
import Numlib.Analysis.Matrix.OperatorNorm
import Numlib.FiniteElement.Interpolation

/-!
# Poisson Galerkin approximation in the energy norm

For conforming Poisson trial and test spaces, the Galerkin error is orthogonal to the
discrete test functions in the gradient pairing. This yields an attained best approximation
property in the energy seminorm and the full Sobolev-norm estimate when the exact and
discrete essential traces agree and the gradient controls the homogeneous norm.

## Main results

* Definitions 1.1 and 1.4, `ElmanSilvesterWathen.Chapter01.definition_1_1` and
  `ElmanSilvesterWathen.Chapter01.definition_1_4`, identify the $L^2$ and $H^1$ norms.
* Lemmas 1.2 and 1.5 give the Poincaré–Friedrichs and trace estimates. Proposition 1.6
  gives norm equivalence on the zero essential-trace space, and `weakPoisson_existsUnique`
  gives existence and uniqueness for admissible mixed data. The trace and compact
  inclusion used in the mixed inequality are supplied on bounded $C^1$ domains
  and triangulated polygons without slits.
* The remark after Lemma 1.5, `ElmanSilvesterWathen.Chapter01.noL2BoundaryTraceBound`,
  rules out a volume $L^2$ bound for the surface trace, even on restrictions of smooth fields.
* Definitions 1.8 and 1.9 record the $H^2$ norm and homogeneous $H^2$ regularity.
* In §1.5.1, Lemma 1.11 transfers the local P₁ gradient error to the reference
  triangle. Proposition 1.14 proves the area bounds in terms of the minimum
  angle, and Definition 1.15 records the angle condition for a mesh family.
* The reference Bramble–Hilbert estimate and the second-derivative affine
  transfer give a local interpolation rate with explicit angle dependence.

## Deviations from the source

* **Lemma 1.2 and Proposition 1.6** (correction). In the mixed case the constant depends
  on the domain and the essential boundary part. The enclosing-square bound applies
  in the full Dirichlet estimate for an axis-aligned square.
* **Definition 1.9** (reading). The regularity bound uses the homogeneous boundary
  problem because its right-hand side depends only on the interior source.
* **Lemmas 1.12 and 1.13** (partial). The proved bounds use the $L^2$ norm of the
  Hessian as a bilinear operator. The affine scaling in this norm has squared
  factor $2h_T^4/|T|$. The top-order multi-index estimate with the book's mixed
  derivative convention and its coefficient $18$ is tracked separately.

## Not formalized

* Trace and compact inclusion for general bounded Lipschitz domains, the formal
  counterexample to the printed mixed-boundary constant, global interpolation
  and Galerkin rates, and a posteriori estimates are pending.
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace
open SobolevMultiIndex

namespace ElmanSilvesterWathen.Chapter01

variable {n : ℕ} {Ω : Opens (FlowSpace n)}
set_option hygiene false in
local notation "H" => SobolevEuclidean n 1 2 Ω

/-- The scalar pairing in **Definition 1.1** of [elman2014finite] is the real
$L^2(\Omega)$ inner product. -/
theorem poissonL2_inner (u v : poissonL2 Ω) :
    ⟪u, v⟫_ℝ = ∫ x in (Ω : Set (FlowSpace n)), u x * v x :=
  L2.inner_eq_integral_mul u v

/-- **Definition 1.1** of [elman2014finite]. The vector $L^2$ inner product integrates
the pointwise dot product. Its induced squared norm is the sum of the component
squared $L^2$ norms. -/
theorem definition_1_1 {d : ℕ} (u v : WithLp 2 (Fin d → poissonL2 Ω)) :
    ⟪u, v⟫_ℝ = (∫ x in (Ω : Set (FlowSpace n)), ∑ i : Fin d, u i x * v i x) ∧
      ‖u‖ = Real.sqrt ⟪u, u⟫_ℝ ∧ ‖u‖ ^ 2 = ∑ i : Fin d, ‖u i‖ ^ 2 := by
  refine ⟨?_, ?_, PiLp.norm_sq_eq_of_L2 _ u⟩
  swap
  · rw [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm]
  rw [PiLp.inner_apply, integral_finsetSum Finset.univ]
  · exact Finset.sum_congr rfl fun i _ => poissonL2_inner (u i) (v i)
  · intro i _
    simpa [RCLike.inner_apply, mul_comm] using L2.integrable_inner (𝕜 := ℝ) (u i) (v i)

/-- The $H^1$ inner product from **Definition 1.4**, equation (1.62), of
[elman2014finite] is the sum of the $L^2$ pairing and the gradient pairing. -/
theorem poissonH1_inner (u v : H) :
    ⟪u, v⟫_ℝ = ⟪fnL ℝ _ 1 2 Ω volume u, fnL ℝ _ 1 2 Ω volume v⟫_ℝ +
      Elliptic.dirichletForm Ω u v := by
  rw [Submodule.coe_inner, PiLp.inner_apply, MultiIndexLE.sum_univ_one,
    Elliptic.dirichletForm_apply_inner]
  rfl

/-- **Definition 1.4**, equation (1.63), of [elman2014finite]. The squared $H^1$
norm is the sum of the squared $L^2$ norm and the squared gradient norm. -/
theorem definition_1_4 (u : H) :
    ‖u‖ ^ 2 = ‖fnL ℝ _ 1 2 Ω volume u‖ ^ 2 + gradNorm u ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, poissonH1_inner, real_inner_self_eq_norm_sq,
    Elliptic.dirichletForm_self_eq_gradNorm_sq]

/-- **Lemma 1.5** of [elman2014finite]. On a domain equipped with a trace family for
its surface measure, the $L^2$ boundary trace is bounded by the $H^1$ norm. -/
theorem lemma_1_5 {B : BoundaryData Ω} (T : B.TraceFamily) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : H, ‖T.traceL 2 ENNReal.ofNat_ne_top v‖ ≤ C * ‖v‖ := by
  let trace := T.traceL 2 ENNReal.ofNat_ne_top
  exact ⟨‖trace‖ + 1, by positivity, fun v =>
    (trace.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))⟩

/-- The trace estimate of Lemma 1.5 on a bounded $C^1$ domain, with its surface measure. -/
theorem lemma_1_5_contDiffDomain {d : ℕ} {U : Opens (FlowSpace (d + 1))}
    (hU : IsContDiffDomain 1 (U : Set (FlowSpace (d + 1))))
    (hb : Bornology.IsBounded (U : Set (FlowSpace (d + 1)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ v,
      ‖(hU.traceFamily hb).traceL 2 ENNReal.ofNat_ne_top v‖ ≤ C * ‖v‖ :=
  lemma_1_5 (hU.traceFamily hb)

/-- The trace estimate of Lemma 1.5 on a triangulated polygon without slits. -/
theorem lemma_1_5_triangulation {U : Opens (FlowSpace 2)} (T : Triangulation U)
    (hI : T.InteriorEdgesSubset) :
    ∃ C : ℝ, 0 < C ∧ ∀ v,
      ‖(T.traceFamily hI).traceL 2 ENNReal.ofNat_ne_top v‖ ≤ C * ‖v‖ :=
  lemma_1_5 (T.traceFamily hI)

private theorem exists_smooth_small_volume_norm_trace_one {B : BoundaryData Ω} (T : B.TraceFamily)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : FlowSpace n → ℝ) (v : H), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      fn v =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] f ∧
      ‖fnL ℝ _ 1 2 Ω volume v‖ < ε ∧
      (T.traceL 2 ENNReal.ofNat_ne_top v : FlowSpace n → ℝ) =ᵐ[B.σ] 1 := by
  let μ := (volume : Measure (FlowSpace n)).restrict (Ω : Set (FlowSpace n))
  have hfront : μ (frontier (Ω : Set (FlowSpace n))) = 0 := by
    rw [Measure.restrict_apply isClosed_frontier.measurableSet, frontier,
      Ω.isOpen.interior_eq, Set.sdiff_inter_self, measure_empty]
  obtain ⟨U, hFU, hU, hUμ⟩ := (frontier (Ω : Set (FlowSpace n))).exists_isOpen_lt_of_lt
    (μ := μ) (ENNReal.ofReal (ε ^ 2)) (by rw [hfront]; positivity)
  have hcompact : IsCompact (frontier (Ω : Set (FlowSpace n))) :=
    B.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨f, hf, hf₁, hfs, hf01⟩ := hcompact.exists_contDiff_eqOn_one hU hFU
  have hf' : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hfH : MemSobolevMultiIndex (EuclideanSpace.basisFun (Fin n) ℝ).toBasis f 1 2 Ω volume :=
    (hf'.contDiffOn.contDiffOnClosure Ω.isOpen).memSobolevMultiIndex_of_isBounded Ω B.isBounded 2
  obtain ⟨v, hv⟩ := hfH.exists_sobolevMultiIndex
  refine ⟨f, v, hf, hv, ?_, (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top v f hv
    hf.continuous.continuousOn).trans (B.ae_mem_frontier.mono fun x hx => hf₁ hx)⟩
  have hfsmall : (∫ x, f x ^ 2 ∂μ) ≤ (μ U).toReal := by
    have hUfin := hUμ.ne_top
    have hi : Integrable (U.indicator (fun _ : FlowSpace n => (1 : ℝ))) μ :=
      (integrable_indicator_iff hU.measurableSet).2 (integrableOn_const hUfin)
    calc
      (∫ x, f x ^ 2 ∂μ) ≤ ∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂μ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg (f x)) hi
        exact Filter.Eventually.of_forall fun x => by
          by_cases hx : x ∈ U
          · rw [indicator_of_mem hx]
            nlinarith [(hf01 x).1, (hf01 x).2, mul_nonneg (hf01 x).1 (sub_nonneg.2 (hf01 x).2)]
          · rw [indicator_of_notMem hx]
            have hf₀ : f x = 0 := Function.notMem_support.mp
              (fun hs => hx (hfs (subset_tsupport _ hs)))
            simp [hf₀]
      _ = (μ U).toReal := by
        rw [integral_indicator hU.measurableSet, setIntegral_const]
        simp [Measure.real]
  have hnorm : ‖fnL ℝ _ 1 2 Ω volume v‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [L2.norm_sq_eq_integral_sq]
    exact integral_congr_ae (hv.mono fun x hx => congrArg (fun a : ℝ => a ^ 2) hx)
  have hlt : (μ U).toReal < ε ^ 2 := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg ε)] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hUμ
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp
    (hnorm.le.trans_lt (hfsmall.trans_lt hlt))

/-- The remark after **Lemma 1.5** of [elman2014finite]. A nonzero surface trace
cannot be bounded by the volume $L^2$ norm, even on restrictions of smooth ambient
functions. Smooth cutoffs equal to one on the frontier can be supported in open
neighborhoods of arbitrarily small interior volume. -/
theorem noL2BoundaryTraceBound {B : BoundaryData Ω} (T : B.TraceFamily) (hσ : B.σ ≠ 0) :
    ¬ ∃ C : ℝ, ∀ (f : FlowSpace n → ℝ) (v : H), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      fn v =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] f →
      ‖T.traceL 2 ENNReal.ofNat_ne_top v‖ ≤ C * ‖fnL ℝ _ 1 2 Ω volume v‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨_, v₀, _, _, _, htrace₀⟩ := exists_smooth_small_volume_norm_trace_one T zero_lt_one
  let t := T.traceL 2 ENNReal.ofNat_ne_top v₀
  have ht : 0 < ‖t‖ := by
    apply norm_pos_iff.mpr
    intro ht
    have hzero := Lp.eq_zero_iff_ae_eq_zero.mp ht
    have : Filter.NeBot (ae B.σ) := ae_neBot.mpr hσ
    obtain ⟨x, hx⟩ := (htrace₀.symm.trans hzero).exists
    exact one_ne_zero hx
  have hd : 0 < |C| + 1 := by positivity
  obtain ⟨f, v, hf, hv, hsmall, htrace⟩ :=
    exists_smooth_small_volume_norm_trace_one T (div_pos ht hd)
  have he : T.traceL 2 ENNReal.ofNat_ne_top v = t := Lp.ext (htrace.trans htrace₀.symm)
  refine (not_lt_of_ge (hC f v hf hv)) ?_
  rw [he]
  calc
    C * ‖fnL ℝ _ 1 2 Ω volume v‖ ≤ (|C| + 1) * ‖fnL ℝ _ 1 2 Ω volume v‖ :=
      mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (norm_nonneg _)
    _ < ‖t‖ := (lt_div_iff₀' hd).mp hsmall

/-- There is no continuous linear map from volume $L^2$ to surface $L^2$ that
agrees with classical restriction on smooth functions. -/
theorem noContinuousL2BoundaryTrace {B : BoundaryData Ω} (T : B.TraceFamily) (hσ : B.σ ≠ 0) :
    ¬ ∃ S : poissonL2 Ω →L[ℝ] Lp ℝ 2 B.σ,
      ∀ (f : FlowSpace n → ℝ) (v : H), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
        fn v =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] f →
        S (fnL ℝ _ 1 2 Ω volume v) = T.traceL 2 ENNReal.ofNat_ne_top v := by
  rintro ⟨S, hS⟩
  apply noL2BoundaryTraceBound T hσ
  refine ⟨‖S‖, fun f v hf hv => ?_⟩
  rw [← hS f v hf hv]
  exact S.le_opNorm _

/-- **Definition 1.8** of [elman2014finite]. The squared $H^2$ norm is the squared
$H^1$ norm plus the sum of squared norms of the weak derivatives with multi-index
of order two. Each mixed derivative occurs once. -/
theorem definition_1_8 (u : SobolevEuclidean n 2 2 Ω) :
    ‖u‖ ^ 2 = ‖toLowerOrder ℝ _ 2 Ω volume (by decide : 1 ≤ 2) u‖ ^ 2 +
      ∑ α : MultiIndexEq (Fin n) 2, ‖topDeriv u α‖ ^ 2 := by
  have h := norm_rpow_eq_norm_toLowerOrder_rpow_add (p := 2) ENNReal.ofNat_ne_top u
  have htwo (x : ℝ) : x ^ (2 : ℝ≥0∞).toReal = x ^ (2 : ℕ) := by
    rw [ENNReal.toReal_ofNat]
    exact Real.rpow_natCast x 2
  simp only [htwo, topSeminorm_apply] at h
  rw [PiLp.norm_sq_eq_of_L2] at h
  exact h

/-- **Definition 1.9** of [elman2014finite]. For fixed homogeneous Dirichlet and
Neumann conditions, every $L^2$ source admits a weak solution in $H^2$ with its
$H^2$ norm bounded by a uniform constant times the $L^2$ norm of the source.
The estimate is for the homogeneous boundary problem, since a zero source forces
the estimated solution to be zero. -/
def definition_1_9 {σD σN : Measure (FlowSpace n)}
    (traceD : H →L[ℝ] Lp ℝ 2 σD) (traceN : H →L[ℝ] Lp ℝ 2 σN) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : poissonL2 Ω, ∃ u : SobolevEuclidean n 2 2 Ω,
    isWeakPoissonSolution Ω traceD traceN 0 0 f
      (toLowerOrder ℝ _ 2 Ω volume (by decide : 1 ≤ 2) u) ∧ ‖u‖ ≤ C * ‖f‖

/-- **Lemma 1.2** of [elman2014finite], the full Dirichlet case. If the planar domain is
contained in a coordinate slab of width $b-a$, then the $L^2$ norm of every function
in $H^1_0(\Omega)$ is at most $(b-a)$ times its gradient norm. Here $H^1_0$ is the
closure of smooth compactly supported test functions. An axis-aligned enclosing square
gives such a slab of the same width. -/
theorem lemma_1_2_dirichlet {Ω : Opens (FlowSpace 2)} {a b : ℝ} (hab : a ≤ b)
    (hΩ : (Ω : Set (FlowSpace 2)) ⊆ EuclideanSpace.slab 1 a b)
    (u : SobolevEuclideanZero 2 1 2 Ω) :
    ‖fnL ℝ _ 1 2 Ω volume (u : SobolevEuclidean 2 1 2 Ω)‖ ≤
      (b - a) * gradNorm (u : SobolevEuclidean 2 1 2 Ω) :=
  (SobolevEuclideanZero.norm_fnL_le_of_subset_slab ENNReal.ofNat_ne_top hab hΩ u).trans
    (mul_le_mul_of_nonneg_left (norm_weakDeriv_single_le_gradNorm _ _) (sub_nonneg.mpr hab))

/-! ### Logarithmic cutoff for the mixed-boundary constant -/

section LogarithmicCutoff

open Metric
open scoped Topology

private theorem radial_inv_sq_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ x in {x : FlowSpace 2 | ‖x‖ ∈ Ioo a b}, (‖x‖ ^ 2)⁻¹) =
      (2 * (volume : Measure (FlowSpace 2)).real (ball 0 1)) * Real.log (b / a) := by
  have hmeas : MeasurableSet {x : FlowSpace 2 | ‖x‖ ∈ Ioo a b} :=
    measurable_norm measurableSet_Ioo
  rw [← integral_indicator hmeas]
  have e : ({x : FlowSpace 2 | ‖x‖ ∈ Ioo a b}).indicator (fun x => (‖x‖ ^ 2)⁻¹) =
      fun x => (Ioo a b).indicator (fun r => (r ^ 2)⁻¹) ‖x‖ := by
    funext x
    by_cases hx : ‖x‖ ∈ Ioo a b
    · rw [indicator_of_mem (show x ∈ {x : FlowSpace 2 | ‖x‖ ∈ Ioo a b} from hx),
        indicator_of_mem hx]
    · rw [indicator_of_notMem (show x ∉ {x : FlowSpace 2 | ‖x‖ ∈ Ioo a b} from hx),
        indicator_of_notMem hx]
  rw [e, integral_fun_norm_addHaar (μ := volume), finrank_euclideanSpace_fin]
  have hsub : Ioo a b ⊆ Ioi 0 := fun _ hx => ha.trans hx.1
  have er : (fun y : ℝ => y ^ (2 - 1 : ℕ) • (Ioo a b).indicator (fun r => (r ^ 2)⁻¹) y) =
      (Ioo a b).indicator (fun r => r⁻¹) := by
    funext y
    by_cases hy : y ∈ Ioo a b
    · have hy0 : y ≠ 0 := (hsub hy).ne'
      simp only [indicator_of_mem hy, show 2 - 1 = 1 by decide, pow_one, smul_eq_mul]
      field_simp
    · simp [indicator_of_notMem hy]
  rw [er, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr hsub, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le,
    integral_inv_of_pos ha (ha.trans hab)]
  norm_num [nsmul_eq_mul, smul_eq_mul, mul_assoc]

/-- The smooth logarithmic profile used for the correction to the mixed case of
Lemma 1.2. For $t>0$ the transition occurs between radii $e^{-t}$ and $1$. -/
noncomputable def poissonMixedLogCutoff (t : ℝ) (x : FlowSpace 2) : ℝ :=
  if x = 0 then 0 else Real.smoothTransition (1 + Real.log (‖x‖ ^ 2) / (2 * t))

/-- The logarithmic cutoff is zero throughout the inner closed ball. -/
theorem poissonMixedLogCutoff_eq_zero {t : ℝ} (ht : 0 < t) {x : FlowSpace 2}
    (hx : ‖x‖ ≤ Real.exp (-t)) : poissonMixedLogCutoff t x = 0 := by
  rw [poissonMixedLogCutoff]
  split_ifs with h
  · rfl
  apply Real.smoothTransition.zero_of_nonpos
  have hlog := Real.strictMonoOn_log.monotoneOn (show ‖x‖ ∈ Ioi 0 from norm_pos_iff.mpr h)
    (show Real.exp (-t) ∈ Ioi 0 from Real.exp_pos _) hx
  rw [Real.log_exp] at hlog
  rw [Real.log_pow]
  push_cast
  have hq : (2 * Real.log ‖x‖) / (2 * t) ≤ -1 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  linarith

/-- The logarithmic cutoff equals one outside the open unit ball. -/
theorem poissonMixedLogCutoff_eq_one {t : ℝ} (ht : 0 < t) {x : FlowSpace 2}
    (hx : 1 ≤ ‖x‖) : poissonMixedLogCutoff t x = 1 := by
  have hx₀ : x ≠ 0 := by
    intro h
    norm_num [h] at hx
  rw [poissonMixedLogCutoff, ite_eq_right hx₀]
  apply Real.smoothTransition.one_of_one_le
  have hlog := Real.log_nonneg hx
  rw [Real.log_pow]
  push_cast
  linarith [show 0 ≤ (2 * Real.log ‖x‖) / (2 * t) by positivity]

/-- The profile is smooth at the origin because it is locally zero there. -/
theorem poissonMixedLogCutoff_contDiff {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (poissonMixedLogCutoff t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : FlowSpace 2) (Real.exp_pos (-t))] with y hy
    exact poissonMixedLogCutoff_eq_zero ht (mem_ball_zero_iff.mp hy).le
  · have hlog : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : FlowSpace 2 => Real.log (‖y‖ ^ 2)) x :=
      ((show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (id : FlowSpace 2 → FlowSpace 2) from
        contDiff_id).norm_sq ℝ |>.contDiffAt).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
    apply (Real.smoothTransition.contDiff.contDiffAt.comp x
      (contDiffAt_const.add (hlog.div_const (2 * t)))).congr_of_eventuallyEq
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show x ∈ ({0} : Set (FlowSpace 2))ᶜ from hx)] with y hy
    exact ite_eq_right hy

private theorem transition_deriv_bound : ∃ K : ℝ, 0 < K ∧
    ∀ s : ℝ, ‖deriv Real.smoothTransition s‖ ≤ K := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.continuous_deriv le_rfl).continuousOn
  have hnonneg : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num))
  refine ⟨K + 1, by positivity, fun s => ?_⟩
  rcases lt_or_ge s 0 with hs | hs
  · have he : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with y hy using
        Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hy).le
    rw [he.deriv_eq, deriv_const, norm_zero]
    positivity
  rcases le_or_gt s 1 with hs' | hs'
  · exact (hK s ⟨hs, hs'⟩).trans (by linarith)
  · have he : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs'] with y hy using
        Real.smoothTransition.one_of_one_le (mem_Ioi.mp hy).le
    rw [he.deriv_eq, deriv_const, norm_zero]
    positivity

private theorem cutoff_deriv_in_annulus {K t : ℝ} (ht : 0 < t)
    (hK : ∀ s : ℝ, ‖deriv Real.smoothTransition s‖ ≤ K)
    {x : FlowSpace 2} (hx : x ≠ 0) :
    ‖fderiv ℝ (poissonMixedLogCutoff t) x‖ ≤ K / (t * ‖x‖) := by
  let s := fun y : FlowSpace 2 => 1 + (2 * t)⁻¹ * Real.log (‖y‖ ^ 2)
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h₁ : HasFDerivAt (fun y : FlowSpace 2 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  have h₂ : HasFDerivAt s
      ((2 * t)⁻¹ • (‖x‖ ^ 2)⁻¹ • (2 : ℕ) • innerSL ℝ x) x :=
    (((h₁.log (pow_ne_zero 2 hn.ne')).const_smul ((2 * t)⁻¹)).const_add 1)
  have hc : Differentiable ℝ Real.smoothTransition :=
    (show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff).differentiable
      one_ne_zero
  have h₃ := (hc (s x)).hasDerivAt.comp_hasFDerivAt x h₂
  have he : poissonMixedLogCutoff t =ᶠ[𝓝 x] Real.smoothTransition ∘ s := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show x ∈ ({0} : Set (FlowSpace 2))ᶜ from hx)] with y hy
    simp only [poissonMixedLogCutoff, ite_eq_right (show y ≠ 0 from hy), Function.comp_apply, s,
      div_eq_inv_mul]
  rw [(h₃.congr_of_eventuallyEq he).fderiv]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (2 * t)⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ (‖x‖ ^ 2)⁻¹),
    abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have hi : ‖innerSL ℝ x‖ = ‖x‖ := by simp
  rw [hi]
  calc
    _ ≤ K * ((2 * t)⁻¹ * ((‖x‖ ^ 2)⁻¹ * (2 * ‖x‖))) :=
      mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hK (s x)) (by positivity)
    _ = K / (t * ‖x‖) := by field_simp

private theorem cutoff_deriv_bound {K t : ℝ} (ht : 0 < t)
    (hK : ∀ s : ℝ, ‖deriv Real.smoothTransition s‖ ≤ K) (x : FlowSpace 2) :
    ‖fderiv ℝ (poissonMixedLogCutoff t) x‖ ≤
      (Ioo (Real.exp (-(2 * t))) 2).indicator (fun r => K / (t * r)) ‖x‖ := by
  by_cases hx : ‖x‖ ∈ Ioo (Real.exp (-(2 * t))) 2
  · rw [indicator_of_mem hx]
    exact cutoff_deriv_in_annulus ht hK (norm_pos_iff.mp ((Real.exp_pos _).trans hx.1))
  rw [indicator_of_notMem hx]
  have hz : fderiv ℝ (poissonMixedLogCutoff t) x = 0 := by
    rcases le_or_gt ‖x‖ (Real.exp (-(2 * t))) with hinner | hinner
    · have hr : ‖x‖ < Real.exp (-t) :=
        hinner.trans_lt (Real.exp_lt_exp.mpr (by linarith))
      have hlocal : poissonMixedLogCutoff t =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds
          (show x ∈ ball (0 : FlowSpace 2) (Real.exp (-t)) from mem_ball_zero_iff.mpr hr)]
          with y hy using poissonMixedLogCutoff_eq_zero ht (mem_ball_zero_iff.mp hy).le
      rw [hlocal.fderiv_eq]
      simp
    · have houter : 2 ≤ ‖x‖ := le_of_not_gt fun hy => hx ⟨hinner, hy⟩
      have hr : x ∈ {y : FlowSpace 2 | 1 < ‖y‖} := show 1 < ‖x‖ from
        (by norm_num : (1 : ℝ) < 2).trans_le houter
      have hlocal : poissonMixedLogCutoff t =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hr] with y hy
        exact poissonMixedLogCutoff_eq_one ht (show 1 < ‖y‖ from hy).le
      rw [hlocal.fderiv_eq]
      simp
  simp [hz]

/-- The integral of the squared planar derivative norm of the logarithmic cutoff is at
most $C/t$ for $t \ge 1$, with $C$ independent of $t$. -/
theorem exists_poissonMixedLogCutoff_energy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      Integrable (fun x : FlowSpace 2 => ‖fderiv ℝ (poissonMixedLogCutoff t) x‖ ^ 2) ∧
      (∫ x : FlowSpace 2, ‖fderiv ℝ (poissonMixedLogCutoff t) x‖ ^ 2) ≤ C / t := by
  obtain ⟨K, hK₀, hK⟩ := transition_deriv_bound
  let κ := 2 * (volume : Measure (FlowSpace 2)).real (ball 0 1)
  have hκ : 0 ≤ κ := by positivity
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨K ^ 2 * κ * (Real.log 2 + 2) + 1, by positivity, fun t ht => ?_⟩
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  let a := Real.exp (-(2 * t))
  let A := {x : FlowSpace 2 | ‖x‖ ∈ Ioo a 2}
  have ha : 0 < a := Real.exp_pos _
  have ha₂ : a < 2 :=
    (Real.exp_lt_one_iff.mpr (by linarith : -(2 * t) < 0)).trans (by norm_num)
  have hAm : MeasurableSet A := measurable_norm measurableSet_Ioo
  let B := {x : FlowSpace 2 | ‖x‖ ∈ Icc a 2}
  have hB : IsCompact B :=
    (isCompact_closedBall (0 : FlowSpace 2) 2).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
      (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)
  have hint : Integrable (A.indicator fun x => (‖x‖ ^ 2)⁻¹) := by
    apply (integrable_indicator_iff hAm).mpr
    have hc : ContinuousOn (fun x : FlowSpace 2 => (‖x‖ ^ 2)⁻¹) B :=
      (continuous_norm.continuousOn.pow 2).inv₀
        (fun _ hx => pow_ne_zero 2 (ha.trans_le hx.1).ne')
    exact (hc.integrableOn_compact hB).mono_set (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
  have hdom (x : FlowSpace 2) :
      ‖fderiv ℝ (poissonMixedLogCutoff t) x‖ ^ 2 ≤
        (K / t) ^ 2 * A.indicator (fun x => (‖x‖ ^ 2)⁻¹) x := by
    have hx := cutoff_deriv_bound ht₀ hK x
    by_cases hm : x ∈ A
    · have hm' : ‖x‖ ∈ Ioo a 2 := hm
      rw [indicator_of_mem hm'] at hx
      rw [indicator_of_mem hm]
      convert pow_le_pow_left₀ (norm_nonneg _) hx 2 using 1
      rw [div_mul_eq_div_div_swap]
      have hpos : 0 < ‖x‖ := ha.trans hm'.1
      field_simp
    · have hm' : ‖x‖ ∉ Ioo a 2 := hm
      rw [indicator_of_notMem hm'] at hx
      rw [indicator_of_notMem hm, mul_zero, le_antisymm hx (norm_nonneg _)]
      simp
  have hc : ContDiff ℝ 1 (poissonMixedLogCutoff t) :=
    (poissonMixedLogCutoff_contDiff ht₀).of_le (by simp)
  have hgrad : Integrable (fun x : FlowSpace 2 => ‖fderiv ℝ (poissonMixedLogCutoff t) x‖ ^ 2) :=
    (hint.const_mul ((K / t) ^ 2)).mono'
      (((hc.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖fderiv ℝ (poissonMixedLogCutoff t) x‖)]
        exact hdom x)
  refine ⟨hgrad, ?_⟩
  calc
    _ ≤ ∫ x, (K / t) ^ 2 * A.indicator (fun x => (‖x‖ ^ 2)⁻¹) x :=
      integral_mono_ae hgrad (hint.const_mul _) (Filter.Eventually.of_forall hdom)
    _ = (K / t) ^ 2 * (κ * (Real.log 2 + 2 * t)) := by
      rw [integral_const_mul, integral_indicator hAm, radial_inv_sq_integral ha ha₂,
        Real.log_div (by norm_num) ha.ne', Real.log_exp, sub_neg_eq_add]
    _ ≤ (K ^ 2 * κ * (Real.log 2 + 2) + 1) / t := by
      have h := mul_le_mul_of_nonneg_right ht hlog
      have h' : K ^ 2 * κ * (Real.log 2 + 2 * t) ≤
          K ^ 2 * κ * ((Real.log 2 + 2) * t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      field_simp
      nlinarith

end LogarithmicCutoff

private theorem eq_zero_of_topSeminorm_eq_zero_of_zero_trace
    {B : BoundaryData Ω} (T : B.TraceFamily) {Γ : Set (FlowSpace n)} (hΓ : B.σ Γ ≠ 0)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace n))) (v : H)
    (hv : topSeminorm ℝ _ 1 2 Ω volume v = 0) (ht : poissonBoundaryTrace T Γ v = 0) :
    v = 0 := by
  have hpartial := (topSeminorm_eq_zero_iff v).mp hv
  obtain ⟨c, hc⟩ := exists_ae_eq_add_const_of_forall_fderiv_apply_ae_eq hΩ v
    (g := fun _ => 0) contDiff_const (fun i => by
      rw [hpartial ⟨MultiIndexLE.singleLE i, by simp [MultiIndexLE.singleLE]⟩]
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))] with x hx
      simpa using hx.symm)
  simp only [zero_add] at hc
  have htrace : (poissonBoundaryTrace T Γ v : FlowSpace n → ℝ) =ᵐ[B.σ.restrict Γ] fun _ => c :=
    (poissonBoundaryTrace_ae_eq T Γ v).trans
      (ae_mono Measure.restrict_le_self
        (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top v _ hc continuousOn_const))
  have hconst : ∀ᵐ _ : FlowSpace n ∂B.σ.restrict Γ, c = 0 :=
    htrace.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp ht)
  have : Filter.NeBot (ae (B.σ.restrict Γ)) := ae_restrict_neBot.mpr hΓ
  obtain ⟨_, hc0⟩ := hconst.exists
  subst c
  apply (fnL_injective (F := ℝ) (b := _) (k := 1) (p := 2) (Ω := Ω) (μ := volume))
  rw [map_zero]
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  rw [fnL_apply]
  exact hc

/-- **Proposition 1.6**, equation (1.64), of [elman2014finite]. On a connected domain with
compact $H^1$ to $L^2$ inclusion, the gradient controls the full $H^1$ norm of functions
with zero trace on a positive-measure essential boundary part. The constant may depend on
that part as well as on the domain. The reverse inequality holds with constant one. -/
theorem proposition_1_6 {B : BoundaryData Ω} (T : B.TraceFamily) {Γ : Set (FlowSpace n)}
    (hΓ : B.σ Γ ≠ 0) (hΩ : IsPreconnected (Ω : Set (FlowSpace n)))
    (hcompact : IsCompactEmbedding
      (fnL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 Ω volume).toLinearMap) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ (poissonBoundaryTrace T Γ).ker,
      gradNorm v ≤ ‖v‖ ∧ ‖v‖ ≤ C * gradNorm v := by
  let trace := poissonBoundaryTrace T Γ
  let q : Seminorm ℝ H := (normSeminorm ℝ (Lp ℝ 2 (B.σ.restrict Γ))).comp trace.toLinearMap
  have hq : ∀ v : H, q v = ‖trace v‖ := fun _ => rfl
  obtain ⟨C, hC, hbound⟩ := exists_norm_le_topSeminorm_add_sum_of_isCompactEmbedding
    ENNReal.ofNat_ne_top
    (SobolevEuclidean.isCompactEmbedding_toLowerOrderL_of_isCompactEmbedding_fnL hcompact 0)
    (fun _ : Unit => q) (fun _ => by simpa only [← hq] using trace.continuous.norm)
    (fun v hv hzero => eq_zero_of_topSeminorm_eq_zero_of_zero_trace T hΓ hΩ v hv
      (norm_eq_zero.mp (by simpa only [hq] using hzero ())))
  refine ⟨C, hC, fun v hv => ⟨gradNorm_le_norm v, ?_⟩⟩
  have ht : trace v = 0 := hv
  simpa [hq, ht, topSeminorm_one_eq_gradNorm] using hbound v

/-- Proposition 1.6 on a bounded connected $C^1$ domain, using its surface trace and
the compact Sobolev embedding on that domain. -/
theorem proposition_1_6_contDiffDomain {d : ℕ} {U : Opens (FlowSpace (d + 1))}
    (hU : IsContDiffDomain 1 (U : Set (FlowSpace (d + 1))))
    (hb : Bornology.IsBounded (U : Set (FlowSpace (d + 1))))
    (hc : IsPreconnected (U : Set (FlowSpace (d + 1)))) {Γ : Set (FlowSpace (d + 1))}
    (hΓ : (hU.boundaryData hb).σ Γ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ (poissonBoundaryTrace (hU.traceFamily hb) Γ).ker,
      gradNorm v ≤ ‖v‖ ∧ ‖v‖ ≤ C * gradNorm v :=
  proposition_1_6 (hU.traceFamily hb) hΓ hc
    (SobolevEuclidean.isCompactEmbedding_fnL_of_ne_one (p := 2)
      hU.isContDiffChartDomain hb (Or.inl (by norm_num)))

/-- Proposition 1.6 on a connected triangulated polygon without slits, using
compact Sobolev inclusion on the triangles and the glued trace. -/
theorem proposition_1_6_triangulation {U : Opens (FlowSpace 2)}
    (T : Triangulation U) (hI : T.InteriorEdgesSubset)
    (hc : IsPreconnected (U : Set (FlowSpace 2))) {Γ : Set (FlowSpace 2)}
    (hΓ : T.boundaryData.σ Γ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ (poissonBoundaryTrace (T.traceFamily hI) Γ).ker,
      gradNorm v ≤ ‖v‖ ∧ ‖v‖ ≤ C * gradNorm v :=
  proposition_1_6 (T.traceFamily hI) hΓ hc T.isCompactEmbedding_fnL

/-- **Lemma 1.2** of [elman2014finite], the mixed-boundary Poincaré–Friedrichs inequality.

**Correction.** The book uses the enclosing square's side length for mixed boundary
conditions. On the unit square, take an essential patch of length $\varepsilon$ at
a corner. A radial cutoff that is zero for $r \le \varepsilon$, one for
$r \ge \sqrt{\varepsilon}$ and linear in $\log r$ between them has squared gradient
norm $O(1/|\log \varepsilon|)$, while its $L^2$ norm tends to one. With compact
Sobolev inclusion and a positive-measure essential part, the constant instead
depends on the domain and the essential part. -/
theorem lemma_1_2 {B : BoundaryData Ω} (T : B.TraceFamily) {Γ : Set (FlowSpace n)}
    (hΓ : B.σ Γ ≠ 0) (hΩ : IsPreconnected (Ω : Set (FlowSpace n)))
    (hcompact : IsCompactEmbedding
      (fnL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 Ω volume).toLinearMap) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ (poissonBoundaryTrace T Γ).ker,
      ‖fnL ℝ _ 1 2 Ω volume v‖ ≤ C * gradNorm v := by
  obtain ⟨C, hC, hbound⟩ := proposition_1_6 T hΓ hΩ hcompact
  exact ⟨C, hC, fun v hv => (norm_fnL_apply_le v).trans (hbound v hv).2⟩

/-- **Section 1.5**, equation (1.56), of [elman2014finite]. With compact Sobolev inclusion,
a positive-measure essential boundary part and an admissible Dirichlet lift, the weak mixed
Poisson problem has a unique solution for square-integrable source and Neumann data. -/
theorem weakPoisson_existsUnique {B : BoundaryData Ω} (T : B.TraceFamily) {Γ : Set (FlowSpace n)}
    (_hΓmeas : MeasurableSet Γ) (hΓ : B.σ Γ ≠ 0) (hΩ : IsPreconnected (Ω : Set (FlowSpace n)))
    (hcompact : IsCompactEmbedding
      (fnL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 Ω volume).toLinearMap)
    (gD : Lp ℝ 2 (B.σ.restrict Γ)) (gN : Lp ℝ 2 (B.σ.restrict Γᶜ))
    (f : poissonL2 Ω) (lift : H) (hlift : poissonBoundaryTrace T Γ lift = gD) :
    ∃! u, isWeakPoissonSolution Ω (poissonBoundaryTrace T Γ) (poissonBoundaryTrace T Γᶜ)
      gD gN f u := by
  let traceD := poissonBoundaryTrace T Γ
  let traceN := poissonBoundaryTrace T Γᶜ
  let K := traceD.ker
  let a := Elliptic.dirichletForm Ω
  let load := poissonWeakLoad Ω traceN f gN
  have : CompleteSpace K := traceD.isClosed_ker.completeSpace_coe
  obtain ⟨C, hC, hbound⟩ := proposition_1_6 T hΓ hΩ hcompact
  have hcoer : (a.restrict K).IsCoerciveWith (C ^ 2)⁻¹ := by
    apply ((a.restrict K).isCoerciveWith_real_iff _).mpr
    intro v
    change (C ^ 2)⁻¹ * ‖(v : H)‖ ^ 2 ≤ a v v
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    have hb := (hbound v v.property).2
    have hs := pow_le_pow_left₀ (norm_nonneg (v : H)) hb 2
    rw [mul_pow] at hs
    nlinarith [mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (sq_nonneg C)),
      show (C ^ 2)⁻¹ * C ^ 2 = 1 from inv_mul_cancel₀ (pow_ne_zero 2 hC.ne')]
  have hshift (u : H) :
      isWeakPoissonSolution Ω traceD traceN gD gN f u ↔
        IsGalerkinSolution a (load - a lift) K (u - lift) := by
    rw [← isPoissonGalerkinSolution_iff_shift]
    refine and_congr (mem_poissonEssentialTraceSpaces_iff_sub_mem Ω hlift) ?_
    exact ⟨fun h v hv => h ⟨v, hv⟩, fun h v => h v v.property⟩
  obtain ⟨w, hw, huniq⟩ := IsGalerkinSolution.existsUnique_of_restrict
    (by positivity : 0 < (C ^ 2)⁻¹) hcoer (ℓ := load - a lift)
  refine ⟨w + lift, (hshift _).mpr (by simpa using hw), fun y hy => ?_⟩
  exact sub_eq_iff_eq_add.mp (huniq (y - lift) ((hshift y).mp hy))

section Error

variable {σD σN : Measure (FlowSpace n)}
  {traceD : H →L[ℝ] Lp ℝ 2 σD} {traceN : H →L[ℝ] Lp ℝ 2 σN}
  {gD : Lp ℝ 2 σD} {gN : Lp ℝ 2 σN}
  {f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))}
  {free : Submodule ℝ H} {u uh lift : H}

/-- **Equation (1.59)** of [elman2014finite]. The error of a conforming Poisson Galerkin
solution is gradient-orthogonal to the finite element test space. -/
theorem poissonGalerkinOrthogonality (hfree : free ≤ traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN gD gN f u)
    (hh : isPoissonGalerkinSolution free lift (poissonLoad traceN f gN) uh) :
    ∀ v ∈ free, Elliptic.dirichletForm Ω (u - uh) v = 0 := by
  intro v hv
  have h := hu.2 ⟨v, hfree hv⟩
  have he : Elliptic.dirichletForm Ω u v = poissonLoad traceN f gN v := h
  rw [map_sub, sub_apply, he, hh.2 v hv, sub_self]

/-- The squared gradient error for any discrete trial function is the sum of the squared
Galerkin discretization error and the squared gradient difference between the two discrete
functions. -/
theorem poissonGalerkin_error_pythagoras (hfree : free ≤ traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN gD gN f u)
    (hh : isPoissonGalerkinSolution free lift (poissonLoad traceN f gN) uh)
    {v : H} (hv : v ∈ poissonDiscreteSpaces free lift) :
    gradNorm (u - v) ^ 2 = gradNorm (u - uh) ^ 2 + gradNorm (uh - v) ^ 2 := by
  have hmem : uh - v ∈ free := by
    have he : uh - v = (uh - lift) - (v - lift) := by abel
    rw [he]
    exact free.sub_mem hh.1 hv
  have h0 := poissonGalerkinOrthogonality hfree hu hh (uh - v) hmem
  have h0' : Elliptic.dirichletForm Ω (uh - v) (u - uh) = 0 := by
    rw [Elliptic.dirichletForm_isHermitian Ω (uh - v) (u - uh), h0, map_zero]
  have he : u - v = (u - uh) + (uh - v) := by abel
  simp only [← Elliptic.dirichletForm_self_eq_gradNorm_sq]
  rw [he]
  simp only [map_add, add_apply, h0, h0', add_zero, zero_add]

/-- **Theorem 1.3** of [elman2014finite]. The Poisson Galerkin solution attains the
minimum gradient error among the discrete trial functions. -/
theorem theorem_1_3 (hfree : free ≤ traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN gD gN f u)
    (hh : isPoissonGalerkinSolution free lift (poissonLoad traceN f gN) uh) :
    IsLeast ((fun v => gradNorm (u - v)) '' poissonDiscreteSpaces free lift)
      (gradNorm (u - uh)) := by
  refine ⟨⟨uh, hh.1, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (gradNorm_nonneg _)
  rw [poissonGalerkin_error_pythagoras hfree hu hh hv]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The pointwise comparison used in **Theorem 1.7** of [elman2014finite]. With common
essential trace and a bound
$\|v\|_{H^1}\le C\|\nabla v\|_2$ on the homogeneous space, the full Sobolev
error is at most $C$ times the best discrete Sobolev approximation error. -/
theorem theorem_1_7_le_trial (hfree : free ≤ traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN gD gN f u)
    (hh : isPoissonGalerkinSolution free lift (poissonLoad traceN f gN) uh)
    (hlift : traceD lift = gD) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ v ∈ traceD.ker, ‖v‖ ≤ C * gradNorm v) :
    ∀ v ∈ poissonDiscreteSpaces free lift, ‖u - uh‖ ≤ C * ‖u - v‖ := by
  have hhtrace : traceD uh = gD :=
    ((mem_poissonEssentialTraceSpaces Ω).mp
      (poissonDiscreteSpaces_subset_trace hfree lift hh.1)).trans hlift
  have herr : u - uh ∈ traceD.ker := by
    change traceD (u - uh) = 0
    rw [map_sub, (mem_poissonEssentialTraceSpaces Ω).mp hu.1, hhtrace, sub_self]
  intro v hv
  have hbest := (theorem_1_3 hfree hu hh).2 ⟨v, hv, rfl⟩
  exact (hP _ herr).trans
    (mul_le_mul_of_nonneg_left (hbest.trans (gradNorm_le_norm _)) hC)

/-- **Theorem 1.7** of [elman2014finite]. On a finite-dimensional conforming trial space,
the full Sobolev error is bounded by the homogeneous norm-equivalence constant times
the attained best Sobolev error. -/
theorem theorem_1_7 [FiniteDimensional ℝ free] (hfree : free ≤ traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN gD gN f u)
    (hh : isPoissonGalerkinSolution free lift (poissonLoad traceN f gN) uh)
    (hlift : traceD lift = gD) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ v ∈ traceD.ker, ‖v‖ ≤ C * gradNorm v) :
    ∃ e, IsLeast ((fun v => ‖u - v‖) '' poissonDiscreteSpaces free lift) e ∧
      ‖u - uh‖ ≤ C * e := by
  let w := lift + free.starProjection (u - lift)
  have hw : w ∈ poissonDiscreteSpaces free lift := by
    change lift + free.starProjection (u - lift) - lift ∈ free
    rw [add_sub_cancel_left]
    exact free.starProjection_apply_mem _
  refine ⟨‖u - w‖, ⟨⟨w, hw, rfl⟩, ?_⟩, theorem_1_7_le_trial hfree hu hh hlift hC hP w hw⟩
  rintro _ ⟨v, hv, rfl⟩
  have hrel : u - w = (u - lift) - free.starProjection (u - lift) := by
    dsimp [w]
    abel
  have hrel' : u - v = (u - lift) - (v - lift) := by abel
  change ‖u - w‖ ≤ ‖u - v‖
  rw [hrel, hrel']
  simpa only [← dist_eq_norm, free.dist_starProjection_eq_infDist] using
    (Metric.infDist_le_dist_of_mem (x := u - lift) (show v - lift ∈ free from hv))

end Error

section LogarithmicCutoffLimits

open Filter Metric
open scoped Topology

/-- The logarithmic cutoff energy tends to zero as its transition widens
in logarithmic coordinates. -/
theorem poissonMixedLogCutoff_energy_tendsto : Tendsto
    (fun t : ℝ => ∫ x : FlowSpace 2, ‖fderiv ℝ (poissonMixedLogCutoff t) x‖ ^ 2)
    atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_poissonMixedLogCutoff_energy_bound
  refine squeeze_zero' (g := fun t => C / t)
    (Eventually.of_forall fun t => integral_nonneg fun x => sq_nonneg _) ?_ ?_
  · exact (eventually_ge_atTop (1 : ℝ)).mono fun t ht => (hC t ht).2
  · simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_mul C

/-- In the unit disk, the cutoff centered at the unit boundary point $z$
equals one on a fixed interior ball. -/
theorem poissonMixedLogCutoff_eq_one_on_interiorBall {z : FlowSpace 2} (hz : ‖z‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    ∀ x ∈ Metric.ball ((-(1 / 2) : ℝ) • z) (1 / 4),
      x ∈ Metric.ball 0 1 ∧ poissonMixedLogCutoff t (x - z) = 1 := by
  let y := (-(1 / 2) : ℝ) • z
  intro x hx
  have hd : ‖x - y‖ < 1 / 4 := by simpa only [mem_ball, dist_eq_norm] using hx
  have hy : ‖y‖ = 1 / 2 := by norm_num [y, norm_smul, hz]
  have hyz : ‖y - z‖ = 3 / 2 := by
    have he : y - z = (-(3 / 2) : ℝ) • z := by
      dsimp [y]
      module
    rw [he, norm_smul, hz]
    norm_num
  have hx1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := calc
    _ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
  have hx2 : ‖y - z‖ ≤ ‖x - y‖ + ‖x - z‖ := calc
    _ = ‖(y - x) + (x - z)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [norm_sub_rev y x])
  exact ⟨mem_ball_zero_iff.mpr (by linarith), poissonMixedLogCutoff_eq_one ht (by linarith)⟩

end LogarithmicCutoffLimits

section TriangleEstimates

open EuclideanGeometry EuclideanSpace
open scoped Real Matrix Matrix.Norms.Frobenius

local notation "Plane" => FlowSpace 2
local notation "Cell" => Affine.Simplex ℝ Plane 2

private noncomputable def triangleSuccEquiv : Fin 2 ≃ {i : Fin 3 // i ≠ 0} :=
  Equiv.ofBijective (fun i => ⟨i.succ, Fin.succ_ne_zero i⟩) ⟨
    fun i j h => Fin.succ_injective _ (congrArg Subtype.val h), by
    rintro ⟨i, hi⟩
    refine ⟨i.pred hi, Subtype.ext (Fin.succ_pred i hi)⟩⟩

private theorem triangle_affineIndependent_iff (p : Fin 3 → Plane) :
    AffineIndependent ℝ p ↔ LinearIndependent ℝ ![p 1 - p 0, p 2 - p 0] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p (0 : Fin 3)]
  rw [← linearIndependent_equiv triangleSuccEquiv]
  have he : ((fun i : {i : Fin 3 // i ≠ 0} => p i -ᵥ p 0) ∘ triangleSuccEquiv) =
      ![p 1 - p 0, p 2 - p 0] := by
    funext i
    fin_cases i <;> rfl
  rw [he]

/-- Regard a nondegenerate triangle of an existing triangulation as a Euclidean simplex. -/
def poissonTriangleSimplex {D : Opens Plane} (𝒯 : Triangulation D) (T : 𝒯.elems) : Cell :=
  ⟨T.val, (triangle_affineIndependent_iff T.val).mpr (𝒯.li T)⟩

/-- The longest edge of a nondegenerate triangle. -/
noncomputable def poissonTriangleSize (T : Cell) : ℝ :=
  Metric.diam (Set.range T.points)

/-- The Lebesgue area of a triangle, including its boundary. -/
noncomputable def poissonTriangleArea (T : Cell) : ℝ :=
  volume.real (closedTriangle (T.points 0) (T.points 1) (T.points 2))

/-- The smallest of the three interior angles. -/
noncomputable def poissonTriangleMinAngle (T : Cell) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty T.triangleAngle

theorem poissonTriangleMinAngle_le (T : Cell) (i : Fin 3) :
    poissonTriangleMinAngle T ≤ T.triangleAngle i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem poissonTriangleMinAngle_attained (T : Cell) :
    ∃ i, poissonTriangleMinAngle T = T.triangleAngle i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    Finset.univ_nonempty T.triangleAngle
  exact ⟨i, hi⟩

private theorem triangle_area_det (T : Cell) :
    |(triangleJacobian (T.points 0) (T.points 1) (T.points 2)).det| =
      2 * poissonTriangleArea T :=
  triangleJacobian_area _ _ _ ((triangle_affineIndependent_iff T.points).mp T.independent)

private theorem triangle_matrix_eq_equiv (A B C : Plane)
    (h : LinearIndependent ℝ ![B - A, C - A]) :
    (triangleJacobian A B C)ᵀ.toEuclideanLin = (triangleEquiv A B C h).toLinearEquiv := by
  ext x i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      triangleJacobian, triangleEquiv_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem triangle_det_eq (A B C : Plane)
    (h : LinearIndependent ℝ ![B - A, C - A]) :
    LinearMap.det (triangleEquiv A B C h : Plane →ₗ[ℝ] Plane) = (triangleJacobian A B C).det := by
  rw [← triangle_matrix_eq_equiv A B C h, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin, Matrix.det_transpose]

private theorem triangle_det_ne_zero' (A B C : Plane)
    (h : LinearIndependent ℝ ![B - A, C - A]) : (triangleJacobian A B C).det ≠ 0 := by
  rw [← triangle_det_eq A B C h]
  exact (LinearEquiv.isUnit_det' (triangleEquiv A B C h).toLinearEquiv).ne_zero

private theorem triangle_cross_sin (v w : Plane) :
    |v 0 * w 1 - v 1 * w 0| =
      Real.sin (InnerProductGeometry.angle v w) * (‖v‖ * ‖w‖) := by
  rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm]
  have h : ⟪v, v⟫_ℝ * ⟪w, w⟫_ℝ - ⟪v, w⟫_ℝ * ⟪v, w⟫_ℝ =
      (v 0 * w 1 - v 1 * w 0) ^ 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, mul_comm]
    ring
  rw [h, Real.sqrt_sq_eq_abs]

/-- Twice the area is the product of the adjacent side lengths and the sine
of the included angle, at any vertex. -/
theorem poissonTriangle_area_sine (T : Cell) (i : Fin 3) :
    2 * poissonTriangleArea T =
      Real.sin (T.triangleAngle i) *
        (dist (T.points (i + 1)) (T.points i) * dist (T.points (i + 2)) (T.points i)) := by
  rw [← triangle_area_det, Affine.Simplex.triangleAngle, EuclideanGeometry.angle]
  simp only [vsub_eq_sub, dist_eq_norm]
  rw [← triangle_cross_sin, triangleJacobian_det]
  congr 1
  fin_cases i <;>
    simp [PiLp.sub_apply] <;> ring

theorem poissonTriangleArea_pos (T : Cell) : 0 < poissonTriangleArea T := by
  have hdet := triangle_det_ne_zero' _ _ _
    ((triangle_affineIndependent_iff T.points).mp T.independent)
  linarith [abs_pos.mpr hdet, triangle_area_det T]

theorem poissonTriangleMinAngle_pos (T : Cell) : 0 < poissonTriangleMinAngle T := by
  obtain ⟨i, hi⟩ := poissonTriangleMinAngle_attained T
  rw [hi]
  have h := T.triangleAngle_nonneg i
  by_contra! hn
  have hz := le_antisymm hn h
  have ha := poissonTriangle_area_sine T i
  rw [hz, Real.sin_zero, zero_mul] at ha
  linarith [poissonTriangleArea_pos T]

theorem poissonTriangleMinAngle_le_pi_div_three (T : Cell) :
    poissonTriangleMinAngle T ≤ π / 3 := by
  linarith [poissonTriangleMinAngle_le T 0, poissonTriangleMinAngle_le T 1,
    poissonTriangleMinAngle_le T 2, T.sum_triangleAngle]

private theorem triangle_minAngle_sin_le (T : Cell) (j : Fin 3) :
    Real.sin (poissonTriangleMinAngle T) ≤ Real.sin (T.triangleAngle j) := by
  refine Real.le_sin_of_le_of_le_pi_sub (poissonTriangleMinAngle_pos T)
    ((poissonTriangleMinAngle_le_pi_div_three T).trans (by linarith [Real.pi_pos]))
    (poissonTriangleMinAngle_le T j) ?_
  have h0 := poissonTriangleMinAngle_le T 0
  have h1 := poissonTriangleMinAngle_le T 1
  have h2 := poissonTriangleMinAngle_le T 2
  have h := T.sum_triangleAngle
  have hp := (poissonTriangleMinAngle_pos T).le
  fin_cases j
  · change T.triangleAngle 0 ≤ _
    linarith
  · change T.triangleAngle 1 ≤ _
    linarith
  · change T.triangleAngle 2 ≤ _
    linarith

private theorem triangle_opposite_le_adjacent (T : Cell) {i : Fin 3}
    (hi : poissonTriangleMinAngle T = T.triangleAngle i) :
    dist (T.points (i + 1)) (T.points (i + 2)) ≤ dist (T.points (i + 1)) (T.points i) ∧
    dist (T.points (i + 1)) (T.points (i + 2)) ≤ dist (T.points (i + 2)) (T.points i) := by
  let p := T.points i
  let q := T.points (i + 1)
  let r := T.points (i + 2)
  have hθ : poissonTriangleMinAngle T = ∠ q p r := hi
  have hq : T.triangleAngle (i + 1) = ∠ r q p := by
    simp [q, r, p, Affine.Simplex.triangleAngle, Affine.Simplex.finAdd_one_one,
      Affine.Simplex.finAdd_one_two]
  have hr : T.triangleAngle (i + 2) = ∠ p r q := by
    simp [q, r, p, Affine.Simplex.triangleAngle, Affine.Simplex.finAdd_two_one,
      Affine.Simplex.finAdd_two_two]
  have hsin : 0 < Real.sin (∠ q p r) := by
    rw [← hθ]
    exact Real.sin_pos_of_pos_of_lt_pi (poissonTriangleMinAngle_pos T)
      ((poissonTriangleMinAngle_le_pi_div_three T).trans_lt (by linarith [Real.pi_pos]))
  have hsq := triangle_minAngle_sin_le T (i + 1)
  have hsr := triangle_minAngle_sin_le T (i + 2)
  rw [hq, hθ] at hsq
  rw [hr, hθ] at hsr
  have e₁ := EuclideanGeometry.law_sin q p r
  have e₂ := EuclideanGeometry.law_sin p r q
  rw [dist_comm p r, dist_comm r q] at e₁
  rw [dist_comm r q] at e₂
  change dist q r ≤ dist q p ∧ dist q r ≤ dist r p
  exact ⟨le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hsr dist_nonneg).trans_eq e₂) hsin,
    le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hsq dist_nonneg).trans_eq e₁.symm) hsin⟩

private theorem triangle_adjacent_product_bounds (T : Cell) {i : Fin 3}
    (hi : poissonTriangleMinAngle T = T.triangleAngle i) :
    poissonTriangleSize T ^ 2 / 2 ≤
        dist (T.points (i + 1)) (T.points i) * dist (T.points (i + 2)) (T.points i) ∧
      dist (T.points (i + 1)) (T.points i) * dist (T.points (i + 2)) (T.points i) ≤
        poissonTriangleSize T ^ 2 := by
  let a := dist (T.points (i + 1)) (T.points i)
  let b := dist (T.points (i + 2)) (T.points i)
  let c := dist (T.points (i + 1)) (T.points (i + 2))
  let h := poissonTriangleSize T
  have ha : a ≤ h := T.dist_le_diam _ _
  have hb : b ≤ h := T.dist_le_diam _ _
  obtain ⟨hca, hcb⟩ : c ≤ a ∧ c ≤ b := triangle_opposite_le_adjacent T hi
  have hmax : h ≤ max a b := by
    apply Metric.diam_le_of_forall_dist_le (dist_nonneg.trans (le_max_left a b))
    rintro x ⟨x, rfl⟩ y ⟨y, rfl⟩
    fin_cases i <;> fin_cases x <;> fin_cases y <;>
      simp only [dist_self] <;>
      first
        | exact dist_nonneg.trans (le_max_left a b)
        | exact le_max_left a b
        | exact le_max_right a b
        | exact hca.trans (le_max_left a b)
        | (rw [dist_comm]; first | exact le_max_left a b | exact le_max_right a b |
            exact hca.trans (le_max_left a b))
  have hta : a ≤ c + b := dist_triangle _ _ _
  have htb : b ≤ c + a := by
    dsimp [b, c, a]
    rw [dist_comm (T.points (i + 1)) (T.points (i + 2))]
    exact dist_triangle _ _ _
  change h ^ 2 / 2 ≤ a * b ∧ a * b ≤ h ^ 2
  refine ⟨?_, by simpa only [pow_two] using mul_le_mul ha hb dist_nonneg (T.diam_pos.le)⟩
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab] at hmax
    have e := le_antisymm hmax hb
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (htb.trans (add_le_add_left hca a)) (show 0 ≤ b from dist_nonneg)]
  · rw [max_eq_left hba] at hmax
    have e := le_antisymm hmax ha
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (hta.trans (add_le_add_left hcb b)) (show 0 ≤ a from dist_nonneg)]

/-- **Proposition 1.14** of [elman2014finite], (1.74). The area is bounded
above and below by the square of the longest edge times the sine of the
smallest angle, with the constants printed in the source. -/
theorem proposition_1_14 (T : Cell) :
    poissonTriangleSize T ^ 2 / 4 * Real.sin (poissonTriangleMinAngle T) ≤ poissonTriangleArea T ∧
      poissonTriangleArea T ≤ poissonTriangleSize T ^ 2 / 2 * Real.sin (poissonTriangleMinAngle T) := by
  obtain ⟨i, hi⟩ := poissonTriangleMinAngle_attained T
  obtain ⟨hl, hu⟩ := triangle_adjacent_product_bounds T hi
  have hs : 0 ≤ Real.sin (poissonTriangleMinAngle T) := hi ▸ T.sin_triangleAngle_nonneg i
  have he := poissonTriangle_area_sine T i
  rw [← hi] at he
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hl hs],
    by linarith [mul_le_mul_of_nonneg_left hu hs]⟩

/-- **Definition 1.15** of [elman2014finite]. A family of triangular meshes
has a common strictly positive lower bound on all its interior angles. -/
def definition_1_15 {ι : Type*} {D : Opens Plane} (family : ι → Triangulation D) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∀ (j : ι) (T : (family j).elems),
    θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex (family j) T)

/-- Shape regularity is equivalent to a common lower bound on each vertex angle. -/
theorem definition_1_15_iff {ι : Type*} {D : Opens Plane} (family : ι → Triangulation D) :
    definition_1_15 family ↔ ∃ θ : ℝ, 0 < θ ∧ ∀ (j : ι) (T : (family j).elems) (i : Fin 3),
      θ ≤ (poissonTriangleSimplex (family j) T).triangleAngle i := by
  constructor
  · rintro ⟨θ, hθ, h⟩
    exact ⟨θ, hθ, fun j T i => (h j T).trans (poissonTriangleMinAngle_le _ i)⟩
  · rintro ⟨θ, hθ, h⟩
    refine ⟨θ, hθ, fun j T => ?_⟩
    obtain ⟨i, hi⟩ := poissonTriangleMinAngle_attained (poissonTriangleSimplex (family j) T)
    rw [hi]
    exact h j T i

private theorem triangle_norm_toCLM_sq_le_frob (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have h : ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖M‖ :=
    Matrix.l2_opNorm_le_frobenius_norm M
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

private theorem triangle_frob_sq (A B C : Plane) :
    ‖(triangleJacobian A B C)ᵀ‖ ^ 2 = ‖B - A‖ ^ 2 + ‖C - A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_sq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two, triangleJacobian, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  ring

private theorem triangle_frob_inv_sq (A B C : Plane) :
    ‖((triangleJacobian A B C)ᵀ)⁻¹‖ ^ 2 =
      (‖B - A‖ ^ 2 + ‖C - A‖ ^ 2) / |(triangleJacobian A B C).det| ^ 2 := by
  rw [← Matrix.transpose_nonsing_inv, Matrix.frobenius_norm_sq_eq_sum_sq,
    triangleJacobian_inv, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, div_eq_mul_inv]
  ring

/-- The linear derivative of the affine reference-to-cell map. -/
noncomputable def poissonTriangleLinearPart (T : Cell) : Plane ≃L[ℝ] Plane :=
  triangleEquiv (T.points 0) (T.points 1) (T.points 2)
    ((triangle_affineIndependent_iff T.points).mp T.independent)

private theorem poissonTriangleLinearPart_matrix (T : Cell) :
    (poissonTriangleLinearPart T : Plane →ₗ[ℝ] Plane) =
      (triangleJacobian (T.points 0) (T.points 1) (T.points 2))ᵀ.toEuclideanLin :=
  (triangle_matrix_eq_equiv _ _ _ _).symm

private theorem poissonTriangleLinearPart_inv_matrix (T : Cell) :
    ((poissonTriangleLinearPart T).symm : Plane →ₗ[ℝ] Plane) =
      ((triangleJacobian (T.points 0) (T.points 1) (T.points 2))ᵀ)⁻¹.toEuclideanLin := by
  let J := (triangleJacobian (T.points 0) (T.points 1) (T.points 2))ᵀ
  have hu : IsUnit J := by
    apply (Matrix.isUnit_iff_isUnit_det J).mpr
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (triangle_det_ne_zero' _ _ _
      ((triangle_affineIndependent_iff T.points).mp T.independent))
  ext x i
  have h := Matrix.toEuclideanLin_nonsing_inv_mul_apply hu ((poissonTriangleLinearPart T).symm x)
  have hx : J.toEuclideanLin ((poissonTriangleLinearPart T).symm x) = x := by
    rw [← poissonTriangleLinearPart_matrix T]
    exact (poissonTriangleLinearPart T).apply_symm_apply x
  rw [hx] at h
  exact congrArg (fun y : Plane => y i) h.symm

private theorem triangle_edge_sq_le (T : Cell) (j : Fin 3) :
    ‖T.points j - T.points 0‖ ^ 2 ≤ poissonTriangleSize T ^ 2 := by
  rw [← dist_eq_norm]
  exact pow_le_pow_left₀ dist_nonneg (T.dist_le_diam _ _) 2

/-- The affine derivative has squared operator norm at most twice the
squared longest edge. Its inverse has the same bound divided by the
squared absolute determinant. -/
theorem poissonTriangle_affine_norm_bounds (T : Cell) :
    ‖(poissonTriangleLinearPart T : Plane →L[ℝ] Plane)‖ ^ 2 ≤ 2 * poissonTriangleSize T ^ 2 ∧
      ‖((poissonTriangleLinearPart T).symm : Plane →L[ℝ] Plane)‖ ^ 2 ≤
        2 * poissonTriangleSize T ^ 2 / (2 * poissonTriangleArea T) ^ 2 := by
  have hL : (poissonTriangleLinearPart T : Plane →L[ℝ] Plane) =
      (triangleJacobian (T.points 0) (T.points 1) (T.points 2))ᵀ.toEuclideanLin.toContinuousLinearMap :=
    congrArg LinearMap.toContinuousLinearMap (poissonTriangleLinearPart_matrix T)
  have hLi : ((poissonTriangleLinearPart T).symm : Plane →L[ℝ] Plane) =
      ((triangleJacobian (T.points 0) (T.points 1) (T.points 2))ᵀ)⁻¹.toEuclideanLin.toContinuousLinearMap :=
    congrArg LinearMap.toContinuousLinearMap (poissonTriangleLinearPart_inv_matrix T)
  have hsum : ‖T.points 1 - T.points 0‖ ^ 2 + ‖T.points 2 - T.points 0‖ ^ 2 ≤
      2 * poissonTriangleSize T ^ 2 := by linarith [triangle_edge_sq_le T 1, triangle_edge_sq_le T 2]
  constructor
  · rw [hL]
    exact (triangle_norm_toCLM_sq_le_frob _).trans ((triangle_frob_sq _ _ _).trans_le hsum)
  · rw [hLi]
    refine (triangle_norm_toCLM_sq_le_frob _).trans ?_
    rw [triangle_frob_inv_sq, triangle_area_det]
    exact div_le_div_of_nonneg_right hsum (sq_nonneg _)

/-- P₁ interpolation on the closed reference triangle, from the three vertex values. -/
noncomputable def poissonReferenceP1 (u : Plane → ℝ) : Plane → ℝ :=
  Approximation.nodalInterp referenceTriangleVertex baryCoord u

private theorem poissonReferenceP1_reproduces (q : MvPolynomial (Fin 2) ℝ)
    (hq : q.totalDegree ≤ 1) (x : Plane) :
    poissonReferenceP1 (fun y : Plane => MvPolynomial.eval (fun i => y i) q) x =
      MvPolynomial.eval (fun i => x i) q := by
  have he (i : Fin 3) (y : Plane) :
      MvPolynomial.eval (fun j => y j) (Approximation.SimplexLagrange.bary i) = baryCoord i y := by
    fin_cases i
    · change MvPolynomial.eval (fun j => y j) (1 - ∑ j : Fin 2, MvPolynomial.X j) =
        1 - y 0 - y 1
      simp [Fin.sum_univ_two]
      ring
    · exact MvPolynomial.eval_X 0
    · exact MvPolynomial.eval_X 1
  have hn (i : Fin 3) : Approximation.SimplexLagrange.p1Node i =
      fun j => referenceTriangleVertex i j := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [Approximation.SimplexLagrange.p1Node,
      Approximation.SimplexLagrange.point, referenceTriangleVertex]
  have h := (Approximation.SimplexLagrange.p1_eval_eq_nodalInterp
    (⟨q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hq⟩ :
      Approximation.SimplexLagrange.space 2 1) (fun j => x j)).symm
  simpa only [poissonReferenceP1, Approximation.nodalInterp_apply, hn, he] using h

private theorem reference_bary_memSobolev (i : Fin 3) :
    MemSobolev (baryCoord i) 1 2 referenceTriangle volume :=
  (contDiff_baryCoord i).of_le (by simp) |>.memSobolev_of_isBounded isBounded_referenceTriangle 2

/-- **Lemma 1.12** of [elman2014finite], reference triangle. The P₁ error is
controlled by the second weak derivative via the Bramble–Hilbert estimate
and affine reproduction. Here the second derivative uses the tensor
operator norm. -/
theorem lemma_1_12_tensor :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Plane → ℝ,
      MemSobolev u 2 2 referenceTriangle volume →
      ContinuousOn u (closure (referenceTriangle : Set Plane)) →
      sobolevSeminorm (u - poissonReferenceP1 u) 1 2 referenceTriangle volume ≤
        ENNReal.ofReal C * sobolevSeminorm u 2 2 referenceTriangle volume := by
  exact FiniteElement.sobolevSeminorm_sub_nodalInterp_le
    isSobolevExtensionDomainAll_referenceTriangle isBounded_referenceTriangle
    convex_referenceTriangle.isPreconnected (k := 1) (m := 1) (by omega) (by norm_num)
    referenceTriangleVertex baryCoord referenceTriangleVertex_mem_closure reference_bary_memSobolev
    (fun q hq x _ => poissonReferenceP1_reproduces q hq x)


private theorem triangle_independent (T : Cell) :
    LinearIndependent ℝ ![T.points 1 - T.points 0, T.points 2 - T.points 0] :=
  (triangle_affineIndependent_iff T.points).mp T.independent

/-- The open physical triangle corresponding to its three vertices. -/
def poissonTriangleOpen (T : Cell) : Opens Plane :=
  openTriangleOpens (T.points 0) (T.points 1) (T.points 2) (triangle_independent T)

/-- Pull a function on a physical triangle back along its affine element map. -/
noncomputable def poissonTrianglePullback (T : Cell) (u : Plane → ℝ) : Plane → ℝ :=
  fun x => u (poissonTriangleLinearPart T x + T.points 0)

private theorem triangle_linear_image (T : Cell) :
    (fun x => poissonTriangleLinearPart T x + T.points 0) ''
      (referenceTriangle : Set Plane) = poissonTriangleOpen T :=
  (openTriangle_eq_image _ _ _ (triangle_independent T)).symm

private theorem triangle_linear_det_area (T : Cell) :
    |LinearMap.det (poissonTriangleLinearPart T : Plane →ₗ[ℝ] Plane)| = 2 * poissonTriangleArea T := by
  rw [poissonTriangleLinearPart, triangle_det_eq, triangle_area_det]

/-- The physical P₁ nodal interpolant, with the basis pulled forward by the
inverse affine map. -/
noncomputable def poissonTriangleP1 (T : Cell) (u : Plane → ℝ) : Plane → ℝ :=
  Approximation.nodalInterp
    ((fun x => poissonTriangleLinearPart T x + T.points 0) ∘ referenceTriangleVertex)
    (fun i => baryCoord i ∘ fun y => (poissonTriangleLinearPart T).symm (y - T.points 0)) u

/-- P₁ nodal interpolation commutes with pullback to the reference triangle. -/
theorem poissonTriangleP1_pullback (T : Cell) (u : Plane → ℝ) :
    poissonTrianglePullback T (poissonTriangleP1 T u) =
      poissonReferenceP1 (poissonTrianglePullback T u) :=
  Approximation.nodalInterp_comp referenceTriangleVertex baryCoord u
    (FiniteElement.affine_leftInverse (poissonTriangleLinearPart T) (T.points 0))

/-- The physical interpolant takes the data values at the three vertices. -/
theorem poissonTriangleP1_apply_vertex (T : Cell) (u : Plane → ℝ) (i : Fin 3) :
    poissonTriangleP1 T u (T.points i) = u (T.points i) := by
  have hinv := FiniteElement.affine_leftInverse (poissonTriangleLinearPart T) (T.points 0)
  have hn := (isNodalBasis_baryCoord.comp hinv).nodalInterp_apply_node u i
  have hv : poissonTriangleLinearPart T (referenceTriangleVertex i) + T.points 0 = T.points i := by
    rw [poissonTriangleLinearPart, triangleEquiv_apply]
    fin_cases i <;> simp [referenceTriangleVertex]
  change poissonTriangleP1 T u
    (poissonTriangleLinearPart T (referenceTriangleVertex i) + T.points 0) =
      u (poissonTriangleLinearPart T (referenceTriangleVertex i) + T.points 0) at hn
  rwa [hv] at hn

/-- The squared $L^2$ seminorm of a weak derivative, using its operator norm. -/
noncomputable def poissonTriangleDerivativeSq (D : Opens Plane) (m : ℕ) (u : Plane → ℝ) : ℝ :=
  (sobolevSeminorm u m 2 D volume).toReal ^ 2

private theorem triangle_sq_seminorm_compare {D D' : Opens Plane} {m m' : ℕ}
    {u u' : Plane → ℝ} (h' : MemSobolev u' m' 2 D' volume)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ^ 2 ≤ b)
    (h : sobolevSeminorm u m 2 D volume ≤
      ENNReal.ofReal a * sobolevSeminorm u' m' 2 D' volume) :
    poissonTriangleDerivativeSq D m u ≤ b * poissonTriangleDerivativeSq D' m' u' := by
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h'.sobolevSeminorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at hreal
  unfold poissonTriangleDerivativeSq
  calc
    _ ≤ (a * (sobolevSeminorm u' m' 2 D' volume).toReal) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hab (sq_nonneg _)

private theorem triangle_pullback_memSobolev (T : Cell) {m : ℕ} {u : Plane → ℝ}
    (hu : MemSobolev u m 2 (poissonTriangleOpen T) volume) :
    MemSobolev (poissonTrianglePullback T u) m 2 referenceTriangle volume := by
  have h := memSobolev_comp_affine (poissonTriangleLinearPart T) (T.points 0) hu
  rw [affinePreimage_eq_of_image_eq _ _ (triangle_linear_image T)] at h
  exact h

/-- **Lemma 1.11** of [elman2014finite], (1.70), in weak first-derivative
seminorm form. The affine transfer bound holds for any H¹ function, in
particular for the nodal interpolation error. -/
theorem poissonTriangle_firstDerivative_affine (T : Cell) {u : Plane → ℝ}
    (hu : MemSobolev u 1 2 (poissonTriangleOpen T) volume) :
    poissonTriangleDerivativeSq (poissonTriangleOpen T) 1 u ≤
      (2 * poissonTriangleSize T ^ 2 / poissonTriangleArea T) *
        poissonTriangleDerivativeSq referenceTriangle 1 (poissonTrianglePullback T u) := by
  have h := sobolevSeminorm_le_comp_affine_of_image _ _ (triangle_linear_image T) hu
  rw [triangle_linear_det_area T, ← Real.sqrt_eq_rpow, pow_one] at h
  refine triangle_sq_seminorm_compare (triangle_pullback_memSobolev T hu) (by positivity) ?_ h
  have hA := poissonTriangleArea_pos T
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (2 * poissonTriangleSize T ^ 2 / (2 * poissonTriangleArea T) ^ 2) *
        (2 * poissonTriangleArea T) :=
      mul_le_mul_of_nonneg_right (poissonTriangle_affine_norm_bounds T).2 (by positivity)
    _ ≤ _ := by
      have hn : (0 : ℝ) ≤ poissonTriangleSize T ^ 2 := sq_nonneg _
      field_simp
      nlinarith

/-- **Lemma 1.11** of [elman2014finite]. The weak gradient error of the
physical P₁ interpolant is bounded by the reference interpolation error. -/
theorem lemma_1_11 (T : Cell) {u : Plane → ℝ}
    (hu : MemSobolev u 1 2 (poissonTriangleOpen T) volume) :
    poissonTriangleDerivativeSq (poissonTriangleOpen T) 1 (u - poissonTriangleP1 T u) ≤
      (2 * poissonTriangleSize T ^ 2 / poissonTriangleArea T) *
        poissonTriangleDerivativeSq referenceTriangle 1
          (poissonTrianglePullback T u - poissonReferenceP1 (poissonTrianglePullback T u)) := by
  have hφ (i : Fin 3) := memSobolev_comp_affine_inv
    (poissonTriangleLinearPart T) (T.points 0) (triangle_linear_image T) (reference_bary_memSobolev i)
  have hP : MemSobolev (poissonTriangleP1 T u) 1 2 (poissonTriangleOpen T) volume :=
    FiniteElement.memSobolev_nodalInterp hφ u
  have h := poissonTriangle_firstDerivative_affine T (hu.sub hP)
  have he : poissonTrianglePullback T (u - poissonTriangleP1 T u) =
      poissonTrianglePullback T u - poissonReferenceP1 (poissonTrianglePullback T u) := by
    rw [← poissonTriangleP1_pullback]
    rfl
  rwa [he] at h

/-- **Lemma 1.13** of [elman2014finite], affine pullback in the tensor
operator seminorm. The squared seminorm carries the factor $2h^4/|T|$. -/
theorem lemma_1_13_tensor (T : Cell) {u : Plane → ℝ}
    (hu : MemSobolev u 2 2 (poissonTriangleOpen T) volume) :
    poissonTriangleDerivativeSq referenceTriangle 2 (poissonTrianglePullback T u) ≤
      (2 * poissonTriangleSize T ^ 4 / poissonTriangleArea T) *
        poissonTriangleDerivativeSq (poissonTriangleOpen T) 2 u := by
  have h := sobolevSeminorm_comp_affine_le_of_image _ _ (triangle_linear_image T) hu
  have hA := poissonTriangleArea_pos T
  rw [triangle_linear_det_area T, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow] at h
  refine triangle_sq_seminorm_compare hu (by positivity) ?_ h
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (2 * poissonTriangleSize T ^ 2) ^ 2 * (2 * poissonTriangleArea T)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sq_nonneg _) (poissonTriangle_affine_norm_bounds T).1 2) (by positivity)
    _ = _ := by field_simp

private noncomputable def triangleCoordinate (i : Fin 2) : Plane →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private theorem referenceP1_affine (u : Plane → ℝ) :
    ∃ (L : Plane →L[ℝ] ℝ) (b : ℝ), poissonReferenceP1 u = fun x => L x + b := by
  refine ⟨(u (referenceTriangleVertex 1) - u (referenceTriangleVertex 0)) • triangleCoordinate 0 +
    (u (referenceTriangleVertex 2) - u (referenceTriangleVertex 0)) • triangleCoordinate 1,
    u (referenceTriangleVertex 0), ?_⟩
  funext x
  simp [poissonReferenceP1, Approximation.nodalInterp_apply, Fin.sum_univ_three, baryCoord,
    triangleCoordinate]
  ring

/-- Subtracting the affine reference interpolant leaves the weak Hessian unchanged. -/
theorem poissonReferenceP1_hessian (u : Plane → ℝ)
    (hu : MemSobolev u 2 2 referenceTriangle volume) :
    weakIteratedFDeriv 2 (u - poissonReferenceP1 u) referenceTriangle volume
      =ᵐ[volume.restrict (referenceTriangle : Set Plane)]
        weakIteratedFDeriv 2 u referenceTriangle volume := by
  obtain ⟨L, b, hP⟩ := referenceP1_affine u
  have hc : ContDiff ℝ 2 (poissonReferenceP1 u) := by
    rw [hP]
    exact L.contDiff.add contDiff_const
  have hD : iteratedFDeriv ℝ 2 (poissonReferenceP1 u) = 0 := by
    have hL : fderiv ℝ (poissonReferenceP1 u) = fun _ => L := by
      rw [hP]
      funext x
      exact (L.hasFDerivAt.add_const b).fderiv
    have h₁ : iteratedFDeriv ℝ 1 (poissonReferenceP1 u) =
        fun _ => (continuousMultilinearCurryFin1 ℝ Plane ℝ).symm L := by
      funext x
      ext v
      rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply, hL]
    rw [iteratedFDeriv_succ_eq_comp_left, h₁]
    funext x
    simp
  have hzero := hc.contDiffOn.hasWeakIteratedFDerivOn (Ω := referenceTriangle)
    (μ := volume) (m := 2) le_rfl
  rw [hD] at hzero
  have hh := (hu.hasWeakIteratedFDerivOn le_rfl).sub hzero
  filter_upwards [(ae_restrict_iff' referenceTriangle.isOpen.measurableSet).2
    hh.weakIteratedFDeriv_ae_eq] with x hx
  simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using hx

/-- The local P₁ squared gradient error has the factor $h_T^2$ with a constant
proportional to $1/\sin^2\theta_T$. The input function is the continuous
representative used for nodal evaluation. -/
theorem poissonTriangle_localInterpolation_tensor :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Cell) (u : Plane → ℝ),
      MemSobolev u 2 2 (poissonTriangleOpen T) volume →
      ContinuousOn (poissonTrianglePullback T u) (closure (referenceTriangle : Set Plane)) →
      poissonTriangleDerivativeSq (poissonTriangleOpen T) 1 (u - poissonTriangleP1 T u) ≤
        (C * poissonTriangleSize T ^ 2 / Real.sin (poissonTriangleMinAngle T) ^ 2) *
          poissonTriangleDerivativeSq (poissonTriangleOpen T) 2 u := by
  obtain ⟨c, hc, hreference⟩ := lemma_1_12_tensor
  refine ⟨64 * c ^ 2, by positivity, fun T u hu hcontinuous => ?_⟩
  let h := poissonTriangleSize T
  let A := poissonTriangleArea T
  let s := Real.sin (poissonTriangleMinAngle T)
  have hA : 0 < A := poissonTriangleArea_pos T
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (poissonTriangleMinAngle_pos T)
    ((poissonTriangleMinAngle_le_pi_div_three T).trans_lt (by linarith [Real.pi_pos]))
  have harea : h ^ 2 * s ≤ 4 * A := by linarith [(proposition_1_14 T).1]
  have hratio : h ^ 2 / A ≤ 4 / s := (div_le_div_iff₀ hA hs).2 harea
  have href := triangle_pullback_memSobolev T hu
  have hB := triangle_sq_seminorm_compare href hc le_rfl
    (hreference _ href hcontinuous)
  have hT := lemma_1_13_tensor T hu
  have h1 := lemma_1_11 T (hu.mono_order (by decide : (1 : ℕ∞) ≤ 2))
  refine h1.trans ?_
  refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (sq_nonneg c))
    (by positivity)).trans ?_
  have hfactor : 2 * h ^ 2 / A * (c ^ 2 * (2 * h ^ 4 / A)) =
      4 * c ^ 2 * h ^ 2 * (h ^ 2 / A) ^ 2 := by ring
  rw [← mul_assoc, mul_assoc (2 * h ^ 2 / A), ← mul_assoc (c ^ 2), ← mul_assoc, hfactor]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ 4 * c ^ 2 * h ^ 2 * (4 / s) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 2) (by positivity)
    _ = _ := by ring


/-- An $H^2$ function on the reference triangle admits a continuous
representative for nodal evaluation on the closed triangle. -/
theorem referenceTriangle_H2_exists_continuous_representative {u : FlowSpace 2 → ℝ}
    (hu : MemSobolev u 2 2 referenceTriangle volume) :
    ∃ v : FlowSpace 2 → ℝ, Continuous v ∧
      v =ᵐ[volume.restrict (referenceTriangle : Set (FlowSpace 2))] u := by
  have hmi : MemSobolevMultiIndex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis u 2 2
      referenceTriangle volume := hu.memSobolevMultiIndex
  obtain ⟨w, hw⟩ := hmi.exists_sobolevMultiIndex
  obtain ⟨_, _, _, _, _, _, hrep⟩ :=
    SobolevEuclidean.exists_forall_continuous_ae_eq_of_order_of_hasSobolevExtension
      (m := 2) (p := 2) isSobolevExtensionDomainAll_referenceTriangle
      (Or.inl (le_refl (2 : ℕ))) (by norm_num)
  obtain ⟨v, hvc, hvae, _, _⟩ := hrep w
  exact ⟨v, hvc, hvae.symm.trans hw⟩

end TriangleEstimates

end ElmanSilvesterWathen.Chapter01
