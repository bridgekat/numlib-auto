/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section03
import Numlib.Analysis.Sobolev.Inequality.Poincare
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.ContDiffDomain
import Numlib.Analysis.Sobolev.Boundary.Polygon.Trace
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section04
import Numlib.Geometry.Euclidean.TriangleShape
import Numlib.Analysis.Matrix.OperatorNorm
import Numlib.FiniteElement.Interpolation
import Numlib.Analysis.PDE.Elliptic.Regularity
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Elman, Silvester and Wathen, Section 1.5: Theory of errors

For conforming Poisson trial and test spaces, the Galerkin error is orthogonal to the discrete test
functions in the gradient pairing. This yields an attained best approximation property in the energy
seminorm and the full Sobolev-norm estimate when the exact and discrete essential traces agree and
the gradient controls the homogeneous norm. This material accompanies Chapter 1 of
[elman2014finite].

## Main results

* Definitions 1.1 and 1.4, `ElmanSilvesterWathen.Chapter01.definition_1_1` and
  `ElmanSilvesterWathen.Chapter01.definition_1_4`, identify the $L^2$ and $H^1$ norms.
* Lemmas 1.2 and 1.5 give the Poincaré–Friedrichs and trace estimates. Proposition 1.6 gives norm
  equivalence on the zero essential-trace space, and `weakPoisson_existsUnique` gives existence and
  uniqueness for admissible mixed data. The trace and compact inclusion used in the mixed inequality
  are supplied on bounded $C^1$ domains and triangulated polygons without slits.
* The remark after Lemma 1.5, `ElmanSilvesterWathen.Chapter01.noL2BoundaryTraceBound`, rules out a
  volume $L^2$ bound for the surface trace, even on restrictions of smooth fields.
* Definitions 1.8 and 1.9 record the $H^2$ norm and homogeneous $H^2$ regularity.
* In §1.5.1, Lemma 1.11 transfers the local P₁ gradient error to the reference triangle. Proposition
  1.14 proves the area bounds in terms of the minimum angle, and Definition 1.15 records the angle
  condition for a mesh family.
* Lemma 1.12 gives reference Bramble–Hilbert and Hessian invariance. Lemma 1.13 gives the exact
  affine change of variables and the printed bound with the mixed derivative counted once. The local
  tensor estimate gives explicit angle dependence in the interpolation rate.
* Theorem 1.10 applies the assembled P₁ gradient estimate to the Poisson Galerkin solution.
  Proposition 1.16 gives the shape-independent meshwise squared $L^2$ estimate. Both use the
  multi-index Hessian seminorm of the book.
* Proposition 1.17 gives the aspect factors for the affine rectangle. Definition 1.18 records the
  uniform aspect condition, and Theorem 1.19 gives the Q₁ Galerkin rate once the conforming vertex
  interpolant is admissible.
* On edge-to-edge axis-aligned rectangle meshes with a certified triangular refinement, shared
  corner data give the conforming Q₁ Sobolev space and nodal equivalence. Theorem 1.19 applies to
  the assembled essential lift.
* Proposition 1.22 gives the exact square transfer of the Q₂ interpolation error and
  third-derivative seminorm. The rectangular branch of Theorem 1.21 combines the tensor
  interpolation estimate, Sobolev summation and Galerkin orthogonality.

## Deviations from the source

* **Lemma 1.2 and Proposition 1.6** (correction). In the mixed case the constant depends on the
  domain and the essential boundary part. `MixedPoincareCounterexample` proves failure of a uniform
  bound on the smooth unit disk. The enclosing-square bound applies in the full Dirichlet estimate
  for an axis-aligned square.
* **Definition 1.9** (reading). The regularity bound uses the homogeneous boundary problem because
  its right-hand side depends only on the interior source.
* **Theorem 1.10 and Proposition 1.16** (reading). Nodal values use a closure-continuous
  representative of the $H^2$ solution. Bounded Sobolev extension domains supply such a
  representative. For nonzero data the discrete lift matches the exact solution at the designated
  Dirichlet nodes. For homogeneous data on a selected union of boundary edges, those nodal values
  follow from vanishing Sobolev trace.

* **Equations (1.79) and (1.84)** (correction). The tensor interpolant can have nonzero mixed
  derivatives of the indicated total order. The error bound comes from Bramble–Hilbert and
  reproduction of polynomials of the indicated total degree.

## Not formalized

* Trace and compact inclusion for general bounded Lipschitz domains, geometric verification for
  essential partitions that cut mesh edges, and a posteriori estimates are pending.
* Edge-to-edge rectangular assembly uses a supplied refinement and boundary certificate. The
  higher-order construction is in `RectangularTensorAssembly`. Hanging-node constraints and general
  bilinear-mapped quadrilaterals are pending. The higher-order triangular branch of Theorem 1.21 is
  in `TriangularPolynomialError`.

* **Theorem 1.24 and Remark 1.28, general estimator bounds.** Reliability and efficiency beyond the
  formalized mesh classes require shape-uniform patch interpolation and trace liftings.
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
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : FlowSpace 2) (Real.exp_pos (-t))] with y hy
    exact poissonMixedLogCutoff_eq_zero ht (mem_ball_zero_iff.mp hy).le
  · have hlog : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : FlowSpace 2 => Real.log (‖y‖ ^ 2)) x :=
      ((show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (id : FlowSpace 2 → FlowSpace 2) from
        contDiff_id).norm_sq ℝ |>.contDiffAt).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
    have hcomp := Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const (c := (1 : ℝ))).add (hlog.div_const (2 * t)))
    refine hcomp.congr_of_eventuallyEq ?_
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

/-- The minimum angle of a triangle is at most each of its three angles. -/
theorem poissonTriangleMinAngle_le (T : Cell) (i : Fin 3) :
    poissonTriangleMinAngle T ≤ T.triangleAngle i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- The minimum angle of a triangle equals one of its vertex angles. -/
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

/-- Every nondegenerate triangle has positive area. -/
theorem poissonTriangleArea_pos (T : Cell) : 0 < poissonTriangleArea T := by
  have hdet := triangle_det_ne_zero' _ _ _
    ((triangle_affineIndependent_iff T.points).mp T.independent)
  linarith [abs_pos.mpr hdet, triangle_area_det T]

/-- Every angle in a nondegenerate triangle, including its minimum angle, is positive. -/
theorem poissonTriangleMinAngle_pos (T : Cell) : 0 < poissonTriangleMinAngle T := by
  obtain ⟨i, hi⟩ := poissonTriangleMinAngle_attained T
  rw [hi]
  have h := T.triangleAngle_nonneg i
  by_contra! hn
  have hz := le_antisymm hn h
  have ha := poissonTriangle_area_sine T i
  rw [hz, Real.sin_zero, zero_mul] at ha
  linarith [poissonTriangleArea_pos T]

/-- The minimum angle of a triangle is at most one third of $π$. -/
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
    nlinarith [mul_le_mul_of_nonneg_left (htb.trans (add_le_add_left hca a)) (show 0 ≤ b
      from dist_nonneg)]
  · rw [max_eq_left hba] at hmax
    have e := le_antisymm hmax ha
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (hta.trans (add_le_add_left hcb b)) (show 0 ≤ a
      from dist_nonneg)]

/-- **Proposition 1.14** of [elman2014finite], (1.74). The area is bounded
above and below by the square of the longest edge times the sine of the
smallest angle, with the constants printed in the source. -/
theorem proposition_1_14 (T : Cell) :
    poissonTriangleSize T ^ 2 / 4 * Real.sin (poissonTriangleMinAngle T) ≤ poissonTriangleArea T ∧
      poissonTriangleArea T ≤
      poissonTriangleSize T ^ 2 / 2 * Real.sin (poissonTriangleMinAngle T) := by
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
    Matrix.lpOpNorm_two_le_frobenius_norm M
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
      (triangleJacobian (T.points 0) (T.points 1)
      (T.points 2))ᵀ.toEuclideanLin.toContinuousLinearMap :=
    congrArg LinearMap.toContinuousLinearMap (poissonTriangleLinearPart_matrix T)
  have hLi : ((poissonTriangleLinearPart T).symm : Plane →L[ℝ] Plane) =
      ((triangleJacobian (T.points 0) (T.points 1)
      (T.points 2))ᵀ)⁻¹.toEuclideanLin.toContinuousLinearMap :=
    congrArg LinearMap.toContinuousLinearMap (poissonTriangleLinearPart_inv_matrix T)
  have hsum : ‖T.points 1 - T.points 0‖ ^ 2 + ‖T.points 2 - T.points 0‖ ^ 2 ≤
      2 * poissonTriangleSize T ^ 2 := by
        linarith [triangle_edge_sq_le T 1, triangle_edge_sq_le T 2]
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
    |LinearMap.det (poissonTriangleLinearPart T : Plane →ₗ[ℝ] Plane)| =
      2 * poissonTriangleArea T := by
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
  have hreal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h'.sobolevSeminorm_ne_top) h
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
    (poissonTriangleLinearPart T) (T.points 0) (triangle_linear_image T)
      (reference_bary_memSobolev i)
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
    simpa only [Function.comp_apply, fderiv_const_apply, Pi.zero_apply] using
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Plane) ℝ).symm.map_zero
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

/-- The global conforming P₁ interpolant, with one sampled value per distinct mesh vertex. -/
noncomputable def poissonP1Interpolant {D : Opens Plane} (𝒯 : Triangulation D)
    (u : Plane → ℝ) : 𝒯.polySpace 2 1 :=
  (globalSimplicialNodalSpaces (conformingTriangleP1 𝒯)).symm fun i => u i.val

/-- Interpolation takes the prescribed values at the global vertices. -/
theorem poissonP1Interpolant_apply_node {D : Opens Plane} (𝒯 : Triangulation D)
    (u : Plane → ℝ) (i : TriangleGlobalNode 𝒯 referenceTriangleVertex) :
    𝒯.polySpaceRep 2 (poissonP1Interpolant 𝒯 u) i.val = u i.val :=
  congrFun ((globalSimplicialNodalSpaces (conformingTriangleP1 𝒯)).apply_symm_apply _) i

/-- The open simplex of a triangulation cell equals that cell’s designated open set. -/
@[simp]
theorem poissonTriangleOpen_simplex {D : Opens Plane} (𝒯 : Triangulation D) (T : 𝒯.elems) :
    poissonTriangleOpen (poissonTriangleSimplex 𝒯 T) = 𝒯.Kopens T := rfl

/-- On each closed cell the global interpolant is exactly its mapped P₁ nodal interpolant. -/
theorem poissonP1Interpolant_eqOn_cell {D : Opens Plane} (𝒯 : Triangulation D)
    (u : Plane → ℝ) (T : 𝒯.elems) :
    EqOn (𝒯.polySpaceRep 2 (poissonP1Interpolant 𝒯 u))
      (poissonTriangleP1 (poissonTriangleSimplex 𝒯 T) u) (𝒯.closedK T) := by
  intro x hx
  rw [poissonP1Interpolant, globalNodalInterp_on_cell (conformingTriangleP1 𝒯) _ T hx]
  unfold poissonTriangleP1
  rw [Approximation.nodalInterp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  rfl

private theorem closedK_eq_convexHull_vertices {D : Opens Plane}
    (𝒯 : Triangulation D) (T : 𝒯.elems) : 𝒯.closedK T = convexHull ℝ (Set.range T.val) := by
  refine subset_antisymm ?_
    (convexHull_min ?_ (convex_closedTriangle (T.val 0) (T.val 1) (T.val 2)))
  · rintro _ ⟨x, hx, rfl⟩
    change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 at hx
    rw [triangleAffine_eq_barycentric]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) (sum_baryCoord x) (fun i _ => ?_)
    · fin_cases i
      · change 0 ≤ 1 - x 0 - x 1
        linarith [hx.2.2]
      · exact hx.1
      · exact hx.2.1
    · exact subset_convexHull ℝ _ ⟨i, by fin_cases i <;> rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact 𝒯.vertex_mem_closedK T i

/-- The diameter of an open triangle equals the length of its longest edge. -/
theorem poissonTriangleSize_eq_diam_K {D : Opens Plane} (𝒯 : Triangulation D)
    (T : 𝒯.elems) : poissonTriangleSize (poissonTriangleSimplex 𝒯 T) = Metric.diam (𝒯.K T) := by
  calc
    _ = Metric.diam (convexHull ℝ (Set.range T.val)) := (convexHull_diam _).symm
    _ = Metric.diam (𝒯.closedK T) := by rw [closedK_eq_convexHull_vertices]
    _ = _ := by rw [← 𝒯.closure_K T, Metric.diam_closure]

private theorem poissonTriangleSize_le_meshSize {D : Opens Plane} (𝒯 : Triangulation D)
    (T : 𝒯.elems) : poissonTriangleSize (poissonTriangleSimplex 𝒯 T) ≤ 𝒯.meshSize :=
  (poissonTriangleSize_eq_diam_K 𝒯 T).trans_le (𝒯.diam_le_meshSize T)

private theorem triangle_pullback_continuousOn (T : Cell) {u : Plane → ℝ}
    (hu : ContinuousOn u (closure ((poissonTriangleOpen T : Opens Plane) : Set Plane))) :
    ContinuousOn (poissonTrianglePullback T u) (closure (referenceTriangle : Set Plane)) := by
  have hf : Continuous (fun x => poissonTriangleLinearPart T x + T.points 0) :=
    (poissonTriangleLinearPart T).continuous.add continuous_const
  have hm : MapsTo (fun x => poissonTriangleLinearPart T x + T.points 0)
      (referenceTriangle : Set Plane) (poissonTriangleOpen T) := by
    intro x hx
    rw [← triangle_linear_image T]
    exact mem_image_of_mem _ hx
  exact hu.comp hf.continuousOn (hm.closure hf)

/-- A squared planar Sobolev seminorm sums over the cells of a conforming triangulation. -/
theorem triangleDerivativeSq_eq_sum {D : Opens Plane} (𝒯 : Triangulation D) {m : ℕ}
    {v : Plane → ℝ} (hv : MemSobolev v m 2 D volume) :
    poissonTriangleDerivativeSq D m v = ∑ T, poissonTriangleDerivativeSq (𝒯.Kopens T) m v := by
  have h := 𝒯.sobolevSeminorm_rpow_eq_sum (p := 2) ENNReal.ofNat_ne_top hv
  simp only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), ENNReal.rpow_natCast] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun T _ => ENNReal.pow_ne_top
    (hv.mono_set (𝒯.Kopens_le T)).sobolevSeminorm_ne_top)] at he
  simpa only [poissonTriangleDerivativeSq, ENNReal.toReal_pow] using he

private theorem triangleDerivativeSq_mem_eqOn {D : Opens Plane} {m : ℕ} {v w : Plane → ℝ}
    (h : EqOn v w (D : Set Plane)) :
    poissonTriangleDerivativeSq D m v = poissonTriangleDerivativeSq D m w := by
  unfold poissonTriangleDerivativeSq
  rw [sobolevSeminorm_congr_ae ((ae_restrict_mem D.isOpen.measurableSet).mono fun x hx => h hx)]

private theorem poissonP1_error_memSobolev {D : Opens Plane} (𝒯 : Triangulation D)
    {v : Plane → ℝ} (hv : MemSobolev v 2 2 D volume) :
    MemSobolev (v - 𝒯.polySpaceRep 2 (poissonP1Interpolant 𝒯 v)) 1 2 D volume := by
  let I := poissonP1Interpolant 𝒯 v
  exact (hv.mono_order (by decide : (1 : ℕ∞) ≤ 2)).sub
    ((SobolevMultiIndex.memSobolev_fn I.val).congr_ae (𝒯.fn_ae_eq_polySpaceRep 2 I))

private theorem poissonP1_error_sq_eq_sum {D : Opens Plane} (𝒯 : Triangulation D)
    {v : Plane → ℝ} (hv : MemSobolev v 2 2 D volume) {m : ℕ} (hm : m ≤ 1) :
    poissonTriangleDerivativeSq D m (v - 𝒯.polySpaceRep 2 (poissonP1Interpolant 𝒯 v)) =
      ∑ T, poissonTriangleDerivativeSq (𝒯.Kopens T) m
        (v - poissonTriangleP1 (poissonTriangleSimplex 𝒯 T) v) := by
  rw [triangleDerivativeSq_eq_sum 𝒯 ((poissonP1_error_memSobolev 𝒯 hv).mono_order
    (by exact_mod_cast hm))]
  refine Finset.sum_congr rfl fun T _ => triangleDerivativeSq_mem_eqOn fun x hx => ?_
  exact congrArg (v x - ·) (poissonP1Interpolant_eqOn_cell 𝒯 v T (𝒯.K_subset_closedK T hx))

/-- The assembled squared gradient error is bounded by the sum of the local
estimates, with the smallest angle retained separately for each element. -/
theorem poissonP1Interpolation_gradient_le_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (𝒯 : Triangulation D) (v : Plane → ℝ),
      MemSobolev v 2 2 D volume → ContinuousOn v (closure (D : Set Plane)) →
      poissonTriangleDerivativeSq D 1 (v - 𝒯.polySpaceRep 2 (poissonP1Interpolant 𝒯 v)) ≤
        C * ∑ T, (poissonTriangleSize (poissonTriangleSimplex 𝒯 T) ^ 2 /
          Real.sin (poissonTriangleMinAngle (poissonTriangleSimplex 𝒯 T)) ^ 2) *
            poissonTriangleDerivativeSq (𝒯.Kopens T) 2 v := by
  obtain ⟨C, hC, hlocal⟩ := poissonTriangle_localInterpolation_tensor
  refine ⟨C, hC, fun {D} 𝒯 v hv hc => ?_⟩
  rw [poissonP1_error_sq_eq_sum 𝒯 hv le_rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  have h := hlocal (poissonTriangleSimplex 𝒯 T) v
    (by simpa using hv.mono_set (𝒯.Kopens_le T))
    (triangle_pullback_continuousOn _ (by
      simpa using hc.mono (closure_mono (𝒯.K_subset T))))
  simpa only [poissonTriangleOpen_simplex, mul_div_assoc, mul_assoc] using h

/-- Uniform minimum angles give a mesh-independent first-order interpolation
rate in the gradient, stated here with squared norms. -/
theorem poissonP1Interpolation_gradient_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (𝒯 : Triangulation D) (v : Plane → ℝ),
      MemSobolev v 2 2 D volume → ContinuousOn v (closure (D : Set Plane)) →
      ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 3 →
      (∀ T, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex 𝒯 T)) →
      poissonTriangleDerivativeSq D 1 (v - 𝒯.polySpaceRep 2 (poissonP1Interpolant 𝒯 v)) ≤
        (C / Real.sin θ ^ 2 * 𝒯.meshSize ^ 2) * poissonTriangleDerivativeSq D 2 v := by
  obtain ⟨C, hC, h⟩ := poissonP1Interpolation_gradient_le_sum
  refine ⟨C, hC, fun {D} 𝒯 v hv hc θ hθ hθ' hangle => (h 𝒯 v hv hc).trans ?_⟩
  rw [triangleDerivativeSq_eq_sum 𝒯 hv, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  let Δ := poissonTriangleSimplex 𝒯 T
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ (hθ'.trans_lt (by linarith [Real.pi_pos]))
  have hsin : Real.sin θ ≤ Real.sin (poissonTriangleMinAngle Δ) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      ((poissonTriangleMinAngle_le_pi_div_three Δ).trans (by linarith [Real.pi_pos])) (hangle T)
  have hr : poissonTriangleSize Δ ^ 2 / Real.sin (poissonTriangleMinAngle Δ) ^ 2 ≤
      𝒯.meshSize ^ 2 / Real.sin θ ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hs)
      (pow_le_pow_left₀ hs.le hsin 2) |>.trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ Metric.diam_nonneg
        (poissonTriangleSize_le_meshSize 𝒯 T) 2) (sq_nonneg _))
  calc
    _ ≤ C * ((𝒯.meshSize ^ 2 / Real.sin θ ^ 2) * poissonTriangleDerivativeSq (𝒯.Kopens T) 2 v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (sq_nonneg _)) hC
    _ = _ := by ring

private theorem referenceP1_L2_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Plane → ℝ,
      MemSobolev u 2 2 referenceTriangle volume →
      ContinuousOn u (closure (referenceTriangle : Set Plane)) →
      sobolevSeminorm (u - poissonReferenceP1 u) 0 2 referenceTriangle volume ≤
        ENNReal.ofReal C * sobolevSeminorm u 2 2 referenceTriangle volume := by
  exact FiniteElement.sobolevSeminorm_sub_nodalInterp_le
    isSobolevExtensionDomainAll_referenceTriangle isBounded_referenceTriangle
    convex_referenceTriangle.isPreconnected (k := 1) (m := 0) (by omega) (by norm_num)
    referenceTriangleVertex baryCoord referenceTriangleVertex_mem_closure
    (fun i => (reference_bary_memSobolev i).mono_order (by decide : (0 : ℕ∞) ≤ 1))
    (fun q hq x _ => poissonReferenceP1_reproduces q hq x)

private theorem triangle_L2_affine (T : Cell) {v : Plane → ℝ}
    (hv : MemSobolev v 0 2 (poissonTriangleOpen T) volume) :
    poissonTriangleDerivativeSq (poissonTriangleOpen T) 0 v ≤
      (2 * poissonTriangleArea T) *
        poissonTriangleDerivativeSq referenceTriangle 0 (poissonTrianglePullback T v) := by
  have h := sobolevSeminorm_le_comp_affine_of_image _ _ (triangle_linear_image T) hv
  rw [triangle_linear_det_area T, ← Real.sqrt_eq_rpow, pow_zero, one_mul] at h
  exact triangle_sq_seminorm_compare (triangle_pullback_memSobolev T hv) (by positivity)
    (Real.sq_sqrt (mul_nonneg (by norm_num) (poissonTriangleArea_pos T).le)).le h

private theorem triangle_localInterpolation_L2 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Cell) (v : Plane → ℝ),
      MemSobolev v 2 2 (poissonTriangleOpen T) volume →
      ContinuousOn (poissonTrianglePullback T v) (closure (referenceTriangle : Set Plane)) →
      poissonTriangleDerivativeSq (poissonTriangleOpen T) 0 (v - poissonTriangleP1 T v) ≤
        (C * poissonTriangleSize T ^ 4) *
        poissonTriangleDerivativeSq (poissonTriangleOpen T) 2 v := by
  obtain ⟨c, hc, hreference⟩ := referenceP1_L2_le
  refine ⟨4 * c ^ 2, by positivity, fun T v hv hcontinuous => ?_⟩
  have hφ (i : Fin 3) := memSobolev_comp_affine_inv
    (poissonTriangleLinearPart T) (T.points 0) (triangle_linear_image T)
      (reference_bary_memSobolev i)
  have hP : MemSobolev (poissonTriangleP1 T v) 1 2 (poissonTriangleOpen T) volume :=
    FiniteElement.memSobolev_nodalInterp hφ v
  have he : poissonTrianglePullback T (v - poissonTriangleP1 T v) =
      poissonTrianglePullback T v - poissonReferenceP1 (poissonTrianglePullback T v) := by
    rw [← poissonTriangleP1_pullback]
    rfl
  have hloc := triangle_L2_affine T ((hv.mono_order (by decide : (1 : ℕ∞) ≤ 2)).sub hP
    |>.mono_order (by decide : (0 : ℕ∞) ≤ 1))
  rw [he] at hloc
  have href := triangle_pullback_memSobolev T hv
  have hB := triangle_sq_seminorm_compare href hc le_rfl (hreference _ href hcontinuous)
  have hT := lemma_1_13_tensor T hv
  refine hloc.trans ((mul_le_mul_of_nonneg_left (hB.trans
    (mul_le_mul_of_nonneg_left hT (sq_nonneg c)))
      (mul_nonneg (by norm_num) (poissonTriangleArea_pos T).le)).trans_eq ?_)
  have hA := (poissonTriangleArea_pos T).ne'
  field_simp
  ring

/-- The shape-independent meshwise squared L² estimate, in the weak tensor
seminorm. The cellwise weights retain the local edge lengths. -/
theorem poissonP1Interpolation_L2_tensor :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (𝒯 : Triangulation D) (v : Plane → ℝ),
      MemSobolev v 2 2 D volume → ContinuousOn v (closure (D : Set Plane)) →
      poissonTriangleDerivativeSq D 0 (v - 𝒯.polySpaceRep 2 (poissonP1Interpolant 𝒯 v)) ≤
        C * ∑ T, poissonTriangleSize (poissonTriangleSimplex 𝒯 T) ^ 4 *
          poissonTriangleDerivativeSq (𝒯.Kopens T) 2 v := by
  obtain ⟨C, hC, hlocal⟩ := triangle_localInterpolation_L2
  refine ⟨C, hC, fun {D} 𝒯 v hv hc => ?_⟩
  rw [poissonP1_error_sq_eq_sum 𝒯 hv (by decide : 0 ≤ 1), Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  have h := hlocal (poissonTriangleSimplex 𝒯 T) v
    (by simpa using hv.mono_set (𝒯.Kopens_le T))
    (triangle_pullback_continuousOn _ (by simpa using hc.mono (closure_mono (𝒯.K_subset T))))
  simpa only [poissonTriangleOpen_simplex, mul_assoc] using h

/-- The squared second-derivative seminorm of Definition 1.8. Each multi-index
of order two appears once, including the mixed derivative. -/
noncomputable def poissonHessianSq {D : Opens Plane} (u : SobolevEuclidean 2 2 2 D) : ℝ :=
  ∑ α : MultiIndexEq (Fin 2) 2, ‖topDeriv u α‖ ^ 2

/-- The squared top-order seminorm in the book's multi-index convention.
Every weak multi-index of order `m` is counted once. -/
noncomputable def poissonTopDerivativeSq {D : Opens Plane} {m : ℕ}
    (u : SobolevEuclidean 2 m 2 D) : ℝ :=
  ∑ α : MultiIndexEq (Fin 2) m, ‖topDeriv u α‖ ^ 2

/-- The squared top-order derivative quantity of a Sobolev function is nonnegative. -/
theorem poissonTopDerivativeSq_nonneg {D : Opens Plane} {m : ℕ}
    (u : SobolevEuclidean 2 m 2 D) : 0 ≤ poissonTopDerivativeSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem poissonTopDerivativeSq_eq_topSeminorm {D : Opens Plane} {m : ℕ}
    (u : SobolevEuclidean 2 m 2 D) :
    poissonTopDerivativeSq u = topSeminorm ℝ (basisFun (Fin 2) ℝ).toBasis m 2 D volume u ^ 2 := by
  rw [topSeminorm_apply, PiLp.norm_sq_eq_of_L2, poissonTopDerivativeSq]

set_option maxHeartbeats 400000 in
-- The estimate passes through sums of `Lp` seminorms over a dependent family of multi-indices.
/-- The squared tensor operator seminorm is controlled by the squared multi-index
seminorm with a constant independent of the domain and of the function. -/
theorem poissonTopDerivative_tensorSq_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (u : SobolevEuclidean 2 m 2 D),
      poissonTriangleDerivativeSq D m (SobolevMultiIndex.fn u) ≤ C * poissonTopDerivativeSq u := by
  let b := (basisFun (Fin 2) ℝ).toBasis
  let A (i : Fin m → Fin 2) := ‖basisCoordProd b i‖
  let C : ℝ := ∑ i, A i
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C ^ 2, sq_nonneg C, fun {D} u => ?_⟩
  let μ := volume.restrict (D : Set Plane)
  let α (i : Fin m → Fin 2) : MultiIndexEq (Fin 2) m :=
    ⟨⟨multiIndexCount i, (sum_multiIndexCount i).le⟩, sum_multiIndexCount i⟩
  let d (i : Fin m → Fin 2) : Plane → ℝ := weakDeriv u (α i).val
  have hpoint : ∀ᵐ x ∂μ, ‖weakIteratedFDeriv m (fn u) D volume x‖ ≤
      ∑ i, A i * ‖d i x‖ := by
    have heq : ∀ᵐ x ∂μ, ∀ i, d i x = weakIteratedFDeriv m (fn u) D volume x (fun j => b (i j)) :=
      ae_all_iff.2 fun i => weakDeriv_multiIndexCount_ae_eq u le_rfl i
    filter_upwards [heq] with x hx
    exact (ContinuousMultilinearMap.norm_le_sum_norm_basisCoordProd_mul b _).trans
      (Finset.sum_le_sum fun i _ => by rw [hx i])
  have hnorm (i : Fin m → Fin 2) : ‖weakDeriv u (α i).val‖ ≤
      topSeminorm ℝ b m 2 D volume u := PiLp.norm_apply_le (topDeriv u) (α i)
  have ht : sobolevSeminorm (fn u) m 2 D volume ≤
      ENNReal.ofReal C * ENNReal.ofReal (topSeminorm ℝ b m 2 D volume u) := by
    calc
      _ ≤ eLpNorm (fun x => ∑ i, A i * ‖d i x‖) 2 μ :=
        eLpNorm_mono_ae_real
          ((memSobolev_fn u).memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
          hpoint
      _ ≤ ∑ i, eLpNorm (fun x => A i * ‖d i x‖) 2 μ := by
        have hsum : (fun x => ∑ i, A i * ‖d i x‖) = ∑ i, fun x => A i * ‖d i x‖ := by
          funext x
          simp
        rw [hsum]
        exact eLpNorm_sum_le_of_norm (by norm_num)
      _ ≤ ∑ i, ENNReal.ofReal (A i) * ENNReal.ofReal (topSeminorm ℝ b m 2 D volume u) := by
        refine Finset.sum_le_sum fun i _ => ?_
        change eLpNorm (A i • fun x => ‖d i x‖) 2 μ ≤ _
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (norm_nonneg _),
          eLpNorm_norm _ (Lp.memLp _).aestronglyMeasurable, eLpNorm_weakDeriv]
        gcongr
        exact hnorm i
      _ = _ := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (apply_nonneg _ _)] at hr
  rw [poissonTriangleDerivativeSq, poissonTopDerivativeSq_eq_topSeminorm, ← mul_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2

/-- The order-two case of the uniform top-derivative seminorm comparison. -/
theorem poissonHessian_tensorSq_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (u : SobolevEuclidean 2 2 2 D),
      poissonTriangleDerivativeSq D 2 (SobolevMultiIndex.fn u) ≤ C * poissonHessianSq u :=
  poissonTopDerivative_tensorSq_le 2

/-- The weak derivative seminorm depends only on the almost-everywhere equivalence class. -/
theorem triangleDerivativeSq_ae_eq {D : Opens Plane} {m : ℕ} {v w : Plane → ℝ}
    (h : v =ᵐ[volume.restrict (D : Set Plane)] w) :
    poissonTriangleDerivativeSq D m v = poissonTriangleDerivativeSq D m w := by
  rw [poissonTriangleDerivativeSq, poissonTriangleDerivativeSq, sobolevSeminorm_congr_ae h]

/-- Order zero of the weak tensor seminorm is the ordinary squared L² norm. -/
theorem poissonTriangleDerivativeSq_zero {D : Opens Plane} {v : Plane → ℝ}
    (hv : MemSobolev v 0 2 D volume) :
    poissonTriangleDerivativeSq D 0 v =
      (eLpNorm v 2 (volume.restrict (D : Set Plane))).toReal ^ 2 := by
  have hw :=
    (hasWeakIteratedFDerivOn_zero
    (hv.memLp.locallyIntegrableOn (by norm_num))).weakIteratedFDeriv_ae_eq
  have he : eLpNorm (weakIteratedFDeriv 0 v D volume) 2 (volume.restrict (D : Set Plane)) =
      eLpNorm v 2 (volume.restrict (D : Set Plane)) := by
    refine eLpNorm_congr_norm_ae ?_ hv.memLp.aestronglyMeasurable ?_
    · exact (hv.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
    · filter_upwards [(ae_restrict_iff' D.isOpen.measurableSet).2 hw] with x hx
      rw [hx, LinearIsometryEquiv.norm_map]
  rw [poissonTriangleDerivativeSq, sobolevSeminorm, he]

/-- Order one of the weak tensor seminorm is exactly the squared Euclidean gradient norm. -/
theorem poissonTriangleDerivativeSq_one {D : Opens Plane} (u : SobolevEuclidean 2 1 2 D) :
    poissonTriangleDerivativeSq D 1 (SobolevMultiIndex.fn u) = gradNorm u ^ 2 := by
  let μ := volume.restrict (D : Set Plane)
  let L := continuousMultilinearCurryFin1 ℝ Plane ℝ
  let w := weakIteratedFDeriv 1 (fn u) D volume
  have hw := ((memSobolev_fn u).memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
  have hL := L.continuous.comp_aestronglyMeasurable hw
  have hcoord (i : Fin 2) :
      (fun x => L (w x) (EuclideanSpace.single i 1)) =ᵐ[μ] weakDeriv u (MultiIndexLE.single i) := by
    let m : Fin 1 → Fin 2 := fun _ => i
    have hi : (⟨multiIndexCount m, (sum_multiIndexCount m).le⟩ : MultiIndexLE (Fin 2) 1) =
        MultiIndexLE.single i := by
      apply Subtype.ext
      funext j
      by_cases h : i = j
      · subst j
        simp [m, multiIndexCount]
      · simp [m, multiIndexCount, h]
    have heq := weakDeriv_multiIndexCount_ae_eq u (by decide : 1 ≤ 1) m
    rw [hi] at heq
    filter_upwards [heq] with x hx
    change continuousMultilinearCurryFin1 ℝ Plane ℝ (w x) (EuclideanSpace.single i 1) = _
    rw [continuousMultilinearCurryFin1_apply]
    refine (congrArg (w x) ?_).trans hx.symm
    funext j
    fin_cases j
    simp [m, basisFun_toBasis_apply]
  have he := SobolevEuclidean.eLpNorm_eq_gradNorm_of_forall_ae_eq u hL hcoord
  have hnorm : eLpNorm (fun x => L (w x)) 2 μ = eLpNorm w 2 μ :=
    eLpNorm_congr_norm_ae hL hw (.of_forall fun x => L.norm_map (w x))
  rw [hnorm] at he
  rw [poissonTriangleDerivativeSq, sobolevSeminorm, he, ENNReal.toReal_ofReal (gradNorm_nonneg _)]

/-- Restriction of a weak H² function to an open subdomain. -/
noncomputable def poissonH2Restrict {D U : Opens Plane} (h : U ≤ D)
    (u : SobolevEuclidean 2 2 2 D) : SobolevEuclidean 2 2 2 U :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 2 2 volume h u

/-- **Proposition 1.16** of [elman2014finite]. The squared L² error is the
shape-independent sum of the local edge lengths to the fourth power times the
local weak Hessian squares. A continuous representative of the given H² class
supplies the point values. -/
theorem proposition_1_16 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (𝒯 : Triangulation D)
      (u : SobolevEuclidean 2 2 2 D) (v : Plane → ℝ),
      SobolevMultiIndex.fn u =ᵐ[volume.restrict (D : Set Plane)] v →
      ContinuousOn v (closure (D : Set Plane)) →
      (eLpNorm (v - 𝒯.polySpaceRep 2 (poissonP1Interpolant 𝒯 v)) 2
        (volume.restrict (D : Set Plane))).toReal ^ 2 ≤
        C * ∑ T, poissonTriangleSize (poissonTriangleSimplex 𝒯 T) ^ 4 *
          poissonHessianSq (poissonH2Restrict (𝒯.Kopens_le T) u) := by
  obtain ⟨A, hA, hL2⟩ := poissonP1Interpolation_L2_tensor
  obtain ⟨B, hB, hH⟩ := poissonHessian_tensorSq_le
  refine ⟨A * B, mul_nonneg hA hB, fun {D} 𝒯 u v hv hc => ?_⟩
  have hmem := (memSobolev_fn u).congr_ae hv
  rw [← poissonTriangleDerivativeSq_zero ((poissonP1_error_memSobolev 𝒯 hmem).mono_order
    (by decide : (0 : ℕ∞) ≤ 1))]
  refine (hL2 𝒯 v hmem hc).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  have he : fn (poissonH2Restrict (𝒯.Kopens_le T) u) =ᵐ[volume.restrict (𝒯.K T)] v :=
    (fn_restrictL (𝒯.Kopens_le T) u).trans (ae_restrict_of_ae_restrict_of_subset (𝒯.K_subset T) hv)
  simpa only [poissonTriangleSize, ← mul_assoc, mul_comm B] using
    (mul_le_mul_of_nonneg_left ((triangleDerivativeSq_ae_eq he).symm.trans_le (hH _))
      (pow_nonneg Metric.diam_nonneg 4))

/-- A weak H² function viewed in the energy space. -/
noncomputable def poissonH2ToH1 {D : Opens Plane} (u : SobolevEuclidean 2 2 2 D) :
    SobolevEuclidean 2 1 2 D :=
  toLowerOrder ℝ (basisFun (Fin 2) ℝ).toBasis 2 D volume (by decide : 1 ≤ 2) u

/-- Proposition 1.16 in global form. The planar nodal $P_1$ interpolation error
in $L^2$ is bounded by the square of the longest edge times the weak Hessian
seminorm. The constant is independent of the triangle angles. -/
theorem poissonP1Interpolation_L2_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (𝒯 : Triangulation D)
      (u : SobolevEuclidean 2 2 2 D) (v : Plane → ℝ),
      fn u =ᵐ[volume.restrict (D : Set Plane)] v → ContinuousOn v (closure (D : Set Plane)) →
      ‖fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 D volume
        (poissonH2ToH1 u - (poissonP1Interpolant 𝒯 v).val)‖ ≤
          C * 𝒯.meshSize ^ 2 * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨A, hA, hL2⟩ := poissonP1Interpolation_L2_tensor
  obtain ⟨B, hB, hH⟩ := poissonHessian_tensorSq_le
  refine ⟨Real.sqrt (A * B), Real.sqrt_nonneg _, fun {D} 𝒯 u v hv hc => ?_⟩
  let I := poissonP1Interpolant 𝒯 v
  let e := poissonH2ToH1 u - I.val
  have hrep : fn e =ᵐ[volume.restrict (D : Set Plane)] v - 𝒯.polySpaceRep 2 I :=
    (SobolevMultiIndex.fn_sub _ _).trans (hv.sub (𝒯.fn_ae_eq_polySpaceRep 2 I))
  have hmem := (memSobolev_fn u).congr_ae hv
  have hs := hL2 𝒯 v hmem hc
  rw [← triangleDerivativeSq_ae_eq hrep,
    poissonTriangleDerivativeSq_zero ((memSobolev_fn e).mono_order (by decide : (0 : ℕ∞) ≤ 1))]
    at hs
  have hlocal :
      ∑ T, poissonTriangleSize (poissonTriangleSimplex 𝒯 T) ^ 4 *
          poissonTriangleDerivativeSq (𝒯.Kopens T) 2 v ≤
        𝒯.meshSize ^ 4 * poissonTriangleDerivativeSq D 2 v := by
    rw [triangleDerivativeSq_eq_sum 𝒯 hmem, Finset.mul_sum]
    exact Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ Metric.diam_nonneg (poissonTriangleSize_le_meshSize 𝒯 T) 4)
      (sq_nonneg _)
  have hessian := hH u
  rw [triangleDerivativeSq_ae_eq hv] at hessian
  have hsq : ‖fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 D volume e‖ ^ 2 ≤
      A * (𝒯.meshSize ^ 4 * (B * poissonHessianSq u)) := by
    rw [Lp.norm_def, fnL_apply]
    exact hs.trans (mul_le_mul_of_nonneg_left
      (hlocal.trans (mul_le_mul_of_nonneg_left hessian (by positivity))) hA)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hA hB),
    Real.sq_sqrt (show 0 ≤ poissonHessianSq u from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  convert hsq using 1
  ring

/-- The P₁ mesh interpolation gradient bound in the book's norm conventions. -/
theorem poissonP1Interpolation_gradNorm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (𝒯 : Triangulation D)
      (u : SobolevEuclidean 2 2 2 D) (v : Plane → ℝ),
      fn u =ᵐ[volume.restrict (D : Set Plane)] v → ContinuousOn v (closure (D : Set Plane)) →
      ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 3 →
      (∀ T, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex 𝒯 T)) →
      gradNorm (poissonH2ToH1 u - (poissonP1Interpolant 𝒯 v).val) ≤
        C / Real.sin θ * 𝒯.meshSize * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨A, hA, hg⟩ := poissonP1Interpolation_gradient_le
  obtain ⟨B, hB, hH⟩ := poissonHessian_tensorSq_le
  refine ⟨Real.sqrt (A * B), Real.sqrt_nonneg _, fun {D} 𝒯 u v hv hc θ hθ hθ' hangle => ?_⟩
  let I := poissonP1Interpolant 𝒯 v
  have hrep : fn (poissonH2ToH1 u - I.val) =ᵐ[volume.restrict (D : Set Plane)]
      v - 𝒯.polySpaceRep 2 I :=
    (SobolevMultiIndex.fn_sub _ _).trans (hv.sub (𝒯.fn_ae_eq_polySpaceRep 2 I))
  have hmem := (memSobolev_fn u).congr_ae hv
  have hs := hg 𝒯 v hmem hc θ hθ hθ' hangle
  rw [← triangleDerivativeSq_ae_eq hrep, poissonTriangleDerivativeSq_one] at hs
  have hs' := hH u
  rw [triangleDerivativeSq_ae_eq hv] at hs'
  have hside := hs.trans (mul_le_mul_of_nonneg_left hs' (by positivity))
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ
    (hθ'.trans_lt (by linarith [Real.pi_pos]))
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity [𝒯.meshSize_nonneg])
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hA hB),
    Real.sq_sqrt (show 0 ≤ poissonHessianSq u from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  convert hside using 1
  ring

/-- A P₁ interpolant is in the affine discrete trial space if its essential
nodal values match those used by the discrete lift. -/
theorem poissonP1Interpolant_mem_trial {D : Opens Plane} (𝒯 : Triangulation D)
    (Γnodes : Set Plane) (v g : Plane → ℝ)
    (h : ∀ i : TriangleGlobalNode 𝒯 referenceTriangleVertex, i.val ∈ Γnodes → v i.val = g i.val) :
    let E := conformingTriangleP1 𝒯
    (poissonP1Interpolant 𝒯 v).val ∈ poissonDiscreteSpaces
      ((triangleFreeNodalSpace E Γnodes).map (𝒯.polySpace 2 1).subtype)
      (triangleEssentialNodalLift E Γnodes g).val := by
  let E := conformingTriangleP1 𝒯
  let lift := triangleEssentialNodalLift E Γnodes g
  let I := poissonP1Interpolant 𝒯 v
  change I.val - lift.val ∈ (triangleFreeNodalSpace E Γnodes).map _
  refine ⟨I - lift, ?_, rfl⟩
  apply (triangle_mem_essentialNodalSpace_iff E Γnodes g I).2
  intro i hi
  exact (poissonP1Interpolant_apply_node 𝒯 v i).trans (h i hi)

/-- **Theorem 1.10** of [elman2014finite]. The P₁ Poisson Galerkin method on a
conforming triangulation has first-order gradient convergence under a common
minimum angle. The closure-continuous representative determines the vertex data.
The measured Dirichlet part is covered by designated closed edges and the
essential nodal values agree with those of the interpolant. -/
theorem theorem_1_10 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (𝒯 : Triangulation D)
      (u : SobolevEuclidean 2 2 2 D) (v : Plane → ℝ),
      fn u =ᵐ[volume.restrict (D : Set Plane)] v → ContinuousOn v (closure (D : Set Plane)) →
      ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 3 →
      (∀ T, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex 𝒯 T)) →
      ∀ {B : BoundaryData D} (tr : B.TraceFamily) {Γ Γnodes : Set Plane}, MeasurableSet Γ →
      (∀ x ∈ Γ, ∃ (T : 𝒯.elems) (a b : Fin 3), a ≠ b ∧
        x ∈ segment ℝ (T.val a) (T.val b) ∧ segment ℝ (T.val a) (T.val b) ⊆ Γnodes) →
      ∀ g : Plane → ℝ,
      (∀ i : TriangleGlobalNode 𝒯 referenceTriangleVertex, i.val ∈ Γnodes → v i.val = g i.val) →
      ∀ {σN : Measure Plane} (traceN : SobolevEuclidean 2 1 2 D →L[ℝ] Lp ℝ 2 σN)
        {gD : Lp ℝ 2 (B.σ.restrict Γ)} {gN : Lp ℝ 2 σN}
        {f : Lp ℝ 2 (volume.restrict (D : Set Plane))} {uh : SobolevEuclidean 2 1 2 D},
      isWeakPoissonSolution D (poissonBoundaryTrace tr Γ) traceN gD gN f (poissonH2ToH1 u) →
      isPoissonGalerkinSolution
        ((triangleFreeNodalSpace (conformingTriangleP1 𝒯) Γnodes).map (𝒯.polySpace 2 1).subtype)
        (triangleEssentialNodalLift (conformingTriangleP1 𝒯) Γnodes g).val
        (poissonLoad traceN f gN) uh →
      gradNorm (poissonH2ToH1 u - uh) ≤
      C / Real.sin θ * 𝒯.meshSize * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hinterp⟩ := poissonP1Interpolation_gradNorm_le
  refine ⟨C, hC, fun {D} 𝒯 u v hv hc θ hθ hθ' hangle {B} tr {Γ Γnodes} hΓ hedge
    g hnodes {σN} traceN {gD gN f uh} hu hh => ?_⟩
  have hfree := triangleFreeNodalSpace_le_traceKer (conformingTriangleP1 𝒯)
    tr hΓ hedge poissonP1_isEdgeUnisolvent
  have hmem := poissonP1Interpolant_mem_trial 𝒯 Γnodes v g hnodes
  exact ((theorem_1_3 hfree hu hh).2 ⟨_, hmem, rfl⟩).trans
    (hinterp 𝒯 u v hv hc θ hθ hθ' hangle)

/-- On a bounded Sobolev extension domain, the H² datum admits the
closure-continuous representative used by the nodal interpolant. -/
theorem exists_poissonH2_continuous_representative {D : Opens Plane}
    (hD : IsSobolevExtensionDomainAll 2 D) (hb : Bornology.IsBounded (D : Set Plane))
    (u : SobolevEuclidean 2 2 2 D) :
    ∃ v : Plane → ℝ, fn u =ᵐ[volume.restrict (D : Set Plane)] v ∧
      ContinuousOn v (closure (D : Set Plane)) := by
  let : CompactSpace (closure (D : Set Plane)) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨_, hrep, _⟩ :=
    SobolevEuclidean.exists_isCompactEmbedding_toContinuousMap_of_order (p := (2 : NNReal))
      1 hD (Or.inl le_rfl) (by norm_num) (K := closure (D : Set Plane)) subset_closure
  obtain ⟨v, hv, h, _⟩ := hrep u
  exact ⟨v, h, hv.continuousOn⟩

/-- A bounded Sobolev extension domain provides the continuous representative
for interpolation of a positive-degree H⁽ᵏ⁺¹⁾ datum in two dimensions. -/
theorem exists_poissonHigher_continuous_representative {k : ℕ} (hk : 1 ≤ k) {D : Opens Plane}
    (hD : IsSobolevExtensionDomainAll 2 D) (hb : Bornology.IsBounded (D : Set Plane))
    (u : SobolevEuclidean 2 (k + 1) 2 D) :
    ∃ v : Plane → ℝ, fn u =ᵐ[volume.restrict (D : Set Plane)] v ∧
      ContinuousOn v (closure (D : Set Plane)) := by
  let w : SobolevEuclidean 2 2 2 D :=
    SobolevMultiIndex.toLowerOrder ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      2 D volume (by omega : 2 ≤ k + 1) u
  exact exists_poissonH2_continuous_representative hD hb w

/-- Essential boundary data may be prescribed on a selection of entire
closed mesh edges, including their endpoints for nodal interpolation. -/
def poissonP1EssentialEdges {D : Opens Plane} (𝒯 : Triangulation D)
    (edges : Finset (𝒯.elems × Fin 3)) : Set Plane :=
  triangleEssentialEdgeUnion 𝒯 edges

/-- A finite union of selected triangular cell edges is measurable. -/
theorem measurableSet_poissonP1EssentialEdges {D : Opens Plane} (𝒯 : Triangulation D)
    (edges : Finset (𝒯.elems × Fin 3)) : MeasurableSet (poissonP1EssentialEdges 𝒯 edges) :=
  measurableSet_triangleEssentialEdgeUnion 𝒯 edges

/-- The designated union of closed edges gives the boundary-cover hypothesis
for the nodal trace theorem. -/
theorem poissonP1EssentialEdges_cover {D : Opens Plane} (𝒯 : Triangulation D)
    (edges : Finset (𝒯.elems × Fin 3)) :
    ∀ x ∈ poissonP1EssentialEdges 𝒯 edges, ∃ (T : 𝒯.elems) (a b : Fin 3),
      a ≠ b ∧ x ∈ segment ℝ (T.val a) (T.val b) ∧
        segment ℝ (T.val a) (T.val b) ⊆ poissonP1EssentialEdges 𝒯 edges :=
  triangleEssentialEdgeUnion_cover 𝒯 edges

/-- On selected edges of a conforming triangular mesh, zero $P_1$ nodal data
give zero Sobolev trace on the union of those edges. -/
theorem poissonP1FreeNodalSpace_le_traceKer {D : Opens Plane} (𝒯 : Triangulation D)
    (hI : 𝒯.InteriorEdgesSubset) (edges : Finset (𝒯.elems × Fin 3)) :
    (triangleFreeNodalSpace (conformingTriangleP1 𝒯) (poissonP1EssentialEdges 𝒯 edges)).map
        (𝒯.polySpace 2 1).subtype ≤
      (poissonBoundaryTrace (𝒯.traceFamily hI) (poissonP1EssentialEdges 𝒯 edges)).ker :=
  triangleFreeNodalSpace_le_traceKer (conformingTriangleP1 𝒯) (𝒯.traceFamily hI)
    (measurableSet_poissonP1EssentialEdges 𝒯 edges) (poissonP1EssentialEdges_cover 𝒯 edges)
    poissonP1_isEdgeUnisolvent

/-- A continuous Sobolev representative with zero trace on a union of
boundary edges vanishes at every point of those closed edges. In particular
the homogeneous nodal constraints in Theorem 1.10 follow from the trace data. -/
theorem poissonP1EssentialEdges_eq_zero_of_trace {D : Opens Plane} (𝒯 : Triangulation D)
    (hI : 𝒯.InteriorEdgesSubset) (edges : Finset (𝒯.elems × Fin 3))
    (hboundary : ∀ e ∈ edges, 𝒯.IsBoundaryEdge e.1 e.2)
    (u : SobolevEuclidean 2 1 2 D) {v : Plane → ℝ}
    (hv : fn u =ᵐ[volume.restrict (D : Set Plane)] v)
    (hc : ContinuousOn v (closure (D : Set Plane)))
    (hzero : poissonBoundaryTrace (𝒯.traceFamily hI) (poissonP1EssentialEdges 𝒯 edges) u = 0) :
    EqOn v 0 (poissonP1EssentialEdges 𝒯 edges) :=
  triangleEssentialEdgeUnion_eq_zero_of_trace 𝒯 hI edges hboundary u hv hc hzero

/-- **Theorem 1.10** for homogeneous Dirichlet data on a selected union
of boundary edges. The Sobolev extension hypothesis supplies the continuous
representative, and vanishing trace supplies the essential nodal values. -/
theorem theorem_1_10_homogeneous_edges :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (𝒯 : Triangulation D)
      (_hExt : IsSobolevExtensionDomainAll 2 D) (hI : 𝒯.InteriorEdgesSubset)
      (edges : Finset (𝒯.elems × Fin 3)), (∀ e ∈ edges, 𝒯.IsBoundaryEdge e.1 e.2) →
      ∀ (u : SobolevEuclidean 2 2 2 D) (θ : ℝ), 0 < θ → θ ≤ Real.pi / 3 →
      (∀ T, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex 𝒯 T)) →
      ∀ {σN : Measure Plane} (traceN : SobolevEuclidean 2 1 2 D →L[ℝ] Lp ℝ 2 σN)
        {gN : Lp ℝ 2 σN} {f : Lp ℝ 2 (volume.restrict (D : Set Plane))}
        {uh : SobolevEuclidean 2 1 2 D},
      let Γ := poissonP1EssentialEdges 𝒯 edges
      isWeakPoissonSolution D (poissonBoundaryTrace (𝒯.traceFamily hI) Γ) traceN
        0 gN f (poissonH2ToH1 u) →
      isPoissonGalerkinSolution
        ((triangleFreeNodalSpace (conformingTriangleP1 𝒯) Γ).map (𝒯.polySpace 2 1).subtype)
        0 (poissonLoad traceN f gN) uh →
      gradNorm (poissonH2ToH1 u - uh) ≤
      C / Real.sin θ * 𝒯.meshSize * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hrate⟩ := theorem_1_10
  refine ⟨C, hC, fun {D} 𝒯 hExt hI edges he u θ hθ hθ' hangle {σN} traceN {gN f uh} hu hh => ?_⟩
  obtain ⟨v, hv, hc⟩ := exists_poissonH2_continuous_representative hExt 𝒯.isBounded u
  have ht := (mem_poissonEssentialTraceSpaces D).mp hu.1
  have hz := poissonP1EssentialEdges_eq_zero_of_trace 𝒯 hI edges he _ hv hc ht
  have hlift : triangleEssentialNodalLift (conformingTriangleP1 𝒯)
      (poissonP1EssentialEdges 𝒯 edges) (0 : Plane → ℝ) = 0 := by
    classical
    unfold triangleEssentialNodalLift
    simp
    rfl
  exact hrate 𝒯 u v hv hc θ hθ hθ' hangle (𝒯.traceFamily hI)
    (measurableSet_poissonP1EssentialEdges 𝒯 edges) (poissonP1EssentialEdges_cover 𝒯 edges)
    0 (fun _ hi => hz hi) traceN hu
      (by simpa only [hlift, Submodule.coe_zero] using hh)

end TriangleEstimates

section TriangleBookHessian

open EuclideanSpace MeasureTheory SobolevMultiIndex

local notation "Plane" => FlowSpace 2
local notation "Cell" => Affine.Simplex ℝ Plane 2
private noncomputable def triangleBookBasis : Module.Basis (Fin 2) ℝ Plane :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

local notation "𝓑" => triangleBookBasis

private def triangleHessianTuple : Fin 3 → Fin 2 → Fin 2 :=
  ![![0, 0], ![0, 1], ![1, 1]]

private def triangleHessianIndex (i : Fin 3) : MultiIndexEq (Fin 2) 2 :=
  ⟨⟨multiIndexCount (triangleHessianTuple i), (sum_multiIndexCount _).le⟩, sum_multiIndexCount _⟩

private theorem triangleHessianIndex_zero (i : Fin 3) :
    (triangleHessianIndex i).val.val 0 = 2 - i.val := by
  fin_cases i <;> decide

private theorem triangleHessianIndex_one (i : Fin 3) :
    (triangleHessianIndex i).val.val 1 = i.val := by
  fin_cases i <;> decide

private noncomputable def triangleHessianIndexEquiv : Fin 3 ≃ MultiIndexEq (Fin 2) 2 :=
  Equiv.ofBijective triangleHessianIndex ⟨by
    intro i j h
    apply Fin.ext
    have he := congrArg (fun a : MultiIndexEq (Fin 2) 2 => a.val.val 1) h
    rwa [triangleHessianIndex_one, triangleHessianIndex_one] at he, by
    intro a
    have ha := a.2
    rw [Fin.sum_univ_two] at ha
    let i : Fin 3 := ⟨a.val.val 1, by omega⟩
    refine ⟨i, Subtype.ext (Subtype.ext (funext fun j => ?_))⟩
    fin_cases j
    · change (triangleHessianIndex i).val.val 0 = a.val.val 0
      rw [triangleHessianIndex_zero]
      change 2 - a.val.val 1 = a.val.val 0
      omega
    · exact triangleHessianIndex_one i⟩

private theorem triangleHessian_ae_congr {D : Opens Plane} {u v : Plane → ℝ}
    (hu : MemSobolev u 2 2 D volume)
    (h : u =ᵐ[volume.restrict (D : Set Plane)] v) :
    weakIteratedFDeriv 2 v D volume =ᵐ[volume.restrict (D : Set Plane)]
      weakIteratedFDeriv 2 u D volume :=
  (ae_restrict_iff' D.isOpen.measurableSet).2
    (((hu.hasWeakIteratedFDerivOn le_rfl).congr_ae h
      (Filter.EventuallyEq.refl _ _)).weakIteratedFDeriv_ae_eq)

/-- The three squared coordinate components of the weak Hessian evaluated
on the given pair of directions, indexed by the two coordinates and their mixed pair. -/
noncomputable def poissonTriangleHessianDensity (D : Opens Plane) (u : Plane → ℝ)
    (direction : Fin 2 → Plane) (x : Plane) : ℝ :=
  ∑ i : Fin 3, (weakIteratedFDeriv 2 u D volume x (direction ∘ triangleHessianTuple i)) ^ 2

/-- The squared Hessian seminorm of Definition 1.8 for a representative of an
H² function. The two pure derivatives and one mixed derivative are integrated. -/
noncomputable def poissonTriangleBookHessianSq (D : Opens Plane) (u : Plane → ℝ) : ℝ :=
  ∫ x in (D : Set Plane), poissonTriangleHessianDensity D u 𝓑 x

private theorem triangleHessian_eval_ae {D : Opens Plane}
    (u : SobolevEuclidean 2 2 2 D) (i : Fin 3) :
    (fun x => weakIteratedFDeriv 2 (fn u) D volume x (𝓑 ∘ triangleHessianTuple i))
      =ᵐ[volume.restrict (D : Set Plane)] (weakDeriv u (triangleHessianIndex i).val :
        Plane → ℝ) := by
  exact (weakDeriv_multiIndexCount_ae_eq u (by decide : 2 ≤ 2) (triangleHessianTuple i)).symm

/-- The three coordinate integrals give exactly the existing multi-index weak
Hessian seminorm, for any almost-everywhere representative. -/
theorem poissonTriangleBookHessianSq_eq {D : Opens Plane} (u : SobolevEuclidean 2 2 2 D)
    {v : Plane → ℝ} (hv : fn u =ᵐ[volume.restrict (D : Set Plane)] v) :
    poissonTriangleBookHessianSq D v = poissonHessianSq u := by
  unfold poissonTriangleBookHessianSq
  have ht := triangleHessian_ae_congr (memSobolev_fn u) hv
  have he (i : Fin 3) :
      (fun x => weakIteratedFDeriv 2 v D volume x (𝓑 ∘ triangleHessianTuple i))
        =ᵐ[volume.restrict (D : Set Plane)] (weakDeriv u (triangleHessianIndex i).val :
          Plane → ℝ) :=
    (ht.fun_comp (fun F => F (𝓑 ∘ triangleHessianTuple i))).trans (triangleHessian_eval_ae u i)
  calc
    _ = ∫ x in (D : Set Plane), ∑ i : Fin 3,
        (weakDeriv u (triangleHessianIndex i).val x) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.2 he] with x hx
      unfold poissonTriangleHessianDensity
      exact Finset.sum_congr rfl fun i _ => congrArg (fun s : ℝ => s ^ 2) (hx i)
    _ = ∑ i : Fin 3, ‖topDeriv u (triangleHessianIndex i)‖ ^ 2 := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        change _ = ‖weakDeriv u (triangleHessianIndex i).val‖ ^ 2
        rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
        simp only [pow_two]
      · intro i _
        exact (Lp.memLp (weakDeriv u (triangleHessianIndex i).val)).integrable_sq
    _ = _ := triangleHessianIndexEquiv.sum_comp (fun a => ‖topDeriv u a‖ ^ 2)

/-- **Lemma 1.12** of [elman2014finite]. The P₁ interpolation error on the
reference triangle has the same Hessian seminorm as the data. Its gradient
seminorm is bounded by that Hessian seminorm with a fixed constant. -/
theorem lemma_1_12 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Plane → ℝ,
      MemSobolev v 2 2 referenceTriangle volume →
      ContinuousOn v (closure (referenceTriangle : Set Plane)) →
      Real.sqrt (poissonTriangleDerivativeSq referenceTriangle 1 (v - poissonReferenceP1 v)) ≤
        C * Real.sqrt (poissonTriangleBookHessianSq referenceTriangle (v - poissonReferenceP1 v)) ∧
      poissonTriangleBookHessianSq referenceTriangle (v - poissonReferenceP1 v) =
        poissonTriangleBookHessianSq referenceTriangle v := by
  obtain ⟨A, hA, hgrad⟩ := lemma_1_12_tensor
  obtain ⟨B, hB, hcompare⟩ := poissonHessian_tensorSq_le
  refine ⟨A * Real.sqrt B, mul_nonneg hA (Real.sqrt_nonneg _), fun v hv hc => ?_⟩
  have he : poissonTriangleBookHessianSq referenceTriangle (v - poissonReferenceP1 v) =
      poissonTriangleBookHessianSq referenceTriangle v := by
    apply integral_congr_ae
    filter_upwards [poissonReferenceP1_hessian v hv] with x hx
    simp [poissonTriangleHessianDensity, hx]
  refine ⟨?_, he⟩
  obtain ⟨u, hur⟩ := (hv.memSobolevMultiIndex (b := 𝓑)).exists_sobolevMultiIndex
  rw [he, poissonTriangleBookHessianSq_eq u hur]
  have h₁ := triangle_sq_seminorm_compare hv hA (le_refl (A ^ 2)) (hgrad v hv hc)
  have hrep : poissonTriangleDerivativeSq referenceTriangle 2 v =
      poissonTriangleDerivativeSq referenceTriangle 2 (fn u) :=
    (triangleDerivativeSq_ae_eq (m := 2) hur).symm
  have h₂ := hrep.trans_le (hcompare u)
  have hn : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : poissonTriangleDerivativeSq referenceTriangle 1 (v - poissonReferenceP1 v) ≤
      (A * Real.sqrt B * Real.sqrt (poissonHessianSq u)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hn]
    exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg A)).trans_eq (by ring))
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private theorem triangle_hessianDensity_integrable {D : Opens Plane} {u : Plane → ℝ}
    (hu : MemSobolev u 2 2 D volume) (direction : Fin 2 → Plane) :
    Integrable (poissonTriangleHessianDensity D u direction) (volume.restrict (D : Set Plane)) := by
  unfold poissonTriangleHessianDensity
  refine integrable_finsetSum _ fun i _ => ?_
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Plane) ℝ
    (direction ∘ triangleHessianTuple i)
  exact (ev.comp_memLp' (hu.memLp_weakIteratedFDeriv le_rfl)).integrable_sq

/-- Equation (1.72) of [elman2014finite]. The weak Hessian of the pullback
uses the two mapped basis directions. The exact area Jacobian applies to
the sum of the two pure components and a single mixed component. -/
theorem poissonTriangleBookHessianSq_pullback_eq (T : Cell) {u : Plane → ℝ}
    (hu : MemSobolev u 2 2 (poissonTriangleOpen T) volume) :
    poissonTriangleBookHessianSq referenceTriangle (poissonTrianglePullback T u) =
      (2 * poissonTriangleArea T)⁻¹ * ∫ y in (poissonTriangleOpen T : Set Plane),
        poissonTriangleHessianDensity (poissonTriangleOpen T) u
          (poissonTriangleLinearPart T ∘ 𝓑) y := by
  let D := poissonTriangleOpen T
  let R := referenceTriangle
  let A := poissonTriangleLinearPart T
  let c := T.points 0
  let F : Plane → Plane := fun x => A x + c
  let g := poissonTriangleHessianDensity D u (A ∘ 𝓑)
  let J := 2 * poissonTriangleArea T
  have hJ : 0 < J := mul_pos (by norm_num) (poissonTriangleArea_pos T)
  have hpre : affinePreimage A c D = R :=
    affinePreimage_eq_of_image_eq _ _ (triangle_linear_image T)
  have hw := (hu.hasWeakIteratedFDerivOn (n := 2) le_rfl).comp_affineEquiv A c
  change HasWeakIteratedFDerivOn 2 (poissonTrianglePullback T u) _ (affinePreimage A c D) volume
    at hw
  rw [hpre] at hw
  have hpoint : poissonTriangleHessianDensity R (poissonTrianglePullback T u) 𝓑
      =ᵐ[volume.restrict (R : Set Plane)] fun x => g (F x) := by
    filter_upwards [(ae_restrict_iff' R.isOpen.measurableSet).2 hw.weakIteratedFDeriv_ae_eq]
      with x hx
    simp only [g, F, poissonTriangleHessianDensity, hx,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_apply]
    rfl
  have hder (x : Plane) (_ : x ∈ (R : Set Plane)) :
      HasFDerivWithinAt F A.toContinuousLinearMap (R : Set Plane) x :=
    (A.toContinuousLinearMap.hasFDerivAt.add_const c).hasFDerivWithinAt
  have hinj : Function.Injective F := fun _ _ he => A.injective (add_right_cancel he)
  have hdet : |LinearMap.det (A.toContinuousLinearMap : Plane →ₗ[ℝ] Plane)| = J :=
    triangle_linear_det_area T
  have hchange : (∫ y in (D : Set Plane), g y) = J * ∫ x in (R : Set Plane), g (F x) := by
    rw [← triangle_linear_image T, integral_image_eq_integral_abs_det_fderiv_smul volume
      R.isOpen.measurableSet hder hinj.injOn]
    simp only [hdet, smul_eq_mul, integral_const_mul]
  change (∫ x in (R : Set Plane),
    poissonTriangleHessianDensity R (poissonTrianglePullback T u) 𝓑 x) =
    J⁻¹ * ∫ y in (D : Set Plane), g y
  rw [integral_congr_ae hpoint, hchange, ← mul_assoc, inv_mul_cancel₀ hJ.ne', one_mul]

private def trianglePairEquiv : (Fin 2 → Fin 2) ≃ (Fin 2 × Fin 2) where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

private theorem triangle_hessian_eval_formula (Q : Plane [×2]→L[ℝ] ℝ)
    (hmix : Q ![𝓑 1, 𝓑 0] = Q ![𝓑 0, 𝓑 1]) (z : Fin 2 → Plane) :
    Q z = z 0 0 * z 1 0 * Q ![𝓑 0, 𝓑 0] +
      (z 0 0 * z 1 1 + z 0 1 * z 1 0) * Q ![𝓑 0, 𝓑 1] +
      z 0 1 * z 1 1 * Q ![𝓑 1, 𝓑 1] := by
  let f (m : Fin 2 → Fin 2) :=
    (∏ j, (𝓑).repr (z j) (m j)) • Q (fun j ↦ 𝓑 (m j))
  calc
    Q z = ∑ m, f m := Q.apply_eq_sum_basis 𝓑 z
    _ = ∑ p : Fin 2 × Fin 2, f ![p.1, p.2] := (trianglePairEquiv.symm.sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [f, Fin.sum_univ_two, Fin.prod_univ_two, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have he (i j : Fin 2) : (fun k : Fin 2 => 𝓑 (![i, j] k)) = ![𝓑 i, 𝓑 j] := by
        funext k
        fin_cases k <;> rfl
      have hrepr (x : Plane) (i : Fin 2) : (𝓑).repr x i = x i := by
        rw [triangleBookBasis, OrthonormalBasis.coe_toBasis_repr_apply,
          EuclideanSpace.basisFun_repr]
      simp only [he, hmix, hrepr]
      ring

private theorem triangleHessian_mixed_ae {D : Opens Plane} {u : Plane → ℝ}
    (hu : MemSobolev u 2 2 D volume) :
    ∀ᵐ x ∂volume.restrict (D : Set Plane),
      weakIteratedFDeriv 2 u D volume x ![𝓑 1, 𝓑 0] =
        weakIteratedFDeriv 2 u D volume x ![𝓑 0, 𝓑 1] := by
  obtain ⟨v, hv⟩ := (hu.memSobolevMultiIndex (b := 𝓑)).exists_sobolevMultiIndex
  have h₀ := weakDeriv_multiIndexCount_ae_eq v (by decide : 2 ≤ 2) (![0, 1] : Fin 2 → Fin 2)
  have h₁ := weakDeriv_multiIndexCount_ae_eq v (by decide : 2 ≤ 2) (![1, 0] : Fin 2 → Fin 2)
  have he : (⟨multiIndexCount (![0, 1] : Fin 2 → Fin 2), (sum_multiIndexCount _).le⟩ :
      MultiIndexLE (Fin 2) 2) =
      ⟨multiIndexCount (![1, 0] : Fin 2 → Fin 2), (sum_multiIndexCount _).le⟩ := by
    decide
  rw [he] at h₀
  filter_upwards [triangleHessian_ae_congr (memSobolev_fn v) hv, h₀, h₁] with x hx h0 h1
  rw [hx]
  have ht (i j : Fin 2) : (fun k : Fin 2 => 𝓑 (![i, j] k)) = ![𝓑 i, 𝓑 j] := by
    funext k
    fin_cases k <;> rfl
  rw [ht] at h0 h1
  exact h1.symm.trans h0

private theorem triangle_affine_entry_le (T : Cell) (i j : Fin 2) :
    |poissonTriangleLinearPart T (𝓑 i) j| ≤ poissonTriangleSize T := by
  have he (i : Fin 2) : poissonTriangleLinearPart T (𝓑 i) = T.points i.succ - T.points 0 := by
    rw [poissonTriangleLinearPart, triangleEquiv_apply]
    fin_cases i <;> simp [triangleBookBasis, EuclideanSpace.basisFun_toBasis_apply]
  rw [← Real.norm_eq_abs, he i]
  exact (PiLp.norm_apply_le _ j).trans (by
    rw [← dist_eq_norm]
    exact T.dist_le_diam _ _)

private theorem triangle_hessian_eval_bound (Q : Plane [×2]→L[ℝ] ℝ)
    (hmix : Q ![𝓑 1, 𝓑 0] = Q ![𝓑 0, 𝓑 1]) (z : Fin 2 → Plane) {h : ℝ}
    (h₀ : 0 ≤ h) (hz : ∀ i j, |z i j| ≤ h) :
    Q z ^ 2 ≤
      6 * h ^ 4 * (Q ![𝓑 0, 𝓑 0] ^ 2 + Q ![𝓑 0, 𝓑 1] ^ 2 + Q ![𝓑 1, 𝓑 1] ^ 2) := by
  let c : Fin 3 → ℝ := ![z 0 0 * z 1 0, z 0 0 * z 1 1 + z 0 1 * z 1 0, z 0 1 * z 1 1]
  let q : Fin 3 → ℝ := ![Q ![𝓑 0, 𝓑 0], Q ![𝓑 0, 𝓑 1], Q ![𝓑 1, 𝓑 1]]
  have hc (i j s t : Fin 2) : |z i j * z s t| ≤ h ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (hz i j) (hz s t) (abs_nonneg _) h₀
  have hmid : |z 0 0 * z 1 1 + z 0 1 * z 1 0| ≤ 2 * h ^ 2 :=
    (abs_add_le _ _).trans (by linarith [hc 0 0 1 1, hc 0 1 1 0])
  have hcs : ∑ i, c i ^ 2 ≤ 6 * h ^ 4 := by
    rw [Fin.sum_univ_three]
    change (z 0 0 * z 1 0) ^ 2 + (z 0 0 * z 1 1 + z 0 1 * z 1 0) ^ 2 +
      (z 0 1 * z 1 1) ^ 2 ≤ 6 * h ^ 4
    have hsq {a n : ℝ} (ha : |a| ≤ n) : a ^ 2 ≤ n ^ 2 := by
      rw [← sq_abs a]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    nlinarith [hsq (hc 0 0 1 0), hsq hmid, hsq (hc 0 1 1 1)]
  have he := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) c q
  have hb := he.trans (mul_le_mul_of_nonneg_right hcs (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [triangle_hessian_eval_formula Q hmix]
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hb
  exact hb

/-- The coordinate Cauchy–Schwarz inequality gives a squared factor
$9h_T^4/|T|$ for the weak Hessian in the book's convention. -/
theorem poissonTriangleBookHessianSq_pullback_le (T : Cell) {u : Plane → ℝ}
    (hu : MemSobolev u 2 2 (poissonTriangleOpen T) volume) :
    poissonTriangleBookHessianSq referenceTriangle (poissonTrianglePullback T u) ≤
      (9 * poissonTriangleSize T ^ 4 / poissonTriangleArea T) *
        poissonTriangleBookHessianSq (poissonTriangleOpen T) u := by
  let D := poissonTriangleOpen T
  let A := poissonTriangleLinearPart T
  let h := poissonTriangleSize T
  let J := 2 * poissonTriangleArea T
  have hJ : 0 < J := mul_pos (by norm_num) (poissonTriangleArea_pos T)
  have hh : 0 ≤ h := Metric.diam_nonneg
  have hpoint : ∀ᵐ x ∂volume.restrict (D : Set Plane),
      poissonTriangleHessianDensity D u (A ∘ 𝓑) x ≤
        18 * h ^ 4 * poissonTriangleHessianDensity D u 𝓑 x := by
    filter_upwards [triangleHessian_mixed_ae hu] with x hx
    let Q := weakIteratedFDeriv 2 u D volume x
    have hb (i : Fin 3) : Q ((A ∘ 𝓑) ∘ triangleHessianTuple i) ^ 2 ≤
        6 * h ^ 4 * (Q ![𝓑 0, 𝓑 0] ^ 2 + Q ![𝓑 0, 𝓑 1] ^ 2 + Q ![𝓑 1, 𝓑 1] ^ 2) :=
      triangle_hessian_eval_bound Q hx _ hh
        (fun j k => triangle_affine_entry_le T (triangleHessianTuple i j) k)
    unfold poissonTriangleHessianDensity
    have he : (∑ i : Fin 3, Q (𝓑 ∘ triangleHessianTuple i) ^ 2) =
        Q ![𝓑 0, 𝓑 0] ^ 2 + Q ![𝓑 0, 𝓑 1] ^ 2 + Q ![𝓑 1, 𝓑 1] ^ 2 := by
      have ht (i j : Fin 2) : (𝓑 ∘ (![i, j] : Fin 2 → Fin 2)) = ![𝓑 i, 𝓑 j] := by
        funext k
        fin_cases k <;> rfl
      rw [Fin.sum_univ_three,
        show triangleHessianTuple 0 = ![0, 0] from rfl,
        show triangleHessianTuple 1 = ![0, 1] from rfl,
        show triangleHessianTuple 2 = ![1, 1] from rfl, ht, ht, ht]
    change (∑ i : Fin 3, Q ((A ∘ 𝓑) ∘ triangleHessianTuple i) ^ 2) ≤
      18 * h ^ 4 * ∑ i : Fin 3, Q (𝓑 ∘ triangleHessianTuple i) ^ 2
    rw [he]
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i).trans_eq ?_
    rw [Fin.sum_univ_three]
    ring
  have hi := integral_mono_ae (triangle_hessianDensity_integrable hu (A ∘ 𝓑))
    ((triangle_hessianDensity_integrable hu 𝓑).const_mul (18 * h ^ 4)) hpoint
  rw [integral_const_mul] at hi
  rw [poissonTriangleBookHessianSq_pullback_eq T hu]
  have hb := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hJ.le)
  refine hb.trans_eq ?_
  change J⁻¹ * (18 * h ^ 4 * poissonTriangleBookHessianSq D u) = _
  dsimp [J, D, h]
  ring

/-- **Lemma 1.13** of [elman2014finite], with the printed constant $18$.
The affine weak Hessian estimate counts the mixed derivative once. -/
theorem lemma_1_13 (T : Cell) {u : Plane → ℝ}
    (hu : MemSobolev u 2 2 (poissonTriangleOpen T) volume) :
    poissonTriangleBookHessianSq referenceTriangle (poissonTrianglePullback T u) ≤
      (18 * poissonTriangleSize T ^ 4 / poissonTriangleArea T) *
        poissonTriangleBookHessianSq (poissonTriangleOpen T) u := by
  have h₀ : 0 ≤ poissonTriangleBookHessianSq (poissonTriangleOpen T) u := by
    apply integral_nonneg
    exact fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA := poissonTriangleArea_pos T
  refine (poissonTriangleBookHessianSq_pullback_le T hu).trans
    (mul_le_mul_of_nonneg_right ?_ h₀)
  gcongr
  norm_num

/-- Lemma 1.13 for Sobolev classes, with the pullback given by its
almost-everywhere representative. The seminorm is the sum over native weak multi-indices. -/
theorem poissonTriangleHessianSq_pullback_le (T : Cell)
    (u : SobolevEuclidean 2 2 2 (poissonTriangleOpen T))
    (ur : SobolevEuclidean 2 2 2 referenceTriangle)
    (hur : fn ur =ᵐ[volume.restrict (referenceTriangle : Set Plane)]
      poissonTrianglePullback T (fn u)) :
    poissonHessianSq ur ≤
      (18 * poissonTriangleSize T ^ 4 / poissonTriangleArea T) * poissonHessianSq u := by
  have h := lemma_1_13 T (memSobolev_fn u)
  rw [poissonTriangleBookHessianSq_eq ur hur,
    poissonTriangleBookHessianSq_eq u (Filter.EventuallyEq.refl _ _)] at h
  exact h


end TriangleBookHessian

section RectangularEstimates

open Approximation Function
open scoped ContDiff Polynomial

local notation "Plane" => FlowSpace 2

/-- The reference square for bilinear elements, with its edges excluded. -/
def poissonReferenceSquare : Opens Plane := EuclideanSpace.rect (-1) 1 (-1) 1

/-- An axis-aligned rectangle specified by its centre and its two positive edge lengths. -/
structure PoissonRectangle where
  center : Plane
  width : ℝ
  height : ℝ
  width_pos : 0 < width
  height_pos : 0 < height

/-- The longer edge of the rectangle. -/
noncomputable def PoissonRectangle.size (T : PoissonRectangle) : ℝ := max T.width T.height

/-- The aspect ratio of the rectangle, using the longer divided by the shorter edge. -/
noncomputable def PoissonRectangle.aspect (T : PoissonRectangle) : ℝ :=
  max (T.width / T.height) (T.height / T.width)

/-- The aspect ratio of a rectangle is at least one. -/
theorem PoissonRectangle.one_le_aspect (T : PoissonRectangle) : 1 ≤ T.aspect := by
  rcases le_total T.width T.height with h | h
  · exact ((le_div_iff₀ T.width_pos).2 (by simpa using h)).trans (le_max_right _ _)
  · exact ((le_div_iff₀ T.height_pos).2 (by simpa using h)).trans (le_max_left _ _)

/-- **Definition 1.18** of [elman2014finite]. The aspect condition on a family of grids,
with one bound shared by every rectangle on every grid. -/
def definition_1_18 {G : Type*} {I : G → Type*} (cells : ∀ g, I g → PoissonRectangle) : Prop :=
  ∃ β : ℝ, ∀ g i, 1 ≤ (cells g i).aspect ∧ (cells g i).aspect ≤ β

/-- The physical rectangle, with its edges excluded. -/
noncomputable def PoissonRectangle.cell (T : PoissonRectangle) : Opens Plane :=
  EuclideanSpace.rect (T.center 0 - T.width / 2) (T.center 0 + T.width / 2)
    (T.center 1 - T.height / 2) (T.center 1 + T.height / 2)

private noncomputable def rectangleJacobian (T : PoissonRectangle) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![T.width / 2, T.height / 2]

private theorem rectangleJacobian_det (T : PoissonRectangle) :
    (rectangleJacobian T).det = T.width / 2 * (T.height / 2) := by
  simp [rectangleJacobian, Matrix.det_diagonal, Fin.prod_univ_two]

private theorem rectangleJacobian_unit (T : PoissonRectangle) : IsUnit (rectangleJacobian T) := by
  rw [Matrix.isUnit_iff_isUnit_det, rectangleJacobian_det]
  exact isUnit_iff_ne_zero.mpr (by have := T.width_pos; have := T.height_pos; positivity)

/-- The linear part of the reference-to-physical element map. -/
noncomputable def PoissonRectangle.linearPart (T : PoissonRectangle) : Plane ≃L[ℝ] Plane :=
  Matrix.lpEquiv 2 (rectangleJacobian_unit T)

/-- The rectangle linear map sends each reference coordinate to the corresponding scaled
physical coordinate. -/
theorem PoissonRectangle.linearPart_apply (T : PoissonRectangle) (x : Plane) (i : Fin 2) :
    T.linearPart x i = (![T.width / 2, T.height / 2] : Fin 2 → ℝ) i * x i := by
  simp [PoissonRectangle.linearPart, rectangleJacobian, Matrix.mulVec_diagonal]

/-- The determinant of the rectangle linear part is the product of its side lengths. -/
theorem rectangle_linearPart_det (T : PoissonRectangle) :
    LinearMap.det (T.linearPart : Plane →ₗ[ℝ] Plane) = T.width / 2 * (T.height / 2) := by
  rw [← rectangleJacobian_det]
  have he : (rectangleJacobian T).toEuclideanLin = (T.linearPart : Plane →ₗ[ℝ] Plane) := by
    ext x i
    simp [PoissonRectangle.linearPart_apply, Matrix.toEuclideanLin_apply, rectangleJacobian,
      Matrix.mulVec_diagonal]
  rw [← he, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

/-- The rectangle is the image of the reference square under its affine map. -/
theorem PoissonRectangle.image_ref (T : PoissonRectangle) :
    (fun x => T.linearPart x + T.center) '' (poissonReferenceSquare : Set Plane) = T.cell := by
  have hx := T.width_pos
  have hy := T.height_pos
  have hm (x : Plane) : T.linearPart x + T.center ∈ T.cell ↔ x ∈ poissonReferenceSquare := by
    change T.linearPart x + T.center ∈ (T.cell : Set Plane) ↔
      x ∈ (poissonReferenceSquare : Set Plane)
    simp only [PoissonRectangle.cell, poissonReferenceSquare, EuclideanSpace.mem_rect,
      PiLp.add_apply,
      PoissonRectangle.linearPart_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : 0 < T.width / 2 := by positivity
    have h1 : 0 < T.height / 2 := by positivity
    constructor <;> rintro ⟨ha, hb, hc, hd⟩
    · exact ⟨(mul_lt_mul_iff_of_pos_left h0).1 (by linarith),
        (mul_lt_mul_iff_of_pos_left h0).1 (by linarith),
        (mul_lt_mul_iff_of_pos_left h1).1 (by linarith),
        (mul_lt_mul_iff_of_pos_left h1).1 (by linarith)⟩
    · exact ⟨by linarith [mul_lt_mul_of_pos_left ha h0], by linarith [mul_lt_mul_of_pos_left hb h0],
        by linarith [mul_lt_mul_of_pos_left hc h1], by linarith [mul_lt_mul_of_pos_left hd h1]⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hm y).2 hy
  · intro hx
    let y := T.linearPart.symm (x - T.center)
    have he : T.linearPart y + T.center = x := by simp [y]
    exact ⟨y, (hm y).1 (he ▸ hx), he⟩

/-- The operator norm of the rectangle linear part is bounded by its longer side. -/
theorem rectangle_norm_le (T : PoissonRectangle) :
    ‖(T.linearPart : Plane →L[ℝ] Plane)‖ ≤ T.size / 2 := by
  have hx := T.width_pos
  have hy := T.height_pos
  rw [PoissonRectangle.linearPart, Matrix.coe_lpEquiv]
  apply Matrix.lpOpNorm_diagonal_le 2 (by dsimp [PoissonRectangle.size]; positivity)
  intro i
  fin_cases i
  · simpa [PoissonRectangle.size, Real.norm_eq_abs, abs_of_pos hx,
      abs_of_pos (show 0 < T.width / 2 by positivity)] using
      (div_le_div_of_nonneg_right (le_max_left T.width T.height) (by norm_num : 0 ≤ (2 : ℝ)))
  · simpa [PoissonRectangle.size, Real.norm_eq_abs, abs_of_pos hy,
      abs_of_pos (show 0 < T.height / 2 by positivity)] using
      (div_le_div_of_nonneg_right (le_max_right T.width T.height) (by norm_num : 0 ≤ (2 : ℝ)))

/-- The inverse rectangle map has operator norm bounded by the reciprocal of its shorter
side. -/
theorem rectangle_norm_symm_le (T : PoissonRectangle) :
    ‖(T.linearPart.symm : Plane →L[ℝ] Plane)‖ ≤ max (2 / T.width) (2 / T.height) := by
  have hx := T.width_pos
  have hy := T.height_pos
  have hi : (rectangleJacobian T)⁻¹ = Matrix.diagonal ![2 / T.width, 2 / T.height] := by
    apply Matrix.inv_eq_left_inv
    rw [rectangleJacobian, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i
    · change (2 / T.width) * (T.width / 2) = 1
      field_simp
    · change (2 / T.height) * (T.height / 2) = 1
      field_simp
  rw [PoissonRectangle.linearPart, Matrix.coe_lpEquiv_symm, hi]
  apply Matrix.lpOpNorm_diagonal_le 2 (by positivity)
  intro i
  fin_cases i
  · change ‖2 / T.width‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact le_max_left _ _
  · change ‖2 / T.height‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact le_max_right _ _

/-- The rectangle aspect ratio is the product of the two directional scaling factors. -/
theorem rectangle_aspect_factors (T : PoissonRectangle) :
    (max (2 / T.width) (2 / T.height)) ^ 2 * (T.width / 2 * (T.height / 2)) = T.aspect ∧
    (T.size / 2) ^ 4 / (T.width / 2 * (T.height / 2)) = T.size ^ 2 / 4 * T.aspect := by
  have hx := T.width_pos
  have hy := T.height_pos
  have hxy : 2 / T.width ≤ 2 / T.height ↔ T.height ≤ T.width := by
    rw [div_le_div_iff₀ hx hy]
    exact mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)
  have hyx : 2 / T.height ≤ 2 / T.width ↔ T.width ≤ T.height := by
    rw [div_le_div_iff₀ hy hx]
    exact mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)
  have hr : T.width / T.height ≤ T.height / T.width ↔ T.width ≤ T.height := by
    rw [div_le_div_iff₀ hy hx]
    exact ⟨fun h => le_of_pow_le_pow_left₀ (n := 2) (by decide) hy.le (by simpa [pow_two] using h),
      fun h => by simpa [pow_two] using pow_le_pow_left₀ hx.le h 2⟩
  rcases le_total T.width T.height with h | h
  · simp only [PoissonRectangle.aspect, PoissonRectangle.size, max_eq_right h,
      max_eq_right (hr.mpr h), max_eq_left (hyx.mpr h)]
    constructor
    · field_simp
    · field_simp
      norm_num
  · have hrev : T.height / T.width ≤ T.width / T.height := by
      rw [div_le_div_iff₀ hx hy]
      simpa [pow_two] using pow_le_pow_left₀ hy.le h 2
    simp only [PoissonRectangle.aspect, PoissonRectangle.size, max_eq_left h,
      max_eq_left hrev, max_eq_right (hxy.mpr h)]
    constructor
    · field_simp
    · field_simp
      norm_num

private theorem referenceSquare_extension :
    IsSobolevExtensionDomainAll 2 poissonReferenceSquare := by
  let T : PoissonRectangle := ⟨WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2], 1, 1,
    by norm_num, by norm_num⟩
  have hT : T.cell = EuclideanSpace.rect 0 1 0 1 := by
    simp [T, PoissonRectangle.cell]
    norm_num
  exact isSobolevExtensionDomainAll_unitSquare.of_preimage_affine T.linearPart T.center
    (congrArg (fun U : Opens Plane => (U : Set Plane))
      (affinePreimage_eq_of_image_eq _ _ (hT ▸ T.image_ref)).symm)

private theorem referenceSquare_bounded :
    Bornology.IsBounded (poissonReferenceSquare : Set Plane) :=
  Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)

private theorem referenceSquare_preconnected :
    IsPreconnected (poissonReferenceSquare : Set Plane) := by
  have h (i : Fin 2) : Convex ℝ
      ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ) ⁻¹' Ioo (-1 : ℝ) 1) :=
    (convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj i).toLinearMap
  have he : (poissonReferenceSquare : Set Plane) =
      ((EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ) ⁻¹' Ioo (-1 : ℝ) 1) ∩
      ((EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ) ⁻¹' Ioo (-1 : ℝ) 1) := by
    ext x
    change (-1 < x 0 ∧ x 0 < 1 ∧ -1 < x 1 ∧ x 1 < 1) ↔
      ((-1 < x 0 ∧ x 0 < 1) ∧ (-1 < x 1 ∧ x 1 < 1))
    tauto
  rw [he]
  exact ((h 0).inter (h 1)).isPreconnected

/-- Cartesian coordinates in the closed reference interval determine a point of the closed square.
-/
theorem referenceSquare_mem_closure {x : Plane}
    (hx : ∀ i : Fin 2, x i ∈ Icc (-1 : ℝ) 1) :
      x ∈ closure (poissonReferenceSquare : Set Plane) := by
  have ht : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo (by norm_num)]; simp
  have hsub : (fun t : ℝ => t • x) '' Ioo (0 : ℝ) 1 ⊆ (poissonReferenceSquare : Set Plane) := by
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t < 1 := ht.2
    have hh (i : Fin 2) : t * x i ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by nlinarith [mul_le_mul_of_nonneg_left (hx i).1 ht0],
        by nlinarith [mul_le_mul_of_nonneg_left (hx i).2 ht0]⟩
    exact ⟨(hh 0).1, (hh 0).2, (hh 1).1, (hh 1).2⟩
  have hcont : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have h := closure_mono hsub
    (image_closure_subset_closure_image hcont (mem_image_of_mem (fun t : ℝ => t • x) ht))
  simpa using h

/-- The Euclidean coordinates of a tensor-product reference node. -/
def poissonReferenceTensorNode {k : ℕ} (axis : Fin (k + 1) → ℝ)
    (i : Fin 2 → Fin (k + 1)) : Plane := WithLp.toLp 2 (TensorLagrange.node axis i)

/-- The reference tensor-product nodal interpolant on the square. -/
noncomputable def poissonReferenceTensor {k : ℕ} (axis : Fin (k + 1) → ℝ)
    (u : Plane → ℝ) : Plane → ℝ :=
  nodalInterp (poissonReferenceTensorNode axis)
    (fun i x => TensorLagrange.shape axis i (fun j => x j)) u

/-- At a reference tensor node, the tensor interpolant equals the assigned nodal value. -/
theorem poissonReferenceTensor_apply_node {k : ℕ} {axis : Fin (k + 1) → ℝ}
    (haxis : Function.Injective axis) (u : Plane → ℝ) (i : Fin 2 → Fin (k + 1)) :
    poissonReferenceTensor axis u (poissonReferenceTensorNode axis i) =
      u (poissonReferenceTensorNode axis i) := by
  exact (TensorLagrange.isNodalBasis haxis).nodalInterp_apply_node (u ∘ WithLp.toLp 2) i

/-- Each reference tensor shape function is smooth. -/
theorem referenceTensorShape_contDiff {k : ℕ} (axis : Fin (k + 1) → ℝ)
    (i : Fin 2 → Fin (k + 1)) (n : ℕ∞ω) :
    ContDiff ℝ n (fun x : Plane => TensorLagrange.shape axis i (fun j => x j)) := by
  rw [show (fun x : Plane => TensorLagrange.shape axis i (fun j => x j)) =
      fun x => (Lagrange.basis Finset.univ axis (i 0)).eval (x 0) *
        (Lagrange.basis Finset.univ axis (i 1)).eval (x 1) by
    funext x; rw [TensorLagrange.shape, Fin.prod_univ_two]]
  exact ((Polynomial.contDiff_eval _ _).comp (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).contDiff).mul
    ((Polynomial.contDiff_eval _ _).comp (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contDiff)

private theorem referenceTensor_eval_mem {k : ℕ}
    (q : MvPolynomial (Fin 2) ℝ) (hq : q.totalDegree ≤ k) :
    (fun x => MvPolynomial.eval x q) ∈ TensorLagrange.space ℝ (Fin 2) (k + 1) := by
  classical
  have he : (fun x => MvPolynomial.eval x q) =
      ∑ s ∈ q.support, q.coeff s • (fun x : Fin 2 → ℝ => ∏ i, x i ^ s i) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_eq']
  rw [he]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨fun i => (Polynomial.X : ℝ[X]) ^ s i, fun i => ?_, ?_⟩
  · have hi := (MvPolynomial.degreeOf_le_iff.mp
        ((MvPolynomial.degreeOf_le_totalDegree q i).trans hq)) s hs
    exact (Polynomial.degree_X_pow_le _).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hi)
  · funext x
    simp

/-- Tensor interpolation reproduces all polynomials of total degree at most its
separate degree. -/
theorem poissonReferenceTensor_reproduces {k : ℕ} {axis : Fin (k + 1) → ℝ}
    (haxis : Function.Injective axis) (q : MvPolynomial (Fin 2) ℝ) (hq : q.totalDegree ≤ k)
    (x : Plane) :
    poissonReferenceTensor axis (fun y => MvPolynomial.eval (fun i => y i) q) x =
      MvPolynomial.eval (fun i => x i) q := by
  have h := TensorLagrange.nodalInterp_eq haxis (by simpa using referenceTensor_eval_mem q hq)
  exact congrFun h (fun i => x i)

private theorem referenceTensorInterpolation_of_order {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    {m : ℕ} (hm : m ≤ j + 1) (axis : Fin (k + 1) → ℝ)
    (haxis : Function.Injective axis) (ha : ∀ i, axis i ∈ Icc (-1 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Plane → ℝ,
      MemSobolev u (j + 1) 2 poissonReferenceSquare volume →
      ContinuousOn u (closure (poissonReferenceSquare : Set Plane)) →
      sobolevSeminorm (u - poissonReferenceTensor axis u) m 2 poissonReferenceSquare volume ≤
        ENNReal.ofReal C * sobolevSeminorm u (j + 1) 2 poissonReferenceSquare volume := by
  let e := (Fintype.equivFin (Fin 2 → Fin (k + 1))).symm
  let x := poissonReferenceTensorNode axis ∘ e
  let φ := fun i (y : Plane) => TensorLagrange.shape axis (e i) (fun j => y j)
  have he (u : Plane → ℝ) : nodalInterp x φ u = poissonReferenceTensor axis u := by
    funext y
    simpa only [poissonReferenceTensor, nodalInterp_apply, smul_eq_mul, x, φ, Function.comp_apply]
      using e.sum_comp (fun i =>
        TensorLagrange.shape axis i (fun j => y j) * u (poissonReferenceTensorNode axis i))
  have hx (i : _) : x i ∈ closure (poissonReferenceSquare : Set Plane) :=
    referenceSquare_mem_closure (fun j => ha (e i j))
  have hφ (i : _) : MemSobolev (φ i) m 2 poissonReferenceSquare volume :=
    (referenceTensorShape_contDiff axis (e i) m).memSobolev_of_isBounded referenceSquare_bounded 2
  have hjreal : (1 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨C, hC, hbound⟩ := FiniteElement.sobolevSeminorm_sub_nodalInterp_le
    referenceSquare_extension referenceSquare_bounded referenceSquare_preconnected
    (k := j) (m := m) hm (by norm_num; linarith)
    x φ hx hφ (fun q hq y _ => by
      rw [he]
      exact poissonReferenceTensor_reproduces haxis q (hq.trans hjk) y)
  exact ⟨C, hC, fun u hu hc => by simpa only [he] using hbound u hu hc⟩

/-- **Equation (1.79)** of [elman2014finite], in its Bramble–Hilbert form, also
valid for the Q₂ instance of (1.84). The Sobolev seminorm controls the interpolation
error via reproduction of total-degree polynomials. -/
theorem referenceTensorInterpolation {k : ℕ} (hk : 1 ≤ k) (axis : Fin (k + 1) → ℝ)
    (haxis : Function.Injective axis) (ha : ∀ i, axis i ∈ Icc (-1 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Plane → ℝ,
      MemSobolev u (k + 1) 2 poissonReferenceSquare volume →
      ContinuousOn u (closure (poissonReferenceSquare : Set Plane)) →
      sobolevSeminorm (u - poissonReferenceTensor axis u) 1 2 poissonReferenceSquare volume ≤
        ENNReal.ofReal C * sobolevSeminorm u (k + 1) 2 poissonReferenceSquare volume :=
  referenceTensorInterpolation_of_order hk le_rfl (m := 1) (by omega) axis haxis ha

/-- Pull back a physical function to the reference square. -/
noncomputable def PoissonRectangle.pullback (T : PoissonRectangle) (u : Plane → ℝ) : Plane → ℝ :=
  fun x => u (T.linearPart x + T.center)

/-- Tensor-product interpolation at the mapped Cartesian nodes of a rectangle. -/
noncomputable def PoissonRectangle.tensorInterpolate (T : PoissonRectangle)
    {k : ℕ} (axis : Fin (k + 1) → ℝ) (u : Plane → ℝ) : Plane → ℝ :=
  poissonReferenceTensor axis (T.pullback u) ∘ fun y => T.linearPart.symm (y - T.center)

/-- Pulling the physical tensor interpolant back to the reference square gives the reference
tensor interpolant of the pulled-back data. -/
theorem PoissonRectangle.pullback_tensorInterpolate (T : PoissonRectangle)
    {k : ℕ} (axis : Fin (k + 1) → ℝ) (u : Plane → ℝ) :
    T.pullback (T.tensorInterpolate axis u) = poissonReferenceTensor axis (T.pullback u) := by
  funext x
  simp [PoissonRectangle.pullback, PoissonRectangle.tensorInterpolate]

/-- In particular, the Q₂ interpolant agrees with the data at the nine mapped nodes. -/
theorem PoissonRectangle.tensorInterpolate_apply_node (T : PoissonRectangle)
    {k : ℕ} {axis : Fin (k + 1) → ℝ} (haxis : Function.Injective axis)
    (u : Plane → ℝ) (i : Fin 2 → Fin (k + 1)) :
    T.tensorInterpolate axis u (T.linearPart (poissonReferenceTensorNode axis i) + T.center) =
      u (T.linearPart (poissonReferenceTensorNode axis i) + T.center) := by
  change T.pullback (T.tensorInterpolate axis u) (poissonReferenceTensorNode axis i) = _
  rw [T.pullback_tensorInterpolate]
  exact poissonReferenceTensor_apply_node haxis (T.pullback u) i

/-- Physical tensor interpolation preserves addition of nodal data. -/
theorem PoissonRectangle.tensorInterpolate_add (T : PoissonRectangle)
    {k : ℕ} (axis : Fin (k + 1) → ℝ) (u v : Plane → ℝ) (x : Plane) :
    T.tensorInterpolate axis (u + v) x =
      T.tensorInterpolate axis u x + T.tensorInterpolate axis v x := by
  simp only [PoissonRectangle.tensorInterpolate, poissonReferenceTensor, nodalInterp_apply,
    Function.comp_apply, PoissonRectangle.pullback, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Physical tensor interpolation preserves scalar multiplication of nodal data. -/
theorem PoissonRectangle.tensorInterpolate_smul (T : PoissonRectangle)
    {k : ℕ} (axis : Fin (k + 1) → ℝ) (a : ℝ) (u : Plane → ℝ) (x : Plane) :
    T.tensorInterpolate axis (a • u) x = a * T.tensorInterpolate axis u x := by
  simp only [PoissonRectangle.tensorInterpolate, poissonReferenceTensor, nodalInterp_apply,
    Function.comp_apply, PoissonRectangle.pullback, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_left_comm]

/-- The physical tensor interpolant is smooth because its shapes are affine pullbacks
of products of univariate polynomials. -/
theorem PoissonRectangle.tensorInterpolate_contDiff (T : PoissonRectangle)
    {k : ℕ} (axis : Fin (k + 1) → ℝ) (u : Plane → ℝ) (m : ℕ) :
    ContDiff ℝ m (T.tensorInterpolate axis u) := by
  have h (i : Fin 2 → Fin (k + 1)) :
      ContDiff ℝ m (fun y : Plane =>
        TensorLagrange.shape axis i (fun j => T.linearPart.symm (y - T.center) j) *
          T.pullback u (poissonReferenceTensorNode axis i)) :=
    ((referenceTensorShape_contDiff axis i m).comp
      (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))).mul contDiff_const
  simpa only [PoissonRectangle.tensorInterpolate, Function.comp_def, poissonReferenceTensor,
    nodalInterp_apply, smul_eq_mul] using (ContDiff.sum (s := Finset.univ) fun i _ => h i)

private theorem rectangle_tensorInterp_memSobolev (T : PoissonRectangle)
    {k : ℕ} (axis : Fin (k + 1) → ℝ) (u : Plane → ℝ) (m : ℕ) :
    MemSobolev (T.tensorInterpolate axis u) m 2 T.cell volume :=
  (T.tensorInterpolate_contDiff axis u m).memSobolev_of_isBounded
    (Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)) 2

/-- The physical vertex interpolant with the reference tensor shapes evaluated
in inverse affine coordinates. -/
noncomputable def PoissonRectangle.interpolate (T : PoissonRectangle) (u : Plane → ℝ) :
    Plane → ℝ :=
  T.tensorInterpolate q1Axis u

/-- The rectangle interpolant commutes with pullback to reference coordinates. -/
theorem PoissonRectangle.pullback_interpolate (T : PoissonRectangle) (u : Plane → ℝ) :
    T.pullback (T.interpolate u) = poissonReferenceTensor q1Axis (T.pullback u) :=
  T.pullback_tensorInterpolate q1Axis u

/-- The rectangle interpolant takes the prescribed value at every vertex. -/
theorem PoissonRectangle.interpolate_apply_vertex (T : PoissonRectangle) (u : Plane → ℝ)
    (i : Fin 2 → Fin 2) :
    T.interpolate u (T.linearPart (poissonReferenceTensorNode q1Axis i) + T.center) =
      u (T.linearPart (poissonReferenceTensorNode q1Axis i) + T.center) :=
  T.tensorInterpolate_apply_node q1Axis_injective u i

private theorem rectangle_pullback_memSobolev (T : PoissonRectangle) {m : ℕ} {u : Plane → ℝ}
    (hu : MemSobolev u m 2 T.cell volume) :
    MemSobolev (T.pullback u) m 2 poissonReferenceSquare volume := by
  have h := memSobolev_comp_affine T.linearPart T.center hu
  rw [affinePreimage_eq_of_image_eq _ _ T.image_ref] at h
  exact h

private theorem rectangle_pullback_continuousOn (T : PoissonRectangle) {u : Plane → ℝ}
    (hu : ContinuousOn u (closure (T.cell : Set Plane))) :
    ContinuousOn (T.pullback u) (closure (poissonReferenceSquare : Set Plane)) := by
  have h := hu.comp_affine_closure T.linearPart T.center
  rwa [affinePreimage_eq_of_image_eq _ _ T.image_ref] at h

private theorem rectangle_physical_interp_memSobolev (T : PoissonRectangle) (u : Plane → ℝ)
    (m : ℕ) : MemSobolev (T.interpolate u) m 2 T.cell volume :=
  rectangle_tensorInterp_memSobolev T q1Axis u m

private theorem rectangle_firstDerivative (T : PoissonRectangle) {v : Plane → ℝ}
    (hv : MemSobolev v 1 2 T.cell volume) :
    poissonTriangleDerivativeSq T.cell 1 v ≤ T.aspect *
      poissonTriangleDerivativeSq poissonReferenceSquare 1 (T.pullback v) := by
  have hx := T.width_pos
  have hy := T.height_pos
  have ha : 0 < T.width / 2 * (T.height / 2) := by positivity
  have h := sobolevSeminorm_le_comp_affine_of_image _ _ T.image_ref hv
  rw [rectangle_linearPart_det, abs_of_pos ha, ← Real.sqrt_eq_rpow, pow_one] at h
  refine triangle_sq_seminorm_compare (rectangle_pullback_memSobolev T hv) (by positivity) ?_ h
  rw [mul_pow, Real.sq_sqrt ha.le, ← (rectangle_aspect_factors T).1]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (rectangle_norm_symm_le T) 2) ha.le

private theorem rectangle_secondDerivative (T : PoissonRectangle) {u : Plane → ℝ}
    (hu : MemSobolev u 2 2 T.cell volume) :
    poissonTriangleDerivativeSq poissonReferenceSquare 2 (T.pullback u) ≤
      (T.size ^ 2 / 4 * T.aspect) * poissonTriangleDerivativeSq T.cell 2 u := by
  have hx := T.width_pos
  have hy := T.height_pos
  have ha : 0 < T.width / 2 * (T.height / 2) := by positivity
  have h := sobolevSeminorm_comp_affine_le_of_image _ _ T.image_ref hu
  rw [rectangle_linearPart_det, abs_of_pos ha, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow] at h
  refine triangle_sq_seminorm_compare hu (by positivity) ?_ h
  rw [mul_pow, inv_pow, Real.sq_sqrt ha.le, ← (rectangle_aspect_factors T).2, div_eq_mul_inv,
    ← pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (rectangle_norm_le T) 4) (by positivity)

/-- The squared longest edge is the cell area times the aspect ratio. -/
theorem PoissonRectangle.size_sq_eq_area_mul_aspect (T : PoissonRectangle) :
    T.size ^ 2 = (T.width * T.height) * T.aspect := by
  unfold PoissonRectangle.size PoissonRectangle.aspect
  rcases le_total T.width T.height with hw | hh
  · have h₁ : T.width / T.height ≤ 1 := (div_le_one₀ T.height_pos).mpr hw
    have h₂ : 1 ≤ T.height / T.width := (one_le_div₀ T.width_pos).mpr hw
    rw [max_eq_right hw, max_eq_right (h₁.trans h₂)]
    field_simp [T.width_pos.ne']
  · have h₁ : T.height / T.width ≤ 1 := (div_le_one₀ T.width_pos).mpr hh
    have h₂ : 1 ≤ T.width / T.height := (one_le_div₀ T.height_pos).mpr hh
    rw [max_eq_left hh, max_eq_left (h₁.trans h₂)]
    field_simp [T.height_pos.ne']

/-- Pulling a physical rectangle back to the reference square changes the
squared first derivative seminorm by at most the aspect ratio. -/
theorem poissonRectangle_pullback_gradientSq_le (T : PoissonRectangle) {v : Plane → ℝ}
    (hv : MemSobolev v 1 2 T.cell volume) :
    poissonTriangleDerivativeSq poissonReferenceSquare 1 (T.pullback v) ≤
      T.aspect * poissonTriangleDerivativeSq T.cell 1 v := by
  have hx := T.width_pos
  have hy := T.height_pos
  have ha : 0 < T.width / 2 * (T.height / 2) := by positivity
  have h := sobolevSeminorm_comp_affine_le_of_image _ _ T.image_ref hv
  rw [rectangle_linearPart_det, abs_of_pos ha, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow,
    pow_one] at h
  refine triangle_sq_seminorm_compare hv (by positivity) ?_ h
  rw [mul_pow, inv_pow, Real.sq_sqrt ha.le]
  have hcoef : (T.size / 2) ^ 2 * (T.width / 2 * (T.height / 2))⁻¹ = T.aspect := by
    rw [div_pow]
    rw [T.size_sq_eq_area_mul_aspect]
    field_simp [hx.ne', hy.ne']
  rw [← hcoef]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (rectangle_norm_le T) 2) (inv_nonneg.mpr ha.le)

/-- **Proposition 1.17** of [elman2014finite], with the stated aspect factors.
The gradient uses its Euclidean norm, and the Hessian uses the bilinear
operator norm. -/
theorem proposition_1_17_tensor (T : PoissonRectangle) {u : Plane → ℝ}
    (hu : MemSobolev u 2 2 T.cell volume) :
    poissonTriangleDerivativeSq T.cell 1 (u - T.interpolate u) ≤ T.aspect *
      poissonTriangleDerivativeSq poissonReferenceSquare 1
        (T.pullback u - poissonReferenceTensor q1Axis (T.pullback u)) ∧
    poissonTriangleDerivativeSq poissonReferenceSquare 2 (T.pullback u) ≤
      (T.size ^ 2 / 4 * T.aspect) * poissonTriangleDerivativeSq T.cell 2 u := by
  have hv : MemSobolev (u - T.interpolate u) 1 2 T.cell volume :=
    (hu.mono_order (by decide)).sub (rectangle_physical_interp_memSobolev T u 1)
  have he : T.pullback (u - T.interpolate u) =
      T.pullback u - poissonReferenceTensor q1Axis (T.pullback u) := by
    rw [← T.pullback_interpolate]
    rfl
  exact ⟨he ▸ rectangle_firstDerivative T hv, rectangle_secondDerivative T hu⟩

/-- The elementwise Q₁ energy estimate. Its constant is independent of the
rectangle and the data. -/
theorem poissonRectangle_interpolation_gradient_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : PoissonRectangle) (u : Plane → ℝ),
      MemSobolev u 2 2 T.cell volume → ContinuousOn u (closure (T.cell : Set Plane)) →
      poissonTriangleDerivativeSq T.cell 1 (u - T.interpolate u) ≤
        (C * T.aspect ^ 2 * T.size ^ 2) * poissonTriangleDerivativeSq T.cell 2 u := by
  have haxis (i : Fin 2) : q1Axis i ∈ Icc (-1 : ℝ) 1 := by
    fin_cases i <;> norm_num [q1Axis]
  obtain ⟨C, hC, href⟩ := referenceTensorInterpolation (k := 1) le_rfl
    q1Axis q1Axis_injective haxis
  refine ⟨C ^ 2 / 4, by positivity, fun T u hu hc => ?_⟩
  have hT : 0 ≤ T.aspect := zero_le_one.trans T.one_le_aspect
  obtain ⟨hgrad, hhess⟩ := proposition_1_17_tensor T hu
  have h := href (T.pullback u) (rectangle_pullback_memSobolev T hu)
    (rectangle_pullback_continuousOn T hc)
  have h' := triangle_sq_seminorm_compare (rectangle_pullback_memSobolev T hu) hC le_rfl h
  calc
    _ ≤ T.aspect * (C ^ 2 * poissonTriangleDerivativeSq poissonReferenceSquare 2 (T.pullback u)) :=
      hgrad.trans (mul_le_mul_of_nonneg_left h' hT)
    _ ≤ T.aspect * (C ^ 2 * ((T.size ^ 2 / 4 * T.aspect) *
        poissonTriangleDerivativeSq T.cell 2 u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhess (sq_nonneg C)) hT
    _ = _ := by ring

private theorem rectangle_volume_affine (T : PoissonRectangle) {v : Plane → ℝ}
    (hv : MemSobolev v 0 2 T.cell volume) :
    poissonTriangleDerivativeSq T.cell 0 v ≤ T.width / 2 * (T.height / 2) *
      poissonTriangleDerivativeSq poissonReferenceSquare 0 (T.pullback v) := by
  have hx := T.width_pos
  have hy := T.height_pos
  have hJ : 0 < T.width / 2 * (T.height / 2) := by positivity
  have h := sobolevSeminorm_le_comp_affine_of_image _ _ T.image_ref hv
  rw [rectangle_linearPart_det, abs_of_pos hJ, ← Real.sqrt_eq_rpow, pow_zero, one_mul] at h
  exact triangle_sq_seminorm_compare (rectangle_pullback_memSobolev T hv) (Real.sqrt_nonneg _)
    (Real.sq_sqrt hJ.le).le h

/-- The elementwise rectangular Q₁ $L^2$ estimate has a constant independent of
the aspect ratio. The volume factor cancels the determinant in the Hessian bound. -/
theorem poissonRectangle_interpolation_L2_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : PoissonRectangle) (u : Plane → ℝ),
      MemSobolev u 2 2 T.cell volume → ContinuousOn u (closure (T.cell : Set Plane)) →
      poissonTriangleDerivativeSq T.cell 0 (u - T.interpolate u) ≤
        (C * T.size ^ 4) * poissonTriangleDerivativeSq T.cell 2 u := by
  have haxis (i : Fin 2) : q1Axis i ∈ Icc (-1 : ℝ) 1 := by
    fin_cases i <;> norm_num [q1Axis]
  obtain ⟨C, hC, href⟩ := referenceTensorInterpolation_of_order (k := 1) (j := 1) le_rfl le_rfl
    (m := 0) (by decide) q1Axis q1Axis_injective haxis
  refine ⟨C ^ 2 / 16, by positivity, fun T u hu hc => ?_⟩
  let J := T.width / 2 * (T.height / 2)
  have hJ : 0 < J := by dsimp [J]; have := T.width_pos; have := T.height_pos; positivity
  have he : T.pullback (u - T.interpolate u) =
      T.pullback u - poissonReferenceTensor q1Axis (T.pullback u) := by
    rw [← T.pullback_interpolate]
    rfl
  have hvol := rectangle_volume_affine T
    ((hu.mono_order (by decide : (0 : ℕ∞) ≤ 2)).sub (rectangle_physical_interp_memSobolev T u 0))
  rw [he] at hvol
  have hmem := rectangle_pullback_memSobolev T hu
  have href' := triangle_sq_seminorm_compare hmem hC le_rfl
    (href (T.pullback u) hmem (rectangle_pullback_continuousOn T hc))
  have hsize : J * (T.size ^ 2 / 4 * T.aspect) = T.size ^ 4 / 16 := by
    rw [← (rectangle_aspect_factors T).2, ← mul_div_assoc, mul_comm J,
      mul_div_cancel_right₀ _ hJ.ne']
    ring
  calc
    _ ≤ J * (C ^ 2 * poissonTriangleDerivativeSq poissonReferenceSquare 2 (T.pullback u)) :=
      hvol.trans (mul_le_mul_of_nonneg_left href' hJ.le)
    _ ≤ J * (C ^ 2 * ((T.size ^ 2 / 4 * T.aspect) * poissonTriangleDerivativeSq T.cell 2 u)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (rectangle_secondDerivative T hu) (sq_nonneg C)) hJ.le
    _ = _ := by rw [show J * (C ^ 2 * ((T.size ^ 2 / 4 * T.aspect) *
        poissonTriangleDerivativeSq T.cell 2 u)) = C ^ 2 *
        (J * (T.size ^ 2 / 4 * T.aspect)) * poissonTriangleDerivativeSq T.cell 2 u by ring, hsize]
                ring

/-- A finite partition of the Poisson domain into open axis-aligned rectangles.
The uncovered set consists of a null set, such as the mesh edges. -/
structure PoissonRectanglePartition (D : Opens Plane) (I : Type*) where
  cells : I → PoissonRectangle
  cell_le : ∀ i, (cells i).cell ≤ D
  pairwise_disjoint : Pairwise (Disjoint on fun i => ((cells i).cell : Set Plane))
  ae_union : (⋃ i, ((cells i).cell : Set Plane)) =ᵐ[volume] (D : Set Plane)

private theorem rectangleDerivativeSq_eq_sum {D : Opens Plane} {I : Type*} [Fintype I]
    (mesh : PoissonRectanglePartition D I) {m : ℕ} {v : Plane → ℝ}
    (hv : MemSobolev v m 2 D volume) :
    poissonTriangleDerivativeSq D m v = ∑ i,
      poissonTriangleDerivativeSq (mesh.cells i).cell m v := by
  have h := sobolevSeminorm_rpow_eq_sum (p := 2) ENNReal.ofNat_ne_top
    mesh.cell_le mesh.pairwise_disjoint mesh.ae_union hv
  simp only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), ENNReal.rpow_natCast] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.pow_ne_top
    (hv.mono_set (mesh.cell_le i)).sobolevSeminorm_ne_top)] at he
  simpa only [poissonTriangleDerivativeSq, ENNReal.toReal_pow] using he

private noncomputable abbrev rectangleVolumeInclusion (D : Opens Plane) :
    SobolevEuclidean 2 1 2 D →L[ℝ] poissonL2 D :=
  fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 D volume

set_option maxHeartbeats 650000 in
-- Elaborate the restricted volume measure and the Sobolev inclusion together.
/-- The assembled rectangular Q₁ vertex interpolant has an $L^2$ error of
order two in the longest side length, with no aspect-ratio factor. -/
theorem poissonQ1Interpolation_L2_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} {I : Type*} [Fintype I]
      (mesh : PoissonRectanglePartition D I) (u : SobolevEuclidean 2 2 2 D) (v : Plane → ℝ),
      fn u =ᵐ[volume.restrict (D : Set Plane)] v → ContinuousOn v (closure (D : Set Plane)) →
      ∀ (iv : SobolevEuclidean 2 1 2 D),
      (∀ i, fn iv =ᵐ[volume.restrict ((mesh.cells i).cell : Set Plane)]
      (mesh.cells i).interpolate v) →
      ∀ h : ℝ, (∀ i, (mesh.cells i).size ≤ h) →
      ‖rectangleVolumeInclusion D ((poissonH2ToH1 u : SobolevEuclidean 2 1 2 D) - iv)‖ ≤
        C * h ^ 2 * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨A, hA, hlocal⟩ := poissonRectangle_interpolation_L2_le
  obtain ⟨B, hB, hbook⟩ := poissonHessian_tensorSq_le
  refine ⟨Real.sqrt (A * B), Real.sqrt_nonneg _, fun {D I} _ mesh u v hv hc iv hi h hsize => ?_⟩
  let e := poissonH2ToH1 u - iv
  have hvMem := (memSobolev_fn u).congr_ae hv
  have heMem := (memSobolev_fn e).mono_order (by decide : (0 : ℕ∞) ≤ 1)
  have hS :
      poissonTriangleDerivativeSq D 0 (fn e) ≤
        (A * h ^ 4) * poissonTriangleDerivativeSq D 2 v := by
    rw [rectangleDerivativeSq_eq_sum mesh heMem, rectangleDerivativeSq_eq_sum mesh hvMem,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hmono := ae_mono (Measure.restrict_mono (mesh.cell_le i) (le_rfl : volume ≤ volume))
    have hrep : fn e =ᵐ[volume.restrict ((mesh.cells i).cell : Set Plane)]
        v - (mesh.cells i).interpolate v :=
      ((SobolevMultiIndex.fn_sub (poissonH2ToH1 u) iv).filter_mono hmono).trans
        ((hv.filter_mono hmono).sub (hi i))
    rw [triangleDerivativeSq_ae_eq hrep]
    have hloc := hlocal (mesh.cells i) v (hvMem.mono_set (mesh.cell_le i))
      (hc.mono (closure_mono (mesh.cell_le i)))
    exact hloc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((mesh.cells i).width_pos.le.trans (le_max_left _ _)) (hsize i) 4)
      hA) (sq_nonneg _))
  rw [poissonTriangleDerivativeSq_zero heMem] at hS
  have hH := hbook u
  rw [triangleDerivativeSq_ae_eq hv] at hH
  have hsq := hS.trans (mul_le_mul_of_nonneg_left hH (by positivity))
  have hH₀ : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Lp.norm_def, rectangleVolumeInclusion, fnL_apply, mul_pow, mul_pow,
    Real.sq_sqrt (mul_nonneg hA hB), Real.sq_sqrt hH₀]
  convert hsq using 1
  ring

/-- On a conforming rectangular mesh, a Sobolev representative of the assembled
vertex interpolant satisfies the global energy approximation bound. -/
theorem poissonQ1Interpolation_gradNorm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} {I : Type*} [Fintype I]
      (mesh : PoissonRectanglePartition D I) (u : SobolevEuclidean 2 2 2 D) (v : Plane → ℝ),
      fn u =ᵐ[volume.restrict (D : Set Plane)] v → ContinuousOn v (closure (D : Set Plane)) →
      ∀ (iv : SobolevEuclidean 2 1 2 D),
      (∀ i, fn iv =ᵐ[volume.restrict ((mesh.cells i).cell : Set Plane)]
      (mesh.cells i).interpolate v) →
      ∀ β h : ℝ, 0 ≤ β → 0 ≤ h →
      (∀ i, (mesh.cells i).aspect ≤ β) → (∀ i, (mesh.cells i).size ≤ h) →
      gradNorm (poissonH2ToH1 u - iv) ≤ C * β * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨A, hA, hlocal⟩ := poissonRectangle_interpolation_gradient_le
  obtain ⟨B, hB, hbook⟩ := poissonHessian_tensorSq_le
  refine ⟨Real.sqrt (A * B), Real.sqrt_nonneg _,
    fun {D I} _ mesh u v hv hc iv hi β h hβ hh hasp hsize => ?_⟩
  have hu := (memSobolev_fn u).congr_ae hv
  have hglobalRep : fn (poissonH2ToH1 u) =ᵐ[volume.restrict (D : Set Plane)] v :=
    hv
  have herror := memSobolev_fn (poissonH2ToH1 u - iv)
  have hS :
      poissonTriangleDerivativeSq D 1 (fn (poissonH2ToH1 u - iv)) ≤
        (A * β ^ 2 * h ^ 2) * poissonTriangleDerivativeSq D 2 v := by
    rw [rectangleDerivativeSq_eq_sum mesh herror, rectangleDerivativeSq_eq_sum mesh hu,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hmono := Measure.restrict_mono (mesh.cell_le i) (le_rfl : volume ≤ volume)
    have he := (SobolevMultiIndex.fn_sub (poissonH2ToH1 u) iv).filter_mono (ae_mono hmono)
    have hrep := he.trans ((hglobalRep.filter_mono (ae_mono hmono)).sub (hi i))
    rw [triangleDerivativeSq_ae_eq hrep]
    have hloc := hlocal (mesh.cells i) v (hu.mono_set (mesh.cell_le i))
      (hc.mono (closure_mono (mesh.cell_le i)))
    refine hloc.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (zero_le_one.trans (mesh.cells i).one_le_aspect) (hasp i) 2) hA)
      (pow_le_pow_left₀ ((mesh.cells i).width_pos.le.trans (le_max_left _ _)) (hsize i) 2)
      (sq_nonneg _) (by positivity)
  rw [poissonTriangleDerivativeSq_one] at hS
  have hH := hbook u
  rw [triangleDerivativeSq_ae_eq hv] at hH
  have hside := hS.trans (mul_le_mul_of_nonneg_left hH (by positivity))
  have hH₀ : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hA hB), Real.sq_sqrt hH₀]
  convert hside using 1
  ring

/-- **Theorem 1.19** of [elman2014finite], with the global conformity and
Dirichlet admissibility of the assembled vertex interpolant supplied explicitly. -/
theorem theorem_1_19_of_admissible_interpolant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} {I : Type*} [Fintype I]
      (mesh : PoissonRectanglePartition D I) (u : SobolevEuclidean 2 2 2 D) (v : Plane → ℝ),
      fn u =ᵐ[volume.restrict (D : Set Plane)] v → ContinuousOn v (closure (D : Set Plane)) →
      ∀ (iv : SobolevEuclidean 2 1 2 D),
      (∀ i, fn iv =ᵐ[volume.restrict ((mesh.cells i).cell : Set Plane)]
      (mesh.cells i).interpolate v) →
      ∀ β h : ℝ, 0 ≤ β → 0 ≤ h →
      (∀ i, (mesh.cells i).aspect ≤ β) → (∀ i, (mesh.cells i).size ≤ h) →
      ∀ {σD σN : Measure Plane}
        {traceD : SobolevEuclidean 2 1 2 D →L[ℝ] Lp ℝ 2 σD}
        {traceN : SobolevEuclidean 2 1 2 D →L[ℝ] Lp ℝ 2 σN}
        {gD : Lp ℝ 2 σD} {gN : Lp ℝ 2 σN} {f : Lp ℝ 2 (volume.restrict (D : Set Plane))}
        {free : Submodule ℝ (SobolevEuclidean 2 1 2 D)} {lift uh : SobolevEuclidean 2 1 2 D},
      free ≤ traceD.ker → iv ∈ poissonDiscreteSpaces free lift →
      isWeakPoissonSolution D traceD traceN gD gN f (poissonH2ToH1 u) →
      isPoissonGalerkinSolution free lift (poissonLoad traceN f gN) uh →
      gradNorm (poissonH2ToH1 u - uh) ≤ C * β * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hI⟩ := poissonQ1Interpolation_gradNorm_le
  refine ⟨C, hC, fun {D I} _ mesh u v hv hc iv hi β h hβ hh hasp hsize
    {σD σN traceD traceN gD gN f free lift uh} hfree hiv hu hg => ?_⟩
  exact ((theorem_1_3 hfree hu hg).2 ⟨iv, hiv, rfl⟩).trans
    (hI mesh u v hv hc iv hi β h hβ hh hasp hsize)

private theorem rectangle_multiIndex_tuple (α : MultiIndexEq (Fin 2) 2) :
    ∃ m : Fin 2 → Fin 2,
      (⟨multiIndexCount m, (sum_multiIndexCount m).le⟩ : MultiIndexLE (Fin 2) 2) = α.val := by
  have ha := α.2
  rw [Fin.sum_univ_two] at ha
  have hcases : α.val.val 0 = 0 ∨ α.val.val 0 = 1 ∨ α.val.val 0 = 2 := by omega
  rcases hcases with h | h | h
  · let m : Fin 2 → Fin 2 := ![1, 1]
    refine ⟨m, Subtype.ext (funext fun i => ?_)⟩
    fin_cases i
    · change multiIndexCount m 0 = α.val.val 0
      rw [show multiIndexCount m 0 = 0 by decide, h]
    · change multiIndexCount m 1 = α.val.val 1
      rw [show multiIndexCount m 1 = 2 by decide]
      omega
  · let m : Fin 2 → Fin 2 := ![0, 1]
    refine ⟨m, Subtype.ext (funext fun i => ?_)⟩
    fin_cases i
    · change multiIndexCount m 0 = α.val.val 0
      rw [show multiIndexCount m 0 = 1 by decide, h]
    · change multiIndexCount m 1 = α.val.val 1
      rw [show multiIndexCount m 1 = 1 by decide]
      omega
  · let m : Fin 2 → Fin 2 := ![0, 0]
    refine ⟨m, Subtype.ext (funext fun i => ?_)⟩
    fin_cases i
    · change multiIndexCount m 0 = α.val.val 0
      rw [show multiIndexCount m 0 = 2 by decide, h]
    · change multiIndexCount m 1 = α.val.val 1
      rw [show multiIndexCount m 1 = 0 by decide]
      omega

private theorem rectangle_linearPart_basis (T : PoissonRectangle) (i : Fin 2) :
    T.linearPart ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) =
      (![T.width / 2, T.height / 2] : Fin 2 → ℝ) i •
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) := by
  ext j
  rw [PoissonRectangle.linearPart_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j; rfl
  · rw [EuclideanSpace.basisFun_toBasis_apply]
    simp [Ne.symm h]

/-- The squared weak Hessian, counting the mixed derivative once, obeys the
diagonal affine change-of-variables estimate (1.78). -/
theorem poissonRectangle_hessian_le (T : PoissonRectangle)
    (u : SobolevEuclidean 2 2 2 T.cell)
    (ur : SobolevEuclidean 2 2 2 poissonReferenceSquare)
    (hur : fn ur =ᵐ[volume.restrict (poissonReferenceSquare : Set Plane)] T.pullback (fn u)) :
    poissonHessianSq ur ≤ (T.size ^ 2 / 4 * T.aspect) * poissonHessianSq u := by
  let R := poissonReferenceSquare
  let A := T.linearPart
  let c := T.center
  let J := T.width / 2 * (T.height / 2)
  let d : Fin 2 → ℝ := ![T.width / 2, T.height / 2]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hw := T.width_pos
  have hh := T.height_pos
  have hJ : 0 < J := by dsimp [J]; positivity
  have hpre : affinePreimage A c T.cell = R := affinePreimage_eq_of_image_eq _ _ T.image_ref
  have hdet : LinearMap.det (A : Plane →ₗ[ℝ] Plane) = J := rectangle_linearPart_det T
  have hd (i : Fin 2) : 0 ≤ d i ∧ d i ≤ T.size / 2 := by
    fin_cases i
    · exact ⟨by change 0 ≤ T.width / 2; positivity,
        div_le_div_of_nonneg_right (le_max_left T.width T.height) (by norm_num)⟩
    · exact ⟨by change 0 ≤ T.height / 2; positivity,
        div_le_div_of_nonneg_right (le_max_right T.width T.height) (by norm_num)⟩
  have hweak := ((memSobolev_fn u).hasWeakIteratedFDerivOn (n := 2) le_rfl).comp_affineEquiv A c
  change HasWeakIteratedFDerivOn 2 (T.pullback (fn u)) _ (affinePreimage A c T.cell) volume at hweak
  rw [hpre] at hweak
  have hweakEq := (hweak.congr_ae hur.symm (Filter.EventuallyEq.refl _ _)).weakIteratedFDeriv_ae_eq
  unfold poissonHessianSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨m, hm⟩ := rectangle_multiIndex_tuple α
  let q : Plane → Plane [×2]→L[ℝ] ℝ := weakIteratedFDeriv 2 (fn u) T.cell volume
  let a : ℝ := ∏ j, d (m j)
  let p : Plane → ℝ := fun x => (weakDeriv u α.val : Plane → ℝ) (A x + c)
  have h1 := weakDeriv_multiIndexCount_ae_eq ur (by decide : 2 ≤ 2) m
  have h2 := weakDeriv_multiIndexCount_ae_eq u (by decide : 2 ≤ 2) m
  rw [hm] at h1 h2
  have he : (fun x => (weakDeriv ur α.val : Plane → ℝ) x) =ᵐ[volume.restrict (R : Set Plane)]
      a • p := by
    have h2' := IsDiffeoOnWithBoundedJacobian.ae_comp_restrict
      (Ω' := affinePreimage A c T.cell) (isDiffeoOnWithBoundedJacobian_affine A c T.cell) h2
    change ∀ᵐ x ∂volume.restrict ((affinePreimage A c T.cell : Opens Plane) : Set Plane), _ at h2'
    rw [hpre] at h2'
    filter_upwards [h1, h2', (ae_restrict_iff' R.isOpen.measurableSet).2 hweakEq] with x hx1 hx2 hx3
    rw [hx1, hx3, Pi.smul_apply]
    change q (A x + c) (fun j => A (b (m j))) = a • p x
    simp only [A, b, rectangle_linearPart_basis]
    rw [ContinuousMultilinearMap.map_smul_univ]
    exact congrArg (fun z => a • z) hx2.symm
  have hnorm := eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) he
  rw [eLpNorm_const_smul] at hnorm
  have hchange := eLpNorm_comp_affine (μ := (volume : Measure Plane)) A c
    T.cell.isOpen.measurableSet (weakDeriv u α.val : Plane → ℝ) 2
  change eLpNorm p 2 (volume.restrict ((affinePreimage A c T.cell : Opens Plane) : Set Plane)) = _
    at hchange
  rw [hpre, hdet, abs_of_pos (inv_pos.mpr hJ), ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hJ.le) (by norm_num),
    ← Real.sqrt_eq_rpow] at hchange
  have ha0 : 0 ≤ a := Finset.prod_nonneg fun j _ => (hd (m j)).1
  have ha : a ≤ (T.size / 2) ^ 2 := by
    rw [show a = d (m 0) * d (m 1) by exact Fin.prod_univ_two _ , pow_two]
    exact mul_le_mul (hd _).2 (hd _).2 (hd _).1 ((hd (m 0)).1.trans (hd (m 0)).2)
  rw [hchange, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ha0] at hnorm
  have hreal := congrArg ENNReal.toReal hnorm
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← Lp.norm_def, ← Lp.norm_def] at hreal
  rw [topDeriv_apply, topDeriv_apply, hreal, mul_pow, mul_pow,
    Real.sq_sqrt (inv_nonneg.mpr hJ.le), ← (rectangle_aspect_factors T).2, div_eq_mul_inv,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change a ^ 2 * J⁻¹ ≤ (T.size / 2) ^ 4 * J⁻¹
  calc
    _ ≤ ((T.size / 2) ^ 2) ^ 2 * J⁻¹ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 ha 2) (inv_nonneg.mpr hJ.le)
    _ = _ := by ring

private theorem rectangle_exists_sobolevPullback (T : PoissonRectangle) {m : ℕ}
    (u : SobolevEuclidean 2 m 2 T.cell) :
    ∃ ur : SobolevEuclidean 2 m 2 poissonReferenceSquare,
      fn ur =ᵐ[volume.restrict (poissonReferenceSquare : Set Plane)] T.pullback (fn u) :=
  ((rectangle_pullback_memSobolev T (memSobolev_fn u)).memSobolevMultiIndex
    (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex

/-- Affine pullback of the weak Sobolev class to the reference square. -/
noncomputable def PoissonRectangle.sobolevPullback (T : PoissonRectangle) {m : ℕ}
    (u : SobolevEuclidean 2 m 2 T.cell) : SobolevEuclidean 2 m 2 poissonReferenceSquare :=
  (rectangle_exists_sobolevPullback T u).choose

/-- The function representative of a Sobolev pullback agrees almost everywhere with
composition by the rectangle map. -/
theorem PoissonRectangle.fn_sobolevPullback (T : PoissonRectangle) {m : ℕ}
    (u : SobolevEuclidean 2 m 2 T.cell) :
    fn (T.sobolevPullback u) =ᵐ[volume.restrict (poissonReferenceSquare : Set Plane)]
      T.pullback (fn u) :=
  (rectangle_exists_sobolevPullback T u).choose_spec


private theorem referenceSquare_l2_le_gradNorm_of_integral_eq_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevEuclidean 2 1 2 poissonReferenceSquare,
      (∫ x in (poissonReferenceSquare : Set Plane), fn u x) = 0 →
      ‖weakDeriv u 0‖ ≤ C * gradNorm u := by
  let S := poissonReferenceSquare
  let μ := volume.restrict (S : Set Plane)
  have hfinite : volume (S : Set Plane) ≠ ⊤ := referenceSquare_bounded.measure_lt_top.ne
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite
  have hne : (S : Set Plane).Nonempty := by
    refine ⟨0, ?_⟩
    change (0 : Plane) ∈ (EuclideanSpace.rect (-1) 1 (-1) 1 : Set Plane)
    rw [EuclideanSpace.mem_rect]
    norm_num [PiLp.zero_apply]
  have hvol : 0 < (volume (S : Set Plane)).toReal :=
    ENNReal.toReal_pos (S.isOpen.measure_ne_zero volume hne) hfinite
  let ℓ := Elliptic.load S (Lp.const 2 μ (1 : ℝ))
  have hℓ (v : SobolevEuclidean 2 1 2 S) :
      ℓ v = ∫ x in (S : Set Plane), fn v x := by
    unfold ℓ
    rw [Elliptic.load_apply]
    exact integral_congr_ae ((Lp.coeFn_const 2 μ (1 : ℝ)).mono fun x hx => by
      change (Lp.const 2 μ (1 : ℝ)) x * fn v x = _
      change (Lp.const 2 μ (1 : ℝ)) x = 1 at hx
      rw [hx, one_mul])
  have hker (v : SobolevEuclidean 2 1 2 S)
      (hv : ∃ q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 0,
        fn v =ᵐ[μ] fun x => MvPolynomial.eval (fun i => x i) q)
      (hzero : ℓ v = 0) : v = 0 := by
    obtain ⟨q, hq, hrep⟩ := hv
    have hq0 : q.totalDegree = 0 := Nat.le_zero.mp
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hq)
    have hc : fn v =ᵐ[μ] fun _ => q.coeff 0 := hrep.mono fun x hx =>
      hx.trans ((congrArg (MvPolynomial.eval (fun i => x i))
        ((MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hq0)).trans (MvPolynomial.eval_C _))
    rw [hℓ, integral_congr_ae hc, setIntegral_const, smul_eq_mul] at hzero
    have hc0 : q.coeff 0 = 0 := (mul_eq_zero.mp hzero).resolve_left (by
      rw [measureReal_def]
      exact hvol.ne')
    have hc' : fn v =ᵐ[μ] (0 : Plane → ℝ) := hc.mono fun x hx => hx.trans hc0
    exact ext_of_fn_ae_eq (hc'.trans fn_zero.symm)
  have hExt : IsSobolevExtensionDomain 2 2 S :=
    referenceSquare_extension.isSobolevExtensionDomain 2
  obtain ⟨C, hC, hPW⟩ :=
    SobolevEuclidean.exists_norm_le_topSeminorm_add_abs_of_isPreconnected (k := 0) (p := 2)
      hExt hfinite referenceSquare_preconnected ℓ hker
  refine ⟨C, hC, fun u hu => (norm_weakDeriv_le u 0).trans ?_⟩
  have h := hPW u
  have ht : topSeminorm ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (0 + 1) ((2 : NNReal) : ℝ≥0∞) S volume u = gradNorm u := topSeminorm_one_eq_gradNorm u
  rw [ht] at h
  have hzero : ℓ u = 0 := (hℓ u).trans hu
  have h' : ‖u‖ ≤ C * (gradNorm u + |ℓ u|) := h
  rwa [hzero, abs_zero, add_zero] at h'

private theorem rectangle_l2Sq_eq (D : Opens Plane) (u : SobolevEuclidean 2 1 2 D) :
    poissonTriangleDerivativeSq D 0 (fn u) = ‖weakDeriv u 0‖ ^ 2 := by
  rw [poissonTriangleDerivativeSq_zero ((memSobolev_fn u).mono_order (by decide : (0 : ℕ∞) ≤ 1)),
    Lp.norm_def]
  rfl

private theorem rectangle_pullback_l2_bound (T : PoissonRectangle)
    (u : SobolevEuclidean 2 1 2 T.cell) :
    ‖weakDeriv u 0‖ ≤ Real.sqrt (T.width / 2 * (T.height / 2)) *
      ‖weakDeriv (T.sobolevPullback u) 0‖ := by
  let J := T.width / 2 * (T.height / 2)
  have hJ : 0 < J := by dsimp [J]; have := T.width_pos; have := T.height_pos; positivity
  have h := rectangle_volume_affine T ((memSobolev_fn u).mono_order (by decide : (0 : ℕ∞) ≤ 1))
  have hrep : poissonTriangleDerivativeSq poissonReferenceSquare 0 (T.pullback (fn u)) =
      poissonTriangleDerivativeSq poissonReferenceSquare 0 (fn (T.sobolevPullback u)) := by
    unfold poissonTriangleDerivativeSq
    rw [sobolevSeminorm_congr_ae (T.fn_sobolevPullback u).symm]
  rw [rectangle_l2Sq_eq, hrep, rectangle_l2Sq_eq] at h
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow, Real.sq_sqrt hJ.le]
  exact h

private theorem rectangle_pullback_grad_bound (T : PoissonRectangle)
    (u : SobolevEuclidean 2 1 2 T.cell) :
    gradNorm (T.sobolevPullback u) ≤
      (T.size / 2 * (Real.sqrt (T.width / 2 * (T.height / 2)))⁻¹) * gradNorm u := by
  let J := T.width / 2 * (T.height / 2)
  have hJ : 0 < J := by dsimp [J]; have := T.width_pos; have := T.height_pos; positivity
  have hsize : 0 ≤ T.size / 2 := by
    exact div_nonneg (T.width_pos.le.trans (le_max_left _ _)) (by norm_num)
  have h :=
    sobolevSeminorm_comp_affine_le_of_image T.linearPart T.center T.image_ref (memSobolev_fn u)
  rw [rectangle_linearPart_det, abs_of_pos hJ, Real.rpow_neg hJ.le, ← Real.sqrt_eq_rpow, pow_one]
    at h
  have hC : 0 ≤ T.size / 2 * (Real.sqrt J)⁻¹ := mul_nonneg hsize (by positivity)
  have hnorm : ‖(T.linearPart : Plane →L[ℝ] Plane)‖ * (Real.sqrt J)⁻¹ ≤
      T.size / 2 * (Real.sqrt J)⁻¹ :=
    mul_le_mul_of_nonneg_right (rectangle_norm_le T) (by positivity)
  have hs := triangle_sq_seminorm_compare (memSobolev_fn u) (by positivity)
    (pow_le_pow_left₀ (by positivity) hnorm 2) h
  have hrep : poissonTriangleDerivativeSq poissonReferenceSquare 1 (T.pullback (fn u)) =
      poissonTriangleDerivativeSq poissonReferenceSquare 1 (fn (T.sobolevPullback u)) := by
    unfold poissonTriangleDerivativeSq
    rw [sobolevSeminorm_congr_ae (T.fn_sobolevPullback u).symm]
  change poissonTriangleDerivativeSq poissonReferenceSquare 1 (T.pullback (fn u)) ≤ _ at hs
  rw [hrep, poissonTriangleDerivativeSq_one, poissonTriangleDerivativeSq_one] at hs
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hC (gradNorm_nonneg _))
  rw [mul_pow]
  exact hs

private theorem rectangle_pullback_integral_eq_zero (T : PoissonRectangle)
    (u : SobolevEuclidean 2 1 2 T.cell)
    (hu : (∫ x in (T.cell : Set Plane), fn u x) = 0) :
    (∫ x in (poissonReferenceSquare : Set Plane), fn (T.sobolevPullback u) x) = 0 := by
  rw [integral_congr_ae (T.fn_sobolevPullback u)]
  have hpre := congrArg (fun D : Opens Plane => (D : Set Plane))
    (affinePreimage_eq_of_image_eq T.linearPart T.center T.image_ref)
  rw [← hpre]
  change (∫ x in (fun y => T.linearPart y + T.center) ⁻¹' (T.cell : Set Plane),
    fn u (T.linearPart x + T.center)) = 0
  rw [setIntegral_comp_affine (μ := volume) T.linearPart T.center, hu, smul_zero]

/-- The mean-zero Poincaré inequality on physical axis-aligned rectangles.
The constant is independent of the rectangle, including its aspect ratio. -/
theorem poissonRectangle_poincare_mean_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : PoissonRectangle) (u : SobolevEuclidean 2 1 2 T.cell),
      (∫ x in (T.cell : Set Plane), fn u x) = 0 →
      ‖weakDeriv u 0‖ ≤ C * T.size * gradNorm u := by
  obtain ⟨C, hC, href⟩ := referenceSquare_l2_le_gradNorm_of_integral_eq_zero
  refine ⟨C / 2, by positivity, fun T u h0 => ?_⟩
  let J := T.width / 2 * (T.height / 2)
  have hJ : 0 < J := by dsimp [J]; have := T.width_pos; have := T.height_pos; positivity
  let ur := T.sobolevPullback u
  have hr := href ur (rectangle_pullback_integral_eq_zero T u h0)
  calc
    ‖weakDeriv u 0‖ ≤ Real.sqrt J * ‖weakDeriv ur 0‖ := rectangle_pullback_l2_bound T u
    _ ≤ Real.sqrt J * (C * gradNorm ur) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ Real.sqrt J * (C * ((T.size / 2 * (Real.sqrt J)⁻¹) * gradNorm u)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (rectangle_pullback_grad_bound T u) hC.le) (by positivity)
    _ = C / 2 * T.size * gradNorm u := by
      calc
        _ = (Real.sqrt J * (Real.sqrt J)⁻¹) * (C / 2 * T.size * gradNorm u) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (Real.sqrt_pos.2 hJ).ne', one_mul]

/-- Affine pullback of a weak H² class to the reference square. -/
noncomputable def PoissonRectangle.h2Pullback (T : PoissonRectangle)
    (u : SobolevEuclidean 2 2 2 T.cell) : SobolevEuclidean 2 2 2 poissonReferenceSquare :=
  T.sobolevPullback u

/-- The function representative of an $H^2$ pullback agrees almost everywhere with
composition by the rectangle map. -/
theorem PoissonRectangle.fn_h2Pullback (T : PoissonRectangle)
    (u : SobolevEuclidean 2 2 2 T.cell) :
    fn (T.h2Pullback u) =ᵐ[volume.restrict (poissonReferenceSquare : Set Plane)]
      T.pullback (fn u) :=
  T.fn_sobolevPullback u

/-- **Proposition 1.17** of [elman2014finite], in the book's gradient and
mixed-once weak Hessian conventions. -/
theorem proposition_1_17 (T : PoissonRectangle) (u : SobolevEuclidean 2 2 2 T.cell)
    (v : Plane → ℝ) (hv : fn u =ᵐ[volume.restrict (T.cell : Set Plane)] v) :
    poissonTriangleDerivativeSq T.cell 1 (v - T.interpolate v) ≤ T.aspect *
      poissonTriangleDerivativeSq poissonReferenceSquare 1
        (T.pullback v - poissonReferenceTensor q1Axis (T.pullback v)) ∧
    poissonHessianSq (T.h2Pullback u) ≤ (T.size ^ 2 / 4 * T.aspect) * poissonHessianSq u :=
  ⟨(proposition_1_17_tensor T ((memSobolev_fn u).congr_ae hv)).1,
    poissonRectangle_hessian_le T u _ (T.fn_h2Pullback u)⟩

/-- Every physical rectangle has a closure-continuous representative for its
H² data, so its vertex interpolant can use the Sobolev representative. -/
theorem poissonRectangle_H2_exists_continuous_representative (T : PoissonRectangle)
    (u : SobolevEuclidean 2 2 2 T.cell) :
    ∃ v : Plane → ℝ, SobolevMultiIndex.fn u =ᵐ[volume.restrict (T.cell : Set Plane)] v ∧
      ContinuousOn v (closure (T.cell : Set Plane)) := by
  let S : PoissonRectangle := ⟨WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2], 1, 1,
    by norm_num, by norm_num⟩
  have hS : S.cell = EuclideanSpace.rect 0 1 0 1 := by
    simp [S, PoissonRectangle.cell]
    norm_num
  have href : IsSobolevExtensionDomainAll 2 poissonReferenceSquare :=
    isSobolevExtensionDomainAll_unitSquare.of_preimage_affine S.linearPart S.center
      (congrArg (fun U : Opens Plane => (U : Set Plane))
        (affinePreimage_eq_of_image_eq _ _ (hS ▸ S.image_ref)).symm)
  have hExt : IsSobolevExtensionDomainAll 2 T.cell :=
    href.of_image_affine T.linearPart T.center T.image_ref
  exact exists_poissonH2_continuous_representative hExt
    (Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)) u

private theorem rectangle_size_pos (T : PoissonRectangle) : 0 < T.size :=
  T.width_pos.trans_le (le_max_left _ _)

private theorem rectangle_size_factor (T : PoissonRectangle) :
    (T.size / 2) ^ 2 / (T.width / 2 * (T.height / 2)) = T.aspect := by
  let J := T.width / 2 * (T.height / 2)
  have hJ : 0 < J := by dsimp [J]; have := T.width_pos; have := T.height_pos; positivity
  have hS := rectangle_size_pos T
  have hsq : T.size ^ 2 / 4 = (T.size / 2) ^ 2 := by ring
  have hf := (rectangle_aspect_factors T).2
  rw [hsq] at hf
  apply (div_eq_iff hJ.ne').mpr
  apply mul_left_cancel₀ (show (T.size / 2) ^ 2 ≠ 0 by positivity)
  calc
    _ = (T.size / 2) ^ 4 := by ring
    _ = ((T.size / 2) ^ 2 * T.aspect) * J := (div_eq_iff hJ.ne').mp hf
    _ = _ := by ring

private theorem rectangle_derivative_factor (T : PoissonRectangle) (k : ℕ) :
    ((T.size / 2) ^ (k + 1)) ^ 2 * (T.width / 2 * (T.height / 2))⁻¹ =
      (T.size / 2) ^ (2 * k) * T.aspect := by
  let s := T.size / 2
  let J := T.width / 2 * (T.height / 2)
  change (s ^ (k + 1)) ^ 2 * J⁻¹ = s ^ (2 * k) * T.aspect
  calc
    _ = (s ^ k) ^ 2 * (s ^ 2 / J) := by rw [pow_succ s k]; ring
    _ = _ := by
      rw [show s ^ 2 / J = T.aspect from rectangle_size_factor T, ← pow_mul, Nat.mul_comm k 2]

private theorem rectangle_pullbackDerivative (T : PoissonRectangle) (k : ℕ) {u : Plane → ℝ}
    (hu : MemSobolev u (k + 1) 2 T.cell volume) :
    poissonTriangleDerivativeSq poissonReferenceSquare (k + 1) (T.pullback u) ≤
      ((T.size / 2) ^ (2 * k) * T.aspect) * poissonTriangleDerivativeSq T.cell (k + 1) u := by
  have hx := T.width_pos
  have hy := T.height_pos
  have hS := rectangle_size_pos T
  have hJ : 0 < T.width / 2 * (T.height / 2) := by positivity
  have h := sobolevSeminorm_comp_affine_le_of_image _ _ T.image_ref hu
  rw [rectangle_linearPart_det, abs_of_pos hJ, Real.rpow_neg hJ.le, ← Real.sqrt_eq_rpow] at h
  refine triangle_sq_seminorm_compare hu (by positivity) ?_ h
  rw [mul_pow, inv_pow, Real.sq_sqrt hJ.le, ← rectangle_derivative_factor T k]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (pow_le_pow_left₀
      (norm_nonneg _) (rectangle_norm_le T) _) _) (by positivity)

private theorem rectangle_square_aspect (T : PoissonRectangle) (hs : T.width = T.height) :
    T.aspect = 1 := by
  simp [PoissonRectangle.aspect, hs, T.height_pos.ne']

/-- On a square, the affine map preserves squared gradient energy in two dimensions. -/
theorem poissonSquare_gradient_pullback_eq (T : PoissonRectangle)
    (hs : T.width = T.height) {u : Plane → ℝ} (hu : MemSobolev u 1 2 T.cell volume) :
    poissonTriangleDerivativeSq T.cell 1 u =
      poissonTriangleDerivativeSq poissonReferenceSquare 1 (T.pullback u) := by
  have ha := rectangle_square_aspect T hs
  have hphys := rectangle_firstDerivative T hu
  have href := rectangle_pullbackDerivative T 0 hu
  rw [ha, one_mul] at hphys
  simpa only [Nat.zero_add, mul_zero, pow_zero, ha, one_mul] using le_antisymm hphys
    (by simpa only [mul_zero, pow_zero, ha, one_mul] using href)

private theorem rectangle_tensor_error_pullback (T : PoissonRectangle) {k : ℕ}
    (axis : Fin (k + 1) → ℝ) (u : Plane → ℝ) :
    T.pullback (u - T.tensorInterpolate axis u) =
      T.pullback u - poissonReferenceTensor axis (T.pullback u) := by
  rw [← T.pullback_tensorInterpolate]
  rfl

private theorem rectangle_square_linearPart (T : PoissonRectangle)
    (hs : T.width = T.height) (x : Plane) :
    T.linearPart x = (T.size / 2) • x := by
  have hsize : T.size = T.width := by simp [PoissonRectangle.size, hs]
  ext i
  rw [PoissonRectangle.linearPart_apply, PiLp.smul_apply, smul_eq_mul, hsize]
  fin_cases i <;> simp [hs]

/-- For a square, every component of the top weak derivative has the same
scaling factor. The squared seminorm has the factor $({h}/{2})^{2k}$ in
order $k+1$ because the Jacobian determinant cancels two powers. -/
theorem poissonSquare_topDerivative_pullback_eq (T : PoissonRectangle)
    (hs : T.width = T.height) {k : ℕ} (u : SobolevEuclidean 2 (k + 1) 2 T.cell) :
    poissonTopDerivativeSq (T.sobolevPullback u) =
      (T.size / 2) ^ (2 * k) * poissonTopDerivativeSq u := by
  let R := poissonReferenceSquare
  let A := T.linearPart
  let c := T.center
  let J := T.width / 2 * (T.height / 2)
  let s := T.size / 2
  let ur := T.sobolevPullback u
  have hw := T.width_pos
  have hh := T.height_pos
  have hsize := rectangle_size_pos T
  have hJ : 0 < J := by dsimp [J]; positivity
  have hpre : affinePreimage A c T.cell = R := affinePreimage_eq_of_image_eq _ _ T.image_ref
  have hdet : LinearMap.det (A : Plane →ₗ[ℝ] Plane) = J := rectangle_linearPart_det T
  have hA (x : Plane) : A x = s • x := rectangle_square_linearPart T hs x
  unfold poissonTopDerivativeSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  let n := ∑ i, α.val.val i
  have hn : n = k + 1 := α.property
  let a := s ^ (k + 1)
  let p : Plane → ℝ := fun x => (weakDeriv u α.val : Plane → ℝ) (A x + c)
  let q : Plane → Plane [×n]→L[ℝ] ℝ := weakIteratedFDeriv n (fn u) T.cell volume
  have hweak := ((memSobolev_fn u).hasWeakIteratedFDerivOn (n := n)
    (by exact_mod_cast hn.le)).comp_affineEquiv A c
  change HasWeakIteratedFDerivOn n (T.pullback (fn u)) _ (affinePreimage A c T.cell) volume at hweak
  rw [hpre] at hweak
  have hweakEq :=
    (hweak.congr_ae (T.fn_sobolevPullback u).symm
      (Filter.EventuallyEq.refl _ _)).weakIteratedFDeriv_ae_eq
  have h1 := weakDeriv_ae_eq_weakIteratedFDeriv_apply ur α.val
  have h2 := weakDeriv_ae_eq_weakIteratedFDeriv_apply u α.val
  have he : (fun x => (weakDeriv ur α.val : Plane → ℝ) x) =ᵐ[volume.restrict (R : Set Plane)]
      a • p := by
    have h2' := IsDiffeoOnWithBoundedJacobian.ae_comp_restrict
      (Ω' := affinePreimage A c T.cell) (isDiffeoOnWithBoundedJacobian_affine A c T.cell) h2
    change ∀ᵐ x ∂volume.restrict ((affinePreimage A c T.cell : Opens Plane) : Set Plane), _ at h2'
    rw [hpre] at h2'
    filter_upwards [h1, h2', (ae_restrict_iff' R.isOpen.measurableSet).2 hweakEq] with x hx1 hx2 hx3
    rw [hx1, hx3, Pi.smul_apply]
    let dirs := multiIndexTuple ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis :
      Fin 2 → Plane) α.val.val
    change q (A x + c) (fun j => A (dirs j)) = a • p x
    rw [show (fun j => A (dirs j)) = fun j => s • dirs j from funext (fun j => hA (dirs j)),
      ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, congrArg (fun j : ℕ => s ^ j) hn]
    exact congrArg (fun z => a • z) hx2.symm
  have hnorm := eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) he
  rw [eLpNorm_const_smul] at hnorm
  have hchange := eLpNorm_comp_affine (μ := (volume : Measure Plane)) A c
    T.cell.isOpen.measurableSet (weakDeriv u α.val : Plane → ℝ) 2
  change eLpNorm p 2 (volume.restrict ((affinePreimage A c T.cell : Opens Plane) : Set Plane)) = _
    at hchange
  rw [hpre, hdet, abs_of_pos (inv_pos.mpr hJ), ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hJ.le) (by norm_num),
    ← Real.sqrt_eq_rpow] at hchange
  have ha0 : 0 ≤ a := by dsimp [a, s]; positivity
  rw [hchange, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ha0] at hnorm
  have hreal := congrArg ENNReal.toReal hnorm
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← Lp.norm_def, ← Lp.norm_def] at hreal
  rw [topDeriv_apply, topDeriv_apply, hreal, mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hJ.le),
    ← mul_assoc]
  change ((T.size / 2) ^ (k + 1)) ^ 2 * (T.width / 2 * (T.height / 2))⁻¹ * _ = _
  rw [rectangle_derivative_factor T k, rectangle_square_aspect T hs, mul_one]

/-- **Proposition 1.22** of [elman2014finite]. The Q₂ nodal energy error on a
physical square is exactly its reference value. The squared third-derivative
seminorm has the sharp factor $h^4/16$ with the mixed derivatives counted once. -/
theorem proposition_1_22 (T : PoissonRectangle) (hs : T.width = T.height)
    (u : SobolevEuclidean 2 3 2 T.cell) (v : Plane → ℝ)
    (hv : fn u =ᵐ[volume.restrict (T.cell : Set Plane)] v) :
    poissonTriangleDerivativeSq T.cell 1 (v - T.tensorInterpolate q2Axis v) =
      poissonTriangleDerivativeSq poissonReferenceSquare 1
        (T.pullback v - poissonReferenceTensor q2Axis (T.pullback v)) ∧
    poissonTopDerivativeSq (T.sobolevPullback u) ≤
      (T.width ^ 4 / 16) * poissonTopDerivativeSq u := by
  have hu : MemSobolev v 3 2 T.cell volume := (memSobolev_fn u).congr_ae hv
  have herr : MemSobolev (v - T.tensorInterpolate q2Axis v) 1 2 T.cell volume :=
    (hu.mono_order (by decide)).sub (rectangle_tensorInterp_memSobolev T q2Axis v 1)
  refine ⟨?_, le_of_eq ?_⟩
  · rw [← rectangle_tensor_error_pullback T q2Axis v]
    exact poissonSquare_gradient_pullback_eq T hs herr
  · have hsize : T.size = T.width := by simp [PoissonRectangle.size, hs]
    rw [poissonSquare_topDerivative_pullback_eq T hs u, hsize]
    ring

/-- A fixed tensor grid of degree $k$ gives a local gradient interpolation bound of
order $j$ when the data have $H^{j+1}$ regularity and $1 ≤ j ≤ k$. The bound is in the
weak tensor operator seminorm, with a constant depending on the reference nodes. -/
theorem poissonRectangle_tensorInterpolation_gradient_le_of_order {k j : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k)
    (axis : Fin (k + 1) → ℝ) (haxis : Function.Injective axis)
    (hnode : ∀ i, axis i ∈ Icc (-1 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : PoissonRectangle) (u : Plane → ℝ),
      MemSobolev u (j + 1) 2 T.cell volume → ContinuousOn u (closure (T.cell : Set Plane)) →
      poissonTriangleDerivativeSq T.cell 1 (u - T.tensorInterpolate axis u) ≤
        (C * T.aspect ^ 2 * (T.size / 2) ^ (2 * j)) *
          poissonTriangleDerivativeSq T.cell (j + 1) u := by
  obtain ⟨C, hC, href⟩ :=
    referenceTensorInterpolation_of_order hj hjk (m := 1) (by omega) axis haxis hnode
  refine ⟨C ^ 2, sq_nonneg C, fun T u hu hc => ?_⟩
  have hT : 0 ≤ T.aspect := zero_le_one.trans T.one_le_aspect
  have hu₁ : MemSobolev u 1 2 T.cell volume :=
    hu.mono_order (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
  have herr := hu₁.sub (rectangle_tensorInterp_memSobolev T axis u 1)
  have hgrad := rectangle_firstDerivative T herr
  rw [rectangle_tensor_error_pullback] at hgrad
  have hderiv := rectangle_pullbackDerivative T j hu
  have hrep := rectangle_pullback_memSobolev T hu
  have hbound := triangle_sq_seminorm_compare hrep hC le_rfl
    (href _ hrep (rectangle_pullback_continuousOn T hc))
  calc
    _ ≤ T.aspect * (C ^ 2 * poissonTriangleDerivativeSq poissonReferenceSquare (j + 1)
        (T.pullback u)) := hgrad.trans (mul_le_mul_of_nonneg_left hbound hT)
    _ ≤ T.aspect * (C ^ 2 * (((T.size / 2) ^ (2 * j) * T.aspect) *
        poissonTriangleDerivativeSq T.cell (j + 1) u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hderiv (sq_nonneg C)) hT
    _ = _ := by ring

/-- The local tensor interpolation rate on an axis-aligned rectangle, in the
weak tensor operator seminorm. The constant depends only on the fixed reference
nodes. -/
theorem poissonRectangle_tensorInterpolation_gradient_le {k : ℕ} (hk : 1 ≤ k)
    (axis : Fin (k + 1) → ℝ) (haxis : Function.Injective axis)
    (hnode : ∀ i, axis i ∈ Icc (-1 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : PoissonRectangle) (u : Plane → ℝ),
      MemSobolev u (k + 1) 2 T.cell volume → ContinuousOn u (closure (T.cell : Set Plane)) →
      poissonTriangleDerivativeSq T.cell 1 (u - T.tensorInterpolate axis u) ≤
        (C * T.aspect ^ 2 * (T.size / 2) ^ (2 * k)) *
          poissonTriangleDerivativeSq T.cell (k + 1) u :=
  poissonRectangle_tensorInterpolation_gradient_le_of_order hk le_rfl axis haxis hnode

/-- A weak Sobolev function of order $k+1$ viewed as an element of the energy space. -/
noncomputable def poissonHigherToH1 {D : Opens Plane} {k : ℕ}
    (u : SobolevEuclidean 2 (k + 1) 2 D) : SobolevEuclidean 2 1 2 D :=
  SobolevMultiIndex.toLowerOrder (k := k + 1) (k' := 1) (ι := Fin 2)
    ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 D volume (by omega) u

/-- The conforming rectangular tensor interpolant of fixed degree $k$ has a global
gradient error bound of order $j$ for available Sobolev regularity $H^{j+1}$, where
$1 ≤ j ≤ k$. The cellwise interpolation identities specify the conforming interpolant. -/
theorem poissonTensorInterpolation_gradNorm_le_of_order {k j : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k)
    (axis : Fin (k + 1) → ℝ) (haxis : Function.Injective axis)
    (hnode : ∀ i, axis i ∈ Icc (-1 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} {I : Type*} [Fintype I]
      (mesh : PoissonRectanglePartition D I)
      (u : SobolevEuclidean 2 (j + 1) 2 D) (v : Plane → ℝ),
      fn u =ᵐ[volume.restrict (D : Set Plane)] v → ContinuousOn v (closure (D : Set Plane)) →
      ∀ (iv : SobolevEuclidean 2 1 2 D),
      (∀ i, fn iv =ᵐ[volume.restrict ((mesh.cells i).cell : Set Plane)]
        (mesh.cells i).tensorInterpolate axis v) →
      ∀ β h : ℝ, 0 ≤ β → 0 ≤ h →
      (∀ i, (mesh.cells i).aspect ≤ β) → (∀ i, (mesh.cells i).size ≤ h) →
      gradNorm (poissonHigherToH1 u - iv) ≤
        C * β * (h / 2) ^ j * Real.sqrt (poissonTopDerivativeSq u) := by
  obtain ⟨A, hA, hlocal⟩ :=
    poissonRectangle_tensorInterpolation_gradient_le_of_order hj hjk axis haxis hnode
  obtain ⟨B, hB, hbook⟩ := poissonTopDerivative_tensorSq_le (j + 1)
  refine ⟨Real.sqrt (A * B), Real.sqrt_nonneg _,
    fun {D I} _ mesh u v hv hc iv hi β h hβ hh hasp hsize => ?_⟩
  have hu := (memSobolev_fn u).congr_ae hv
  have hrep : fn (poissonHigherToH1 u) =ᵐ[volume.restrict (D : Set Plane)] v := hv
  have herror := memSobolev_fn (poissonHigherToH1 u - iv)
  have hs :
      poissonTriangleDerivativeSq D 1 (fn (poissonHigherToH1 u - iv)) ≤
        (A * β ^ 2 * (h / 2) ^ (2 * j)) * poissonTriangleDerivativeSq D (j + 1) v := by
    rw [rectangleDerivativeSq_eq_sum mesh herror, rectangleDerivativeSq_eq_sum mesh hu,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    let μ := volume.restrict ((mesh.cells i).cell : Set Plane)
    have hm : fn (poissonHigherToH1 u - iv) =ᵐ[μ] fn (poissonHigherToH1 u) - fn iv :=
      ae_restrict_of_ae_restrict_of_subset (mesh.cell_le i)
        (SobolevMultiIndex.fn_sub (poissonHigherToH1 u) iv)
    have hrepi : fn (poissonHigherToH1 u) =ᵐ[μ] v :=
      ae_restrict_of_ae_restrict_of_subset (mesh.cell_le i) hrep
    have hlocRep := hm.trans (hrepi.sub (hi i))
    rw [triangleDerivativeSq_ae_eq hlocRep]
    have hloc := hlocal (mesh.cells i) v (hu.mono_set (mesh.cell_le i))
      (hc.mono (closure_mono (mesh.cell_le i)))
    refine hloc.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    refine mul_le_mul
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (mesh.cells i).one_le_aspect) (hasp i) 2) hA)
      (pow_le_pow_left₀ (by positivity [rectangle_size_pos (mesh.cells i)]) ?_ (2 * j))
      (by positivity [rectangle_size_pos (mesh.cells i)]) (by positivity)
    exact div_le_div_of_nonneg_right (hsize i) (by norm_num)
  rw [poissonTriangleDerivativeSq_one] at hs
  have ht := hbook u
  rw [triangleDerivativeSq_ae_eq hv] at ht
  have hbound := hs.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hA hB),
    Real.sq_sqrt (poissonTopDerivativeSq_nonneg u), ← pow_mul, Nat.mul_comm j 2]
  convert hbound using 1
  ring

/-- **Theorem 1.21** of [elman2014finite] on axis-aligned rectangular meshes.
A conforming admissible tensor nodal interpolant and a common aspect bound yield
the order-$k$ Galerkin energy error estimate in the book's Sobolev seminorm. -/
theorem theorem_1_21_rectangular {k : ℕ} (hk : 1 ≤ k)
    (axis : Fin (k + 1) → ℝ) (haxis : Function.Injective axis)
    (hnode : ∀ i, axis i ∈ Icc (-1 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} {I : Type*} [Fintype I]
      (mesh : PoissonRectanglePartition D I)
      (u : SobolevEuclidean 2 (k + 1) 2 D) (v : Plane → ℝ),
      fn u =ᵐ[volume.restrict (D : Set Plane)] v → ContinuousOn v (closure (D : Set Plane)) →
      ∀ (iv : SobolevEuclidean 2 1 2 D),
      (∀ i, fn iv =ᵐ[volume.restrict ((mesh.cells i).cell : Set Plane)]
        (mesh.cells i).tensorInterpolate axis v) →
      ∀ β h : ℝ, 0 ≤ β → 0 ≤ h →
      (∀ i, (mesh.cells i).aspect ≤ β) → (∀ i, (mesh.cells i).size ≤ h) →
      ∀ {σD σN : Measure Plane}
        {traceD : SobolevEuclidean 2 1 2 D →L[ℝ] Lp ℝ 2 σD}
        {traceN : SobolevEuclidean 2 1 2 D →L[ℝ] Lp ℝ 2 σN}
        {gD : Lp ℝ 2 σD} {gN : Lp ℝ 2 σN} {f : Lp ℝ 2 (volume.restrict (D : Set Plane))}
        {free : Submodule ℝ (SobolevEuclidean 2 1 2 D)} {lift uh : SobolevEuclidean 2 1 2 D},
      free ≤ traceD.ker → iv ∈ poissonDiscreteSpaces free lift →
      isWeakPoissonSolution D traceD traceN gD gN f (poissonHigherToH1 u) →
      isPoissonGalerkinSolution free lift (poissonLoad traceN f gN) uh →
      gradNorm (poissonHigherToH1 u - uh) ≤
        C * β * (h / 2) ^ k * Real.sqrt (poissonTopDerivativeSq u) := by
  obtain ⟨C, hC, hI⟩ := poissonTensorInterpolation_gradNorm_le_of_order hk le_rfl axis haxis hnode
  refine ⟨C, hC, fun {D I} _ mesh u v hv hc iv hi β h hβ hh hasp hsize
    {σD σN traceD traceN gD gN f free lift uh} hfree hiv hu hg => ?_⟩
  exact ((theorem_1_3 hfree hu hg).2 ⟨iv, hiv, rfl⟩).trans
    (hI mesh u v hv hc iv hi β h hβ hh hasp hsize)

namespace PoissonRectangle

/-- The reference corners in the same order as the physical rectangle vertices. -/
def refVertex (i : Fin 4) : Plane :=
  poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex i)

/-- The physical corners in cyclic order, starting at the lower-left corner. -/
noncomputable def vertex (T : PoissonRectangle) (i : Fin 4) : Plane :=
  T.linearPart (refVertex i) + T.center

/-- On all four edges the coordinate that varies runs from the smaller to the
larger endpoint. This fixes the same orientation on each side of a shared edge. -/
def edgeStart : Fin 4 → Fin 4 := ![0, 1, 3, 0]

/-- The terminal vertex of an oriented rectangle edge is the next vertex in cyclic order. -/
def edgeEnd : Fin 4 → Fin 4 := ![1, 2, 2, 3]

/-- The closed interval between the two physical endpoints of a rectangle side. -/
noncomputable def edge (T : PoissonRectangle) (e : Fin 4) : Set Plane :=
  segment ℝ (T.vertex (edgeStart e)) (T.vertex (edgeEnd e))

/-- The piecewise Q1 interpolant at a mesh vertex equals the assigned nodal value. -/
theorem interpolate_vertex (T : PoissonRectangle) (u : Plane → ℝ) (i : Fin 4) :
    T.interpolate u (T.vertex i) = u (T.vertex i) :=
  T.interpolate_apply_vertex u (quadrilateralVertexIndex i)

private theorem referenceQ1_eval_quadMap (u : Plane → ℝ) (x : Plane) :
    poissonReferenceTensor q1Axis u x = quadrilateralMap (u ∘ refVertex) (fun i => x i) := by
  let e := Equiv.ofBijective quadrilateralVertexIndex (by decide)
  simpa only [poissonReferenceTensor, Approximation.nodalInterp_apply, quadrilateralMap,
    quadrilateralShape, Function.comp_apply, refVertex, e, Equiv.ofBijective_apply] using
    (e.sum_comp (fun i => TensorLagrange.shape q1Axis i (fun j => x j) •
      u (poissonReferenceTensorNode q1Axis i))).symm

/-- The affine chart sends a reference edge parametrization to the physical one. -/
theorem affine_lineMap_image (T : PoissonRectangle) (x y : Plane) (t : ℝ) :
    T.linearPart (AffineMap.lineMap x y t) + T.center =
      AffineMap.lineMap (T.linearPart x + T.center) (T.linearPart y + T.center) t := by
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul]
  module

/-- Cartesian coordinates along the four oriented sides of the reference square. -/
theorem refEdge_coords (e : Fin 4) (t : ℝ) :
    (fun j => AffineMap.lineMap (refVertex (edgeStart e)) (refVertex (edgeEnd e)) t j) =
      ![![2 * t - 1, -1], ![1, 2 * t - 1], ![2 * t - 1, 1], ![-1, 2 * t - 1]] e := by
  funext j
  fin_cases e <;> fin_cases j <;>
    simp [refVertex, edgeStart, edgeEnd, quadrilateralVertexIndex, poissonReferenceTensorNode,
      TensorLagrange.node, q1Axis, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply]
      <;> ring

private theorem referenceQ1_edge (u : Plane → ℝ) (e : Fin 4) (t : ℝ) :
    poissonReferenceTensor q1Axis u
      (AffineMap.lineMap (refVertex (edgeStart e)) (refVertex (edgeEnd e)) t) =
      (1 - t) * u (refVertex (edgeStart e)) + t * u (refVertex (edgeEnd e)) := by
  rw [referenceQ1_eval_quadMap, refEdge_coords]
  fin_cases e
  · change quadrilateralMap (u ∘ refVertex) ![2 * t - 1, -1] =
      (1 - t) * u (refVertex 0) + t * u (refVertex 1)
    rw [quadrilateralMap_bottom]
    simp only [Function.comp_apply, smul_eq_mul]
    ring
  · change quadrilateralMap (u ∘ refVertex) ![1, 2 * t - 1] =
      (1 - t) * u (refVertex 1) + t * u (refVertex 2)
    rw [quadrilateralMap_right]
    simp only [Function.comp_apply, smul_eq_mul]
    ring
  · change quadrilateralMap (u ∘ refVertex) ![2 * t - 1, 1] =
      (1 - t) * u (refVertex 3) + t * u (refVertex 2)
    rw [quadrilateralMap_top]
    simp only [Function.comp_apply, smul_eq_mul]
    ring
  · change quadrilateralMap (u ∘ refVertex) ![-1, 2 * t - 1] =
      (1 - t) * u (refVertex 0) + t * u (refVertex 3)
    rw [quadrilateralMap_left]
    simp only [Function.comp_apply, smul_eq_mul]
    ring

/-- A physical Q₁ edge restriction is the one-dimensional affine interpolant
of the two endpoint values. -/
theorem interpolate_lineMap (T : PoissonRectangle) (u : Plane → ℝ) (e : Fin 4) (t : ℝ) :
    T.interpolate u (AffineMap.lineMap (T.vertex (edgeStart e)) (T.vertex (edgeEnd e)) t) =
      (1 - t) * u (T.vertex (edgeStart e)) + t * u (T.vertex (edgeEnd e)) := by
  rw [show AffineMap.lineMap (T.vertex (edgeStart e)) (T.vertex (edgeEnd e)) t =
    T.linearPart (AffineMap.lineMap (refVertex (edgeStart e)) (refVertex (edgeEnd e)) t) +
      T.center from (affine_lineMap_image T _ _ _).symm]
  change T.pullback (T.interpolate u) _ = _
  rw [T.pullback_interpolate]
  exact referenceQ1_edge (T.pullback u) e t

/-- Q₁ interpolants agree on a shared physical edge when their data agree at
its two endpoints. Both side indices use the increasing orientation. -/
theorem interpolate_eqOn_shared_edge {T S : PoissonRectangle} {e f : Fin 4} {u v : Plane → ℝ}
    (h₀ : T.vertex (edgeStart e) = S.vertex (edgeStart f))
    (h₁ : T.vertex (edgeEnd e) = S.vertex (edgeEnd f))
    (hu₀ : u (T.vertex (edgeStart e)) = v (S.vertex (edgeStart f)))
    (hu₁ : u (T.vertex (edgeEnd e)) = v (S.vertex (edgeEnd f))) :
    Set.EqOn (T.interpolate u) (S.interpolate v) (T.edge e) := by
  intro x hx
  rw [edge, segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  change T.interpolate u (AffineMap.lineMap _ _ t) = S.interpolate v (AffineMap.lineMap _ _ t)
  rw [T.interpolate_lineMap]
  calc
    _ = (1 - t) * v (S.vertex (edgeStart f)) + t * v (S.vertex (edgeEnd f)) := by rw [hu₀, hu₁]
    _ = _ := by rw [h₀, h₁, S.interpolate_lineMap]

private theorem mapsTo_closedCell (T : PoissonRectangle) :
    Set.MapsTo (fun x => T.linearPart x + T.center)
      (closure (poissonReferenceSquare : Set Plane)) (closure (T.cell : Set Plane)) := by
  apply Set.MapsTo.closure _ (T.linearPart.continuous.add continuous_const)
  intro x hx
  rw [← T.image_ref]
  exact Set.mem_image_of_mem _ hx

/-- A Cartesian node with reference coordinates in the closed square belongs to the
closure of its physical cell. -/
theorem mappedTensorNode_mem_closure_cell (T : PoissonRectangle) {k : ℕ}
    (axis : Fin (k + 1) → ℝ) (haxis : ∀ a, axis a ∈ Icc (-1 : ℝ) 1)
    (i : Fin 2 → Fin (k + 1)) :
    T.linearPart (poissonReferenceTensorNode axis i) + T.center ∈
      closure (T.cell : Set Plane) :=
  T.mapsTo_closedCell (referenceSquare_mem_closure (fun j => haxis (i j)))

/-- Every vertex of a cell belongs to its closure. -/
theorem vertex_mem_closure_cell (T : PoissonRectangle) (i : Fin 4) :
    T.vertex i ∈ closure (T.cell : Set Plane) := by
  apply T.mapsTo_closedCell
  apply referenceSquare_mem_closure
  intro j
  change q1Axis (quadrilateralVertexIndex i j) ∈ Icc (-1 : ℝ) 1
  generalize quadrilateralVertexIndex i j = k
  fin_cases k <;> norm_num [q1Axis]

/-- Every edge of a cell is contained in the cell closure. -/
theorem edge_subset_closure_cell (T : PoissonRectangle) (e : Fin 4) :
    T.edge e ⊆ closure (T.cell : Set Plane) := by
  intro x hx
  rw [edge, segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [show AffineMap.lineMap (T.vertex (edgeStart e)) (T.vertex (edgeEnd e)) t =
    T.linearPart (AffineMap.lineMap (refVertex (edgeStart e)) (refVertex (edgeEnd e)) t) +
      T.center from (affine_lineMap_image T _ _ _).symm]
  apply T.mapsTo_closedCell
  apply referenceSquare_mem_closure
  change ∀ j, (fun j => AffineMap.lineMap (refVertex (edgeStart e)) (refVertex (edgeEnd e)) t j) j
    ∈ Icc (-1 : ℝ) 1
  rw [refEdge_coords]
  have hlo := ht.1
  have hhi := ht.2
  intro j
  fin_cases e <;> fin_cases j <;> norm_num <;> constructor <;> linarith

end PoissonRectangle

private theorem rectangle_q1_add (T : PoissonRectangle) (u v : Plane → ℝ) (x : Plane) :
    T.interpolate (u + v) x = T.interpolate u x + T.interpolate v x :=
  T.tensorInterpolate_add q1Axis u v x

private theorem rectangle_q1_smul (T : PoissonRectangle) (a : ℝ) (u : Plane → ℝ) (x : Plane) :
    T.interpolate (a • u) x = a * T.interpolate u x :=
  T.tensorInterpolate_smul q1Axis a u x

private theorem rectangle_q1_contDiff (T : PoissonRectangle) (u : Plane → ℝ) :
    ContDiff ℝ 1 (T.interpolate u) :=
  T.tensorInterpolate_contDiff q1Axis u 1

/-- A face-to-face axis-aligned rectangular mesh with a conforming triangular refinement.
The closed cells meet only at common vertices or along a common whole side.
The refinement supplies the existing Sobolev gluing and polygon trace machinery. -/
structure PoissonRectangleQ1Mesh (D : Opens Plane) (I : Type*)
    extends PoissonRectanglePartition D I where
  triangulation : Triangulation D
  owner : triangulation.elems → I
  triangle_in_cell : ∀ t, triangulation.closedK t ⊆ closure ((cells (owner t)).cell : Set Plane)
  cell_covered : ∀ i x, x ∈ closure ((cells i).cell : Set Plane) →
    ∃ t, owner t = i ∧ x ∈ triangulation.closedK t
  meet : ∀ i j, i ≠ j → ∀ x, x ∈ closure ((cells i).cell : Set Plane) →
      x ∈ closure ((cells j).cell : Set Plane) →
    (∃ a b, x = (cells i).vertex a ∧ x = (cells j).vertex b) ∨
    (∃ e f, (cells i).vertex (PoissonRectangle.edgeStart e) =
        (cells j).vertex (PoissonRectangle.edgeStart f) ∧
      (cells i).vertex (PoissonRectangle.edgeEnd e) =
        (cells j).vertex (PoissonRectangle.edgeEnd f) ∧ x ∈ (cells i).edge e)

namespace PoissonRectangleQ1Mesh

variable {D : Opens Plane} {I : Type*} (M : PoissonRectangleQ1Mesh D I)

private theorem compatible (u : Plane → ℝ) :
    M.triangulation.Compatible (fun t => (M.cells (M.owner t)).interpolate u) := by
  intro t s x ht hs
  change (M.cells (M.owner t)).interpolate u x = (M.cells (M.owner s)).interpolate u x
  by_cases h : M.owner t = M.owner s
  · rw [h]
  rcases M.meet (M.owner t) (M.owner s) h x (M.triangle_in_cell t ht)
      (M.triangle_in_cell s hs) with ⟨a, b, ha, hb⟩ | ⟨e, f, h₀, h₁, hx⟩
  · calc
      _ = u x := by rw [ha, PoissonRectangle.interpolate_vertex]
      _ = _ := by rw [hb, PoissonRectangle.interpolate_vertex]
  · exact PoissonRectangle.interpolate_eqOn_shared_edge h₀ h₁
      (congrArg u h₀) (congrArg u h₁) hx

/-- The pointwise Q₁ interpolant assembled from the physical rectangular pieces. -/
noncomputable def glued (u : Plane → ℝ) : Plane → ℝ :=
  M.triangulation.glue (fun t => (M.cells (M.owner t)).interpolate u)

/-- On each cell, the glued interpolant agrees with that cell’s local Q1 interpolant. -/
theorem glued_on_cell (u : Plane → ℝ) (i : I) :
    Set.EqOn (M.glued u) ((M.cells i).interpolate u) (closure ((M.cells i).cell : Set Plane)) := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := M.cell_covered i x hx
  exact (M.triangulation.glue_eq_of_mem_closedK (M.compatible u) t hxt).trans
    (congrArg (fun j => (M.cells j).interpolate u x) ht)

/-- The globally glued Q1 interpolant is continuous on the closed mesh domain. -/
theorem continuousOn_glued (u : Plane → ℝ) :
    ContinuousOn (M.glued u) (closure (D : Set Plane)) :=
  M.triangulation.continuousOn_glue (M.compatible u)
    (fun t => (rectangle_q1_contDiff (M.cells (M.owner t)) u).continuous.continuousOn)

private theorem exists_q1Interp (u : Plane → ℝ) :
    ∃ w : SobolevEuclidean 2 1 2 D, fn w =ᵐ[volume.restrict (D : Set Plane)] M.glued u :=
  ((M.triangulation.memSobolev_glue (M.compatible u)
    (fun t => rectangle_q1_contDiff (M.cells (M.owner t)) u) 2).memSobolevMultiIndex
      (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex

/-- Assemble the rectangular Q₁ interpolant as an actual weak H¹ function. -/
noncomputable def q1Interp (u : Plane → ℝ) : SobolevEuclidean 2 1 2 D :=
  (M.exists_q1Interp u).choose

/-- The function representative of the Q1 interpolant agrees almost everywhere with the
glued interpolant. -/
theorem fn_q1Interp (u : Plane → ℝ) :
    fn (M.q1Interp u) =ᵐ[volume.restrict (D : Set Plane)] M.glued u :=
  (M.exists_q1Interp u).choose_spec

/-- On a cell, the Q1 interpolant representative agrees almost everywhere with its local
polynomial. -/
theorem fn_q1Interp_on_cell (u : Plane → ℝ) (i : I) :
    fn (M.q1Interp u) =ᵐ[volume.restrict ((M.cells i).cell : Set Plane)]
      (M.cells i).interpolate u := by
  have h : fn (M.q1Interp u) =ᵐ[volume.restrict ((M.cells i).cell : Set Plane)] M.glued u :=
    ae_restrict_of_ae_restrict_of_subset (M.cell_le i) (M.fn_q1Interp u)
  exact h.trans (((ae_restrict_mem (M.cells i).cell.isOpen.measurableSet)).mono
    (fun _ hx => M.glued_on_cell u i (subset_closure hx)))

/-- The rectangular nodal interpolant is linear in its input data. -/
noncomputable def q1InterpLinear : (Plane → ℝ) →ₗ[ℝ] SobolevEuclidean 2 1 2 D where
  toFun := M.q1Interp
  map_add' u v := by
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    filter_upwards [M.fn_q1Interp (u + v), M.fn_q1Interp u, M.fn_q1Interp v,
      SobolevMultiIndex.fn_add (M.q1Interp u) (M.q1Interp v),
      ae_restrict_mem D.isOpen.measurableSet] with x huv hu hv ha hx
    rw [huv, ha, Pi.add_apply, hu, hv]
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (M.triangulation.subset_iUnion_closedK hx)
    rw [M.glued_on_cell _ (M.owner t) (M.triangle_in_cell t ht),
      M.glued_on_cell u (M.owner t) (M.triangle_in_cell t ht),
      M.glued_on_cell v (M.owner t) (M.triangle_in_cell t ht), rectangle_q1_add]
  map_smul' a u := by
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    filter_upwards [M.fn_q1Interp (a • u), M.fn_q1Interp u,
      SobolevMultiIndex.fn_smul a (M.q1Interp u),
      ae_restrict_mem D.isOpen.measurableSet] with x hau hu ha hx
    change fn (M.q1Interp (a • u)) x = fn (a • M.q1Interp u) x
    rw [hau, ha, Pi.smul_apply, hu]
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (M.triangulation.subset_iUnion_closedK hx)
    rw [M.glued_on_cell _ (M.owner t) (M.triangle_in_cell t ht),
      M.glued_on_cell u (M.owner t) (M.triangle_in_cell t ht), rectangle_q1_smul, smul_eq_mul]

/-- The conforming rectangular Q₁ carrier, obtained from the common vertex data. -/
noncomputable def q1Space : Submodule ℝ (SobolevEuclidean 2 1 2 D) := M.q1InterpLinear.range

/-- The glued Q1 interpolant belongs to the conforming Q1 finite element space. -/
theorem q1Interp_mem (u : Plane → ℝ) : M.q1Interp u ∈ M.q1Space := ⟨u, rfl⟩

end PoissonRectangleQ1Mesh

namespace PoissonRectangle

/-- Assignments agreeing at every mesh vertex produce the same interpolant. -/
theorem interpolate_congr_vertices (T : PoissonRectangle) {u v : Plane → ℝ}
    (h : ∀ i, u (T.vertex i) = v (T.vertex i)) :
    T.interpolate u = T.interpolate v := by
  funext x
  change poissonReferenceTensor q1Axis (T.pullback u) (T.linearPart.symm (x - T.center)) =
    poissonReferenceTensor q1Axis (T.pullback v) (T.linearPart.symm (x - T.center))
  rw [referenceQ1_eval_quadMap, referenceQ1_eval_quadMap]
  have h' : T.pullback u ∘ refVertex = T.pullback v ∘ refVertex := funext h
  rw [h']

end PoissonRectangle

namespace PoissonRectangleQ1Mesh

variable {D : Opens Plane} {I : Type*} (M : PoissonRectangleQ1Mesh D I)

/-- Global Q₁ nodes are the physical corners, with coincident corners identified. -/
noncomputable def vertexSet : Set Plane :=
  Set.range (fun p : I × Fin 4 => (M.cells p.1).vertex p.2)

/-- The subtype of physical mesh vertices. -/
abbrev Vertex := {x : Plane // x ∈ M.vertexSet}

/-- The mesh vertex subtype is finite when the cell index type is finite. -/
@[instance_reducible] noncomputable def vertexFintype [Finite I] : Fintype M.Vertex :=
  (Set.finite_range (fun p : I × Fin 4 => (M.cells p.1).vertex p.2)).fintype

/-- The glued interpolant at a mesh vertex equals the value assigned there. -/
theorem glued_vertex (u : Plane → ℝ) (i : I) (j : Fin 4) :
    M.glued u ((M.cells i).vertex j) = u ((M.cells i).vertex j) :=
  (M.glued_on_cell u i ((M.cells i).vertex_mem_closure_cell j)).trans
    ((M.cells i).interpolate_vertex u j)

/-- Two nodal assignments equal on all vertices yield equal Q1 finite element elements. -/
theorem q1Interp_congr_vertices {u v : Plane → ℝ} (h : Set.EqOn u v M.vertexSet) :
    M.q1Interp u = M.q1Interp v := by
  have hg : M.glued u = M.glued v := by
    apply congrArg M.triangulation.glue
    funext t
    exact (M.cells (M.owner t)).interpolate_congr_vertices (fun j => h ⟨(M.owner t, j), rfl⟩)
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  exact (M.fn_q1Interp u).trans (hg.symm ▸ (M.fn_q1Interp v).symm)

open Classical in
private noncomputable def extendVertexData : (M.Vertex → ℝ) →ₗ[ℝ] (Plane → ℝ) where
  toFun a x := if hx : x ∈ M.vertexSet then a ⟨x, hx⟩ else 0
  map_add' a b := by
    classical
    funext x
    by_cases hx : x ∈ M.vertexSet <;> simp [hx]
  map_smul' a b := by
    classical
    funext x
    by_cases hx : x ∈ M.vertexSet <;> simp [hx]

private theorem extendVertexData_apply (a : M.Vertex → ℝ) (x : M.Vertex) :
    M.extendVertexData a x.val = a x := by
  classical
  simp [extendVertexData, x.property]

/-- **Section 1.3.2** of [elman2014finite], axis-aligned rectangles.
The assembled conforming Q₁ space has exactly one degree of freedom at each
physical vertex. Nodal arrays determine the Sobolev class uniquely. -/
noncomputable def q1NodalInterpolation : (M.Vertex → ℝ) ≃ₗ[ℝ] M.q1Space := by
  classical
  let L := (M.q1InterpLinear.comp M.extendVertexData).codRestrict M.q1Space
    (fun a => M.q1Interp_mem (M.extendVertexData a))
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro a b hab
    have hw : M.q1Interp (M.extendVertexData a) = M.q1Interp (M.extendVertexData b) :=
      congrArg Subtype.val hab
    have hrep : M.glued (M.extendVertexData a) =ᵐ[volume.restrict (D : Set Plane)]
        M.glued (M.extendVertexData b) :=
      (M.fn_q1Interp _).symm.trans (hw.symm ▸ M.fn_q1Interp _)
    have he := (M.continuousOn_glued (M.extendVertexData a)).eqOn_closure_of_ae_eq D.isOpen
      (M.continuousOn_glued (M.extendVertexData b)) hrep
    funext x
    obtain ⟨⟨i, j⟩, hx⟩ := x.property
    change (M.cells i).vertex j = x.val at hx
    have hmem : x.val ∈ closure (D : Set Plane) :=
      hx ▸ closure_mono (M.cell_le i) ((M.cells i).vertex_mem_closure_cell j)
    have hloc := he hmem
    rw [← hx, M.glued_vertex, M.glued_vertex, hx,
      M.extendVertexData_apply a x, M.extendVertexData_apply b x] at hloc
    exact hloc
  · rintro ⟨w, ⟨u, rfl⟩⟩
    refine ⟨fun x => u x.val, Subtype.ext ?_⟩
    apply M.q1Interp_congr_vertices
    intro x hx
    exact M.extendVertexData_apply _ ⟨x, hx⟩

/-- The nodal equivalence has a continuous representative with exactly the
prescribed values at the identified physical vertices. -/
theorem q1NodalInterpolation_hasRepresentative (a : M.Vertex → ℝ) :
    ∃ v : Plane → ℝ, ContinuousOn v (closure (D : Set Plane)) ∧
      fn (M.q1NodalInterpolation a).val =ᵐ[volume.restrict (D : Set Plane)] v ∧
      ∀ x : M.Vertex, v x.val = a x := by
  refine ⟨M.glued (M.extendVertexData a), M.continuousOn_glued _, M.fn_q1Interp _, ?_⟩
  intro x
  obtain ⟨⟨i, j⟩, hx⟩ := x.property
  change (M.cells i).vertex j = x.val at hx
  rw [← hx, M.glued_vertex, hx, M.extendVertexData_apply a x]

end PoissonRectangleQ1Mesh

namespace PoissonRectangleQ1Mesh

open EuclideanSpace

variable {D : Opens Plane} {I : Type*} (M : PoissonRectangleQ1Mesh D I)

/-- The selected whole sides used for essential data. -/
noncomputable def essentialSides (sides : Finset (I × Fin 4)) : Set Plane :=
  ⋃ e ∈ sides, (M.cells e.1).edge e.2

/-- The union of selected mesh sides is measurable. -/
theorem measurableSet_essentialSides (sides : Finset (I × Fin 4)) :
    MeasurableSet (M.essentialSides sides) :=
  MeasurableSet.biUnion sides.countable_toSet fun _ _ => measurableSet_segment _ _

/-- Two boundary data functions agree at both endpoints of every selected side. -/
def AgreeOnSideVertices (sides : Finset (I × Fin 4)) (u v : Plane → ℝ) : Prop :=
  ∀ e ∈ sides, u ((M.cells e.1).vertex (PoissonRectangle.edgeStart e.2)) =
      v ((M.cells e.1).vertex (PoissonRectangle.edgeStart e.2)) ∧
    u ((M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2)) =
      v ((M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2))

/-- The homogeneous rectangular Q₁ space for the selected essential trace. -/
noncomputable def q1TestSpace {B : BoundaryData D} (tr : B.TraceFamily)
    (sides : Finset (I × Fin 4)) : Submodule ℝ (SobolevEuclidean 2 1 2 D) :=
  M.q1Space ⊓ (poissonBoundaryTrace tr (M.essentialSides sides)).ker

/-- The actual discrete lift is the assembled interpolation of the prescribed
boundary datum. Its essential trace depends only on the selected endpoint data. -/
noncomputable def q1EssentialLift (g : Plane → ℝ) : SobolevEuclidean 2 1 2 D := M.q1Interp g

/-- Interpolants from data agreeing on selected side vertices have equal traces on those
sides. -/
theorem q1Interp_trace_eq_of_agree {B : BoundaryData D} (tr : B.TraceFamily)
    (sides : Finset (I × Fin 4)) {u v : Plane → ℝ}
    (huv : M.AgreeOnSideVertices sides u v) :
    poissonBoundaryTrace tr (M.essentialSides sides) (M.q1Interp u) =
      poissonBoundaryTrace tr (M.essentialSides sides) (M.q1Interp v) := by
  let Γ := M.essentialSides sides
  have htrace (w : Plane → ℝ) :
      (poissonBoundaryTrace tr Γ (M.q1Interp w) : Plane → ℝ) =ᵐ[B.σ.restrict Γ] M.glued w :=
    (poissonBoundaryTrace_ae_eq tr Γ (M.q1Interp w)).trans
      (ae_restrict_of_ae
        (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ (M.fn_q1Interp w) (M.continuousOn_glued w)))
  have hrepr : M.glued u =ᵐ[B.σ.restrict Γ] M.glued v := by
    filter_upwards [ae_restrict_mem (M.measurableSet_essentialSides sides)] with x hx
    obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.mp hx
    have hcell := (M.cells e.1).edge_subset_closure_cell e.2 hx
    rw [M.glued_on_cell u e.1 hcell, M.glued_on_cell v e.1 hcell]
    exact PoissonRectangle.interpolate_eqOn_shared_edge rfl rfl (huv e he).1 (huv e he).2 hx
  exact Lp.ext ((htrace u).trans (hrepr.trans (htrace v).symm))

/-- When the essential datum is already affine on each prescribed side, the
nodal lift realizes the exact essential trace. -/
theorem q1EssentialLift_trace_eq_of_affine {B : BoundaryData D} (tr : B.TraceFamily)
    (sides : Finset (I × Fin 4)) (g : Plane → ℝ)
    {gD : Lp ℝ 2 (B.σ.restrict (M.essentialSides sides))}
    (hdata : (gD : Plane → ℝ) =ᵐ[B.σ.restrict (M.essentialSides sides)] g)
    (haffine : ∀ e ∈ sides, ∀ t ∈ Icc (0 : ℝ) 1,
      let a := (M.cells e.1).vertex (PoissonRectangle.edgeStart e.2)
      let b := (M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2)
      g (AffineMap.lineMap a b t) = (1 - t) * g a + t * g b) :
    poissonBoundaryTrace tr (M.essentialSides sides) (M.q1EssentialLift g) = gD := by
  let Γ := M.essentialSides sides
  have htrace : (poissonBoundaryTrace tr Γ (M.q1Interp g) : Plane → ℝ)
      =ᵐ[B.σ.restrict Γ] M.glued g :=
    (poissonBoundaryTrace_ae_eq tr Γ (M.q1Interp g)).trans
      (ae_restrict_of_ae
        (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ (M.fn_q1Interp g) (M.continuousOn_glued g)))
  have hrep : M.glued g =ᵐ[B.σ.restrict Γ] g := by
    filter_upwards [ae_restrict_mem (M.measurableSet_essentialSides sides)] with x hx
    obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.mp hx
    rw [M.glued_on_cell g e.1 ((M.cells e.1).edge_subset_closure_cell e.2 hx)]
    rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [(M.cells e.1).interpolate_lineMap]
    exact (haffine e he t ht).symm
  exact Lp.ext ((htrace.trans hrep).trans hdata.symm)

/-- Prescribing the vertex data gives an admissible assembled interpolant for the
affine discrete essential space. -/
theorem q1Interp_mem_trial {B : BoundaryData D} (tr : B.TraceFamily)
    (sides : Finset (I × Fin 4)) {u g : Plane → ℝ}
    (h : M.AgreeOnSideVertices sides u g) :
    M.q1Interp u ∈ poissonDiscreteSpaces (M.q1TestSpace tr sides) (M.q1EssentialLift g) := by
  refine ⟨M.q1Space.sub_mem (M.q1Interp_mem u) (M.q1Interp_mem g), ?_⟩
  change poissonBoundaryTrace tr (M.essentialSides sides) (M.q1Interp u - M.q1Interp g) = 0
  rw [map_sub, M.q1Interp_trace_eq_of_agree tr sides h, sub_self]

/-- Each selected side is a genuine polygon boundary edge of the triangular
refinement. The condition allows either orientation of the triangle edge. -/
def AreBoundarySides (sides : Finset (I × Fin 4)) : Prop :=
  ∀ e ∈ sides, ∃ (t : M.triangulation.elems) (a : Fin 3),
    M.triangulation.IsBoundaryEdge t a ∧
    (M.cells e.1).edge e.2 = segment ℝ (t.val a) (t.val (a + 1))

/-- The physical traces of continuous representatives agree over each selected whole side. -/
theorem eqOn_essentialSides_of_trace (hI : M.triangulation.InteriorEdgesSubset)
    (sides : Finset (I × Fin 4)) (hside : M.AreBoundarySides sides)
    (u : SobolevEuclidean 2 1 2 D) {v g : Plane → ℝ}
    (hv : fn u =ᵐ[volume.restrict (D : Set Plane)] v)
    (hcv : ContinuousOn v (closure (D : Set Plane)))
    (hcg : ContinuousOn g (M.essentialSides sides))
    (ht : (poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides sides) u :
      Plane → ℝ) =ᵐ[M.triangulation.boundaryMeasure.restrict (M.essentialSides sides)] g) :
    EqOn v g (M.essentialSides sides) := by
  let Γ := M.essentialSides sides
  let tr := M.triangulation.traceFamily hI
  have htrace : (poissonBoundaryTrace tr Γ u : Plane → ℝ)
      =ᵐ[M.triangulation.boundaryMeasure.restrict Γ] v :=
    (poissonBoundaryTrace_ae_eq tr Γ u).trans
      (ae_restrict_of_ae (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top u v hv hcv))
  have heq := htrace.symm.trans ht
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
  obtain ⟨t, a, hb, hseg⟩ := hside e he
  have hsub : segment ℝ (t.val a) (t.val (a + 1)) ⊆ Γ := by
    rw [← hseg]
    exact subset_iUnion₂_of_subset _ he subset_rfl
  have hμ : EuclideanSpace.edgeMeasure (t.val a) (t.val (a + 1)) ≤
      M.triangulation.boundaryMeasure.restrict Γ := calc
    _ = (EuclideanSpace.edgeMeasure (t.val a) (t.val (a + 1))).restrict Γ :=
      (Measure.restrict_eq_self_of_ae_mem ((EuclideanSpace.ae_mem_segment _ _).mono hsub)).symm
    _ ≤ _ := Measure.restrict_mono subset_rfl (M.triangulation.edgeMeasure_le_boundaryMeasure hb)
  have hne : t.val a ≠ t.val (a + 1) :=
    (poissonTriangleSimplex M.triangulation t).independent.injective.ne (by fin_cases a <;> decide)
  have hcl := (M.triangulation.segment_subset_closedK t a (a + 1)).trans
    (M.triangulation.closedK_subset_closure t)
  exact EuclideanSpace.eqOn_segment_of_ae_eq hne (hcv.mono hcl) (hcg.mono hsub)
    (ae_mono hμ heq) (hseg ▸ hxe)

/-- Equality of continuous boundary traces on the selected physical sides
implies equality of their endpoint values. -/
theorem agreeOnSideVertices_of_trace (hI : M.triangulation.InteriorEdgesSubset)
    (sides : Finset (I × Fin 4)) (hside : M.AreBoundarySides sides)
    (u : SobolevEuclidean 2 1 2 D) {v g : Plane → ℝ}
    (hv : fn u =ᵐ[volume.restrict (D : Set Plane)] v)
    (hcv : ContinuousOn v (closure (D : Set Plane)))
    (hcg : ContinuousOn g (M.essentialSides sides))
    (ht : (poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides sides) u :
      Plane → ℝ) =ᵐ[M.triangulation.boundaryMeasure.restrict (M.essentialSides sides)] g) :
    M.AgreeOnSideVertices sides v g := by
  have h := M.eqOn_essentialSides_of_trace hI sides hside u hv hcv hcg ht
  intro e he
  refine ⟨h (mem_iUnion₂.mpr ⟨e, he, left_mem_segment ℝ _ _⟩), ?_⟩
  exact h (mem_iUnion₂.mpr ⟨e, he, right_mem_segment ℝ _ _⟩)

end PoissonRectangleQ1Mesh

namespace PoissonRectangleQ1Mesh

/-- The length of the longest physical edge of a nonempty rectangular mesh. -/
noncomputable def meshSize {D : Opens Plane} {I : Type*} [Fintype I] [Nonempty I]
    (M : PoissonRectangleQ1Mesh D I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => (M.cells i).size)

/-- The diameter of each cell is bounded by the mesh size. -/
theorem size_le_meshSize {D : Opens Plane} {I : Type*} [Fintype I] [Nonempty I]
    (M : PoissonRectangleQ1Mesh D I) (i : I) : (M.cells i).size ≤ M.meshSize :=
  Finset.le_sup' (fun j => (M.cells j).size) (Finset.mem_univ i)

end PoissonRectangleQ1Mesh

/-- **Theorem 1.19** of [elman2014finite] for the assembled edge-to-edge Q₁
space. The prescribed continuous boundary data give the discrete vertex lift.
The mesh refinement and its boundary-edge identification supply the physical
Sobolev trace. -/
theorem theorem_1_19 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D I) (hI : M.triangulation.InteriorEdgesSubset)
      (sides : Finset (I × Fin 4)), M.AreBoundarySides sides →
      IsSobolevExtensionDomainAll 2 D →
      ∀ (u : SobolevEuclidean 2 2 2 D) (g : Plane → ℝ),
      ContinuousOn g (M.essentialSides sides) →
      ∀ β : ℝ, 0 ≤ β → (∀ i, (M.cells i).aspect ≤ β) →
      ∀ {σN : Measure Plane} (traceN : SobolevEuclidean 2 1 2 D →L[ℝ] Lp ℝ 2 σN)
        {gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides sides))}
        {gN : Lp ℝ 2 σN} {f : Lp ℝ 2 (volume.restrict (D : Set Plane))}
        {uh : SobolevEuclidean 2 1 2 D},
      (gD : Plane → ℝ) =ᵐ[M.triangulation.boundaryMeasure.restrict (M.essentialSides sides)] g →
      isWeakPoissonSolution D
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides sides))
        traceN gD gN f (poissonH2ToH1 u) →
      isPoissonGalerkinSolution (M.q1TestSpace (M.triangulation.traceFamily hI) sides)
        (M.q1EssentialLift g) (poissonLoad traceN f gN) uh →
      gradNorm (poissonH2ToH1 u - uh) ≤ C * β * M.meshSize * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hrate⟩ := theorem_1_19_of_admissible_interpolant
  refine ⟨C, hC, fun {D I} _ _ M hI sides hs hExt u g hcg β hβ ha
    {σN} traceN {gD gN f uh} hdata hweak hdisc => ?_⟩
  obtain ⟨v, hv, hcv⟩ := exists_poissonH2_continuous_representative hExt
    M.triangulation.isBounded u
  let tr := M.triangulation.traceFamily hI
  have hsize : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  have htrace : poissonBoundaryTrace tr (M.essentialSides sides) (poissonH2ToH1 u) = gD :=
    (mem_poissonEssentialTraceSpaces D).mp hweak.1
  have hagree := M.agreeOnSideVertices_of_trace hI sides hs (poissonH2ToH1 u) hv hcv hcg
    (htrace.symm ▸ hdata)
  exact hrate M.toPoissonRectanglePartition u v hv hcv (M.q1Interp v)
    (M.fn_q1Interp_on_cell v) β M.meshSize hβ hsize ha M.size_le_meshSize inf_le_right
    (M.q1Interp_mem_trial tr sides hagree) hweak hdisc

end RectangularEstimates

end ElmanSilvesterWathen.Chapter01
