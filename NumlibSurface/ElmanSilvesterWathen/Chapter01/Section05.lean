/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section03
import Numlib.Analysis.Sobolev.Poincare
import Numlib.Analysis.Sobolev.Boundary.ContDiffDomain
import Numlib.Analysis.Sobolev.Boundary.PolygonTrace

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
* Definitions 1.8 and 1.9 record the $H^2$ norm and homogeneous $H^2$ regularity.

## Deviations from the source

* **Lemma 1.2 and Proposition 1.6** (correction). In the mixed case the constant depends
  on the domain and the essential boundary part. The enclosing-square bound applies
  in the full Dirichlet estimate for an axis-aligned square.
* **Definition 1.9** (reading). The regularity bound uses the homogeneous boundary
  problem because its right-hand side depends only on the interior source.

## Not formalized

* Trace and compact inclusion for general bounded Lipschitz domains, the obstruction
  to an $L^2$-bounded trace, interpolation rates, and a posteriori estimates are pending.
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

end ElmanSilvesterWathen.Chapter01
