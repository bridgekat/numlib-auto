/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ParallelogramResidualWeights
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesParallelogramSides
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesResidualStability
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder

/-! # Weighted mixed residual reliability on affine parallelograms -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonConvexQuadrilateralMesh Ω I)
  (F : NavierStokesParallelogramSidePairing M)
  (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)

local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)
local notation "λ[" i "," a "]" => poissonParallelogramSideMeasure M (i, a)
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω

variable {B : BoundaryData Ω} {BT : ∀ i, BoundaryData (quadrilateralOpenCell (M.vertex i))}
  (tg : B.TraceFamily) (t : ∀ i, (BT i).TraceFamily)
  (hσ : B.σ = ∑ e ∈ F.exterior, poissonParallelogramSideMeasure M e)
  (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))
  (D : M.EssentialBoundarySides)

local notation "T₀" => stokesBoundaryTrace Ω tg D.carrier
local notation "U₀" => homogeneousVelocitySpace Ω T₀
local notation "ℓ[" f "," n "]" => navierStokesLoad Ω f + navierStokesParallelogramNaturalLoad tg n

/-- The exact traction defect as an element of physical side-arclength L². -/
def navierStokesParallelogramTractionResidual (ν : ℝ)
    (n : Fin 2 → Lp ℝ 2 B.σ) (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (k : Fin 2) (i : I) (a : Fin 4) : Lp ℝ 2 λ[i,a] := by
  let s := navierStokesParallelogramSideResidual M F t D ν n w p k (i, a)
  have hs : MemLp s 2 λ[i,a] :=
    @navierStokesParallelogramSideResidual_memLp Ω I M F hpar B BT t hσ hσT D ν n w p k (i, a)
  exact hs.toLp s

/-- The explicit physical estimator including convection, traction and
cell divergence. Interior sides contribute two half-jump incidences. -/
def navierStokesParallelogramExplicitEstimatorSq (ν : ℝ) (f : Fin 2 → P)
    (n : Fin 2 → Lp ℝ 2 B.σ) (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]]) : ℝ :=
  (∑ k : Fin 2, poissonParallelogramWeightedResidualSq M
    (fun i => (navierStokesParallelogramCellResiduals M hpar ν f w p i).1 k)
    (navierStokesParallelogramTractionResidual M F hpar t hσ hσT D ν n w p k)) +
    ∑ i, ‖(navierStokesParallelogramCellResiduals M hpar ν f w p i).2‖ ^ 2

private theorem cellL2_norm_sq_sum (z : P) :
    (∑ i, ‖stokesParallelogramRestrictPressure M i z‖ ^ 2) = ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul,
    (stokesQuadrilateralPartition M).integral_mul_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
  have h := Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) z
  exact integral_congr_ae ((h.mul h).mono fun _ hh => hh)

omit [Fintype I] in
private theorem cell_divergence (ν : ℝ) (f : Fin 2 → P) (uh : U)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (hw : ∀ i, stokesParallelogramRestrictVelocity M i uh = stokesVelocityOfH2 K[i] (w i)) (i : I) :
    (navierStokesParallelogramCellResiduals M hpar ν f w p i).2 =
      stokesParallelogramRestrictPressure M i (stokesDivergence Ω uh) := by
  change stokesDivergence K[i] (stokesVelocityOfH2 K[i] (w i)) = _
  rw [← hw, stokesParallelogramRestrictPressure_divergence]

omit [Fintype I] in
private theorem vector_trace_zero_iff (v : U) :
    T₀ v = 0 ↔ ∀ k, poissonBoundaryTrace tg D.carrier (v k) = 0 := by
  constructor
  · intro h k
    exact congrArg (fun a : StokesBoundaryValues (B.σ.restrict D.carrier) => a k) h
  · intro h
    exact PiLp.ext (fun k => h k)

set_option maxHeartbeats 6000000 in
-- The two momentum components use dependent arclength and cell volume spaces.
private theorem parallelogramMomentum_eq_dual (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (A : NavierStokesL4Embedding Ω) (Q : Submodule ℝ P) (ν : ℝ) (f : Fin 2 → P)
    (n : Fin 2 → Lp ℝ 2 B.σ) (uh : U) (ph : P)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (hw : ∀ i, stokesParallelogramRestrictVelocity M i uh = stokesVelocityOfH2 K[i] (w i))
    (hp : ∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (p i) 0) (v : U₀) :
    (navierStokesGaugeResidual A T₀ Q ν ℓ[f,n] uh ph).1 v =
      ∑ k : Fin 2, poissonParallelogramVolumeSideDual M t hσT
        (fun i => (navierStokesParallelogramCellResiduals M hpar ν f w p i).1 k)
        (navierStokesParallelogramTractionResidual M F hpar t hσ hσT D ν n w p k) ((v : U) k) := by
  have hwk := navierStokesParallelogramLocalizedResidual_eq_weak M hpar A ν f
    (navierStokesParallelogramNaturalLoad tg n) t uh v ph 0 w p hw hp
  have hS := @navierStokesParallelogramLocalizedResidual_eq_sides Ω I M F hpar B BT tg t _
    hd hσ hσT D ν f n w p v 0 v.property
  have h := hwk.trans hS
  have hq : stokesPressureForm Ω (0 : P) uh = 0 := by rw [map_zero, zero_apply]
  rw [hq, add_zero] at h
  change ℓ[f,n] v - navierStokesConvection Ω A uh uh v -
    ν * stokesVelocityForm Ω uh v + stokesPressureForm Ω ph v = _
  suffices hs : navierStokesParallelogramSideAssembly M F hpar t D ν f n w p (v : U) 0 =
      ∑ k : Fin 2, poissonParallelogramVolumeSideDual M t hσT
        (fun i => (navierStokesParallelogramCellResiduals M hpar ν f w p i).1 k)
        (navierStokesParallelogramTractionResidual M F hpar t hσ hσT D ν n w p k) ((v : U) k) by
    refine (Eq.trans ?_ (h.trans hs))
    abel
  have hz (i : I) : stokesParallelogramRestrictPressure M i (0 : P) = 0 := map_zero _
  unfold navierStokesParallelogramSideAssembly
  simp only [hz, inner_zero_right, add_zero, poissonParallelogramVolumeSideDual_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Elliptic.load_apply_inner]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [L2.inner_eq_integral_mul]
  exact integral_congr_ae
    (((@navierStokesParallelogramSideResidual_memLp Ω I M F hpar B BT t hσ hσT D
      ν n w p k (i, a)).coeFn_toLp).symm.mul
      (poissonParallelogramCellSideTraceL_ae_eq M t hσT i a _).symm)

set_option maxHeartbeats 6000000 in
-- Orthogonality uses the physical assembled mixed-boundary Q₁ test space.
/-- The weighted physical data control the gauged weak dual norm under
the simultaneous volume and side Q₁ approximation property. -/
theorem navierStokesParallelogramGaugeResidual_le_estimator
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {C : ℝ} (hC : 0 ≤ C) (happrox : PoissonParallelogramQ1WeightedApproximation M t hσT tg D C)
    (A : NavierStokesL4Embedding Ω) (Q : Submodule ℝ P) (ν : ℝ) (f : Fin 2 → P)
    (n : Fin 2 → Lp ℝ 2 B.σ) (uh : U) (ph : P)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (hw : ∀ i, stokesParallelogramRestrictVelocity M i uh = stokesVelocityOfH2 K[i] (w i))
    (hp : ∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (p i) 0)
    (horth : ∀ v : U₀, (∀ k, (v : U) k ∈ M.q1EssentialTestSpace D) →
      (navierStokesGaugeResidual A T₀ Q ν ℓ[f,n] uh ph).1 v = 0) :
    ‖navierStokesGaugeResidual A T₀ Q ν ℓ[f,n] uh ph‖ ≤
      max (2 * C) 1 * Real.sqrt (navierStokesParallelogramExplicitEstimatorSq M F hpar t hσ hσT D
        ν f n w p) := by
  let res := navierStokesGaugeResidual A T₀ Q ν ℓ[f,n] uh ph
  let r (k : Fin 2) (i : I) := (navierStokesParallelogramCellResiduals M hpar ν f w p i).1 k
  let s := navierStokesParallelogramTractionResidual M F hpar t hσ hσT D ν n w p
  let d (k : Fin 2) := poissonParallelogramWeightedResidualSq M (r k) (s k)
  let η := Real.sqrt (navierStokesParallelogramExplicitEstimatorSq M F hpar t hσ hσT D ν f n w p)
  have hn (k : Fin 2) : 0 ≤ d k := poissonParallelogramWeightedResidualSq_nonneg M _ _
  have hsum : 0 ≤ ∑ k, d k := Finset.sum_nonneg fun k _ => hn k
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hηi (k : Fin 2) : Real.sqrt (d k) ≤ η := Real.sqrt_le_sqrt
    ((Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)))
  have hdiv : ‖stokesDivergence Ω uh‖ ≤ η := by
    rw [← Real.sqrt_sq (norm_nonneg (stokesDivergence Ω uh)), ← cellL2_norm_sq_sum M]
    apply Real.sqrt_le_sqrt
    simp only [← cell_divergence M hpar ν f uh w p hw]
    exact le_add_of_nonneg_left hsum
  have horth₁ (k : Fin 2) (z : M.q1EssentialTestSpace D) :
      poissonParallelogramVolumeSideDual M t hσT (r k) (s k) z = 0 := by
    let v : U := PiLp.single 2 k (z : H[1,Ω])
    have hmem (j : Fin 2) : v j ∈ M.q1EssentialTestSpace D := by
      by_cases hj : j = k
      · subst j
        simpa only [v, PiLp.single_eq_same] using z.property
      · rw [show v j = 0 from PiLp.single_eq_of_ne 2 hj _]
        exact Submodule.zero_mem _
    have hv : T₀ v = 0 := (vector_trace_zero_iff M tg D v).2
      fun j => (M.q1EssentialTestSpace_le_traceKer tg D) (hmem j)
    let v₀ : U₀ := ⟨v, hv⟩
    have hh := parallelogramMomentum_eq_dual M F hpar tg t hσ hσT D hd A Q ν f n uh ph w p hw hp v₀
    rw [horth v₀ hmem, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)] at hh
    · simpa only [v₀, v, PiLp.single_eq_same] using hh.symm
    · intro j _ hj
      change poissonParallelogramVolumeSideDual M t hσT (r j) (s j) (v j) = 0
      rw [show v j = 0 from PiLp.single_eq_of_ne 2 hj _, map_zero]
  have hmomentum : ‖res.1‖ ≤ (2 * C) * η := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [Real.norm_eq_abs, parallelogramMomentum_eq_dual M F hpar tg t hσ hσT D hd A Q ν f n
      uh ph w p hw hp v]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k : Fin 2, C * ‖v‖ * η := by
        refine Finset.sum_le_sum fun k _ => ?_
        have ht := poissonParallelogramVolumeSideDual_bound M t hσT hpar tg D hC happrox
          (r k) (s k) (horth₁ k) ((v : U) k) ((vector_trace_zero_iff M tg D v).1 v.property k)
        exact ht.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left ((gradNorm_le_norm _).trans (PiLp.norm_apply_le (v : U) k)) hC)
          (hηi k) (Real.sqrt_nonneg _) (by positivity))
      _ = (2 * C) * η * ‖v‖ := by rw [Fin.sum_univ_two]; ring
  have hpressure : ‖res.2‖ ≤ η := by
    refine ContinuousLinearMap.opNorm_le_bound _ hη fun q => ?_
    change ‖-stokesPressureForm Ω (q : P) uh‖ ≤ η * ‖q‖
    rw [norm_neg, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (q : P) (stokesDivergence Ω uh)).trans
      ((mul_le_mul_of_nonneg_left hdiv (norm_nonneg (q : P))).trans_eq (mul_comm _ _))
  rw [Prod.norm_def]
  exact max_le
    (hmomentum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη))
    (hpressure.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right (2 * C) 1) hη))

set_option maxHeartbeats 6500000 in
-- The Newton absorption radius retains the original essential trace and pressure gauge.
/-- The explicit physical weighted estimate near an invertible weak solution.
The pressure difference belongs to the chosen gauge and the comparison velocity
shares the essential trace and lies in the local velocity radius. -/
theorem navierStokes_parallelogram_weighted_of_nonsingular
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {C : ℝ} (hC : 0 ≤ C) (happrox : PoissonParallelogramQ1WeightedApproximation M t hσT tg D C)
    (A : NavierStokesL4Embedding Ω) (Q : Submodule ℝ P) (ν : ℝ) (f : Fin 2 → P)
    (n : Fin 2 → Lp ℝ 2 B.σ)
    {g : StokesBoundaryValues (B.σ.restrict D.carrier)} {u : U} {p : P}
    (hu : IsWeakNavierStokesForLoad Ω A T₀ g ν ℓ[f,n] u p)
    (hJ : (navierStokesWeakJacobian Ω A T₀ Q ν u).IsInvertible) :
    ∃ δ > 0, ∀ (uh : U) (ph : P), T₀ uh = g → p - ph ∈ Q → ‖u - uh‖ ≤ δ →
      ∀ (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]),
      (∀ i, stokesParallelogramRestrictVelocity M i uh = stokesVelocityOfH2 K[i] (w i)) →
      (∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (r i) 0) →
      (∀ v : U₀, (∀ k, (v : U) k ∈ M.q1EssentialTestSpace D) →
        (navierStokesGaugeResidual A T₀ Q ν ℓ[f,n] uh ph).1 v = 0) →
      stokesVelocityGradientNorm (u - uh) + ‖p - ph‖ ≤
        4 * ‖(navierStokesWeakJacobian Ω A T₀ Q ν u).inverse‖ * max (2 * C) 1 *
          Real.sqrt (navierStokesParallelogramExplicitEstimatorSq M F hpar t hσ hσT D
            ν f n w r) := by
  let J := ‖(navierStokesWeakJacobian Ω A T₀ Q ν u).inverse‖
  obtain ⟨δ, hδ, hlocal⟩ := navierStokesGaugeResidual_controls_error_of_nonsingular A T₀ Q hu hJ
  refine ⟨δ, hδ, ?_⟩
  intro uh ph htrace hp hclose w r hw hr horth
  let e : U₀ := ⟨u - uh, by
    change T₀ (u - uh) = 0
    have ht : T₀ u = g := hu.1
    rw [map_sub, ht, htrace, sub_self]⟩
  let x : U₀ × Q := (e, ⟨p - ph, hp⟩)
  have hx := hlocal x hclose
  have h₁ : u - (x.1 : U) = uh := sub_sub_cancel _ _
  have h₂ : p - (x.2 : P) = ph := sub_sub_cancel _ _
  rw [h₁, h₂] at hx
  have hres := navierStokesParallelogramGaugeResidual_le_estimator M F hpar tg t hσ hσT D hd
    hC happrox A Q ν f n uh ph w r hw hr horth
  let η := Real.sqrt (navierStokesParallelogramExplicitEstimatorSq M F hpar t hσ hσT D ν f n w r)
  calc
    _ ≤ ‖x‖ + ‖x‖ :=
      add_le_add ((stokesVelocityGradientNorm_le _).trans (norm_fst_le x)) (norm_snd_le x)
    _ ≤ 2 * J * ‖navierStokesGaugeResidual A T₀ Q ν ℓ[f,n] uh ph‖ +
        2 * J * ‖navierStokesGaugeResidual A T₀ Q ν ℓ[f,n] uh ph‖ := add_le_add hx hx
    _ ≤ 2 * J * (max (2 * C) 1 * η) + 2 * J * (max (2 * C) 1 * η) :=
      add_le_add (mul_le_mul_of_nonneg_left hres (by positivity))
        (mul_le_mul_of_nonneg_left hres (by positivity))
    _ = _ := by ring

set_option maxHeartbeats 5200000 in
-- The polynomial reconstruction fixes the physical cellwise fields in the weighted indicator.
/-- The physical mixed-boundary weighted estimate for mapped conforming Q₁
velocity and piecewise constant pressure. The natural load is prescribed on
the frontier minus the selected essential sides. The discrete momentum
equation is imposed on the homogeneous-essential mapped Q₁ tests. -/
theorem navierStokes_mixed_parallelogram_q1pzero_weighted_of_nonsingular
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {C : ℝ} (hC : 0 ≤ C) (happrox : PoissonParallelogramQ1WeightedApproximation M t hσT tg D C)
    (A : NavierStokesL4Embedding Ω) (Q : Submodule ℝ P) (ν : ℝ) (f : Fin 2 → P)
    (gN : StokesBoundaryValues (B.σ.restrict (frontier (Ω : Set V) \ D.carrier)))
    {gD : StokesBoundaryValues (B.σ.restrict D.carrier)} {u : U} {p : P}
    (hu : IsWeakNavierStokesForLoad Ω A T₀ gD ν
      (navierStokesLoad Ω f +
        stokesWeakLoad Ω (stokesBoundaryTrace Ω tg (frontier (Ω : Set V) \ D.carrier)) gN) u p)
    (hJ : (navierStokesWeakJacobian Ω A T₀ Q ν u).IsInvertible) :
    let Γ := frontier (Ω : Set V) \ D.carrier
    let n := navierStokesParallelogramExtendTraction Γ
      (measurableSet_frontier.diff D.measurableSet_carrier) gN
    ∃ δ > 0, ∀ (uh : U) (ph : P) (c : I → ℝ),
      T₀ uh = gD → p - ph ∈ Q → ‖u - uh‖ ≤ δ →
      (∀ k, uh k ∈ LinearMap.range M.q1SobolevInterpolate) →
      (∀ i, (ph : V → ℝ) =ᵐ[μ[K[i]]] fun _ => c i) →
      (∀ v : U, (∀ k, v k ∈ M.q1EssentialTestSpace D) →
        ν * stokesVelocityForm Ω uh v + navierStokesConvection Ω A uh uh v -
          stokesPressureForm Ω ph v =
        (navierStokesLoad Ω f + stokesWeakLoad Ω (stokesBoundaryTrace Ω tg Γ) gN) v) →
      ∃ (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]),
        (∀ i, stokesParallelogramRestrictVelocity M i uh = stokesVelocityOfH2 K[i] (w i)) ∧
        (∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (r i) 0) ∧
        stokesVelocityGradientNorm (u - uh) + ‖p - ph‖ ≤
          4 * ‖(navierStokesWeakJacobian Ω A T₀ Q ν u).inverse‖ * max (2 * C) 1 *
            Real.sqrt (navierStokesParallelogramExplicitEstimatorSq M F hpar t hσ hσT D
              ν f n w r) := by
  intro Γ n
  have hload : navierStokesParallelogramNaturalLoad tg n =
      stokesWeakLoad Ω (stokesBoundaryTrace Ω tg Γ) gN :=
    navierStokesParallelogramNaturalLoad_extend tg Γ _ gN
  have hu' : IsWeakNavierStokesForLoad Ω A T₀ gD ν ℓ[f,n] u p := by rwa [hload]
  obtain ⟨δ, hδ, hlocal⟩ := navierStokes_parallelogram_weighted_of_nonsingular
    M F hpar tg t hσ hσT D hd hC happrox A Q ν f n hu' hJ
  refine ⟨δ, hδ, ?_⟩
  intro uh ph c ht hp hnear hQ1 hP0 hmom
  obtain ⟨w, r, hw, hr, _⟩ := exists_stokesParallelogramQ1PZeroCellData M hpar uh ph c hQ1 hP0
  refine ⟨w, r, hw, hr, hlocal uh ph ht hp hnear w r hw hr ?_⟩
  intro v hv
  change ℓ[f,n] v - navierStokesConvection Ω A uh uh v -
    ν * stokesVelocityForm Ω uh v + stokesPressureForm Ω ph v = 0
  rw [hload]
  linarith only [hmom v hv]

end
end ElmanSilvesterWathen.Chapter08
