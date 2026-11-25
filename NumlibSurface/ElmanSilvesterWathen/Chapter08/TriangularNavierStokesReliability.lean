/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleResidualDual
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedSmallDataEstimator

/-! # Weighted weak residual reliability on fitted triangular enclosures -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 Chapter06 EuclideanSpace MeasureTheory Set SobolevMultiIndex
open TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {D : Opens V} (M : Triangulation D)

local notation "U" => StokesVelocity D
local notation "P" => StokesPressure D
local notation "K°[" K "]" => M.Kopens K
local notation "σ[" K "," a "]" => poissonTriangleIncidenceMeasure M K a

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-- The physical momentum and divergence residuals on one open triangle. -/
def navierStokesTriangleResiduals (ν : ℝ) (f : Fin 2 → P)
    (w : ∀ K : M.elems, Fin 2 → H[2,K°[K]]) (p : ∀ K : M.elems, H[1,K°[K]]) (K : M.elems) :
    (Fin 2 → StokesPressure K°[K]) × StokesPressure K°[K] :=
  navierStokesCellResiduals (NavierStokesL4Embedding.ofExtensionTwo
    (isSobolevExtensionDomainAll_openTriangleOpens (K.1 0) (K.1 1) (K.1 2) (M.li K) 2))
    ν (fun i => navierStokesCellL2 M K (f i)) (w K) (p K)

private theorem tractionJump_memLp (ν : ℝ)
    (w : ∀ K : M.elems, Fin 2 → H[2,K°[K]]) (p : ∀ K : M.elems, H[1,K°[K]])
    (K : M.elems) (a : Fin 3) (i : Fin 2) :
    MemLp (navierStokesTractionJump M ν w p K a i) 2 σ[K,a] := by
  classical
  by_cases hb : M.IsBoundaryEdge K a
  · have hz : navierStokesTractionJump M ν w p K a i = 0 := by
      funext x
      simp only [navierStokesTractionJump, dite_eq_left hb, Pi.zero_apply]
    rw [hz]
    exact MemLp.zero
  · let t (L : M.elems) := navierStokesOutwardTraction (M.elemTraceFamily L) ν (w L) (p L) i
    have hL (L : M.elems) (b : Fin 3) : MemLp (t L : V → ℝ) 2 σ[L,b] :=
      (Lp.memLp (t L)).mono_measure (edgeMeasure_le_triangleBoundaryMeasure L.1 b)
    obtain ⟨L, b, hp⟩ := (Triangulation.not_isBoundaryEdge_iff_exists_partner K a).mp hb
    have he := (Triangulation.partner_unique hp (M.isPartner_partner K a hb)).1
    have hmeasure : σ[L,b] = σ[K,a] := hp.edgeMeasure_eq
    have hpart : MemLp (t L : V → ℝ) 2 σ[K,a] := by
      rw [← hmeasure]
      exact hL L b
    have hhalf : MemLp (fun x => (2 : ℝ)⁻¹ * (t K x + t L x)) 2 σ[K,a] :=
      ((hL K a).add hpart).const_mul ((2 : ℝ)⁻¹)
    refine MemLp.ae_eq (Filter.Eventually.of_forall fun x => ?_) hhalf
    simp only [navierStokesTractionJump, dite_eq_right hb, he, t, div_eq_inv_mul]
    rfl

/-- The outward traction half jump in the actual arclength $L^2$ space. -/
def navierStokesTriangleTractionResidual (ν : ℝ)
    (w : ∀ K : M.elems, Fin 2 → H[2,K°[K]]) (p : ∀ K : M.elems, H[1,K°[K]])
    (K : M.elems) (a : Fin 3) (i : Fin 2) : Lp ℝ 2 σ[K,a] :=
  (tractionJump_memLp M ν w p K a i).toLp _

/-- The squared weighted residual uses the longest cell edge for momentum,
arclength edge lengths for traction, and no weight on cell divergence.
Each interior edge contributes its two half-jump incidences. -/
def navierStokesTriangularExplicitEstimatorSq (ν : ℝ) (f : Fin 2 → P)
    (w : ∀ K : M.elems, Fin 2 → H[2,K°[K]]) (p : ∀ K : M.elems, H[1,K°[K]]) : ℝ :=
  (∑ i, poissonTriangleVolumeEdgeWeightedSq M
    (fun K => (navierStokesTriangleResiduals M ν f w p K).1 i)
    (fun K a => navierStokesTriangleTractionResidual M ν w p K a i)) +
  ∑ K, ‖(navierStokesTriangleResiduals M ν f w p K).2‖ ^ 2

private theorem cellL2_norm_sq_sum (z : P) :
    (∑ K, ‖navierStokesCellL2 M K z‖ ^ 2) = ‖z‖ ^ 2 := by
  have hz : IntegrableOn (fun x : V => z x * z x) (D : Set V) :=
    (Lp.memLp z).integrable_mul (Lp.memLp z)
  rw [← real_inner_self_eq_norm_sq z, L2.inner_eq_integral_mul, M.setIntegral_eq_sum_K hz]
  apply Finset.sum_congr rfl
  intro K _
  rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
  apply integral_congr_ae
  have he : (navierStokesCellL2 M K z : V → ℝ) =ᵐ[volume.restrict (M.K K)] z :=
    Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.K_subset K) le_rfl) z
  exact he.mul he

set_option maxHeartbeats 2200000 in
-- Weak divergence commutes with restriction of the two physical velocity components.
/-- The cell divergence residual is the restriction of the global weak divergence. -/
theorem navierStokesTriangleResiduals_divergence (ν : ℝ) (f : Fin 2 → P) (uh : U)
    (w : ∀ K : M.elems, Fin 2 → H[2,K°[K]]) (p : ∀ K : M.elems, H[1,K°[K]])
    (hw : ∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesCellTest M K (uh i))
    (K : M.elems) :
    (navierStokesTriangleResiduals M ν f w p K).2 =
      navierStokesCellL2 M K (stokesDivergence D uh) := by
  change stokesDivergence K°[K] (stokesVelocityOfH2 K°[K] (w K)) = _
  rw [stokesDivergence_apply, stokesDivergence_apply]
  unfold navierStokesCellL2
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hw K i]
  apply Lp.ext
  exact (weakDeriv_restrictL (M.Kopens_le K) (uh i) (MultiIndexLE.single i)).trans
    (Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.K_subset K) le_rfl) _).symm

variable (hI : M.InteriorEdgesSubset)

local notation "T₀" => stokesBoundaryTrace D (M.traceFamily hI) univ
local notation "U₀" => homogeneousVelocitySpace D T₀

private theorem component_trace_zero (v : U₀) (i : Fin 2) :
    M.traceL 2 p₂ ((v : U) i) = 0 :=
  (stokesFullTrace_eq_zero_iff D (M.traceFamily hI) v).mp v.property i

set_option maxHeartbeats 3900000 in
-- The cell and edge sums are indexed by different physical restricted measures.
private theorem triangularMomentum_eq_dual
    (A : NavierStokesL4Embedding D) (Q : Submodule ℝ P) (ν : ℝ) (f : Fin 2 → P)
    (uh : U) (ph : P)
    (w : ∀ K : M.elems, Fin 2 → H[2,K°[K]]) (p : ∀ K : M.elems, H[1,K°[K]])
    (hw : ∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesCellTest M K (uh i))
    (hp : ∀ K, weakDeriv (p K) 0 = navierStokesCellL2 M K ph) (v : U₀) :
    (navierStokesGaugeResidual A T₀ Q ν (navierStokesLoad D f) uh ph).1 v =
      ∑ i, poissonTriangleVolumeEdgeDual M
        (fun K => (navierStokesTriangleResiduals M ν f w p K).1 i)
        (fun K a => navierStokesTriangleTractionResidual M ν w p K a i) ((v : U) i) := by
  have h := navierStokesLocalizedResidual_eq M A hI ν f uh (v : U) ph 0 w p hw hp
    (component_trace_zero M hI v)
  have hp0 : stokesPressureForm D (0 : P) uh = 0 := by rw [map_zero, zero_apply]
  rw [hp0, add_zero] at h
  change navierStokesLoad D f v - navierStokesConvection D A uh uh v -
    ν * stokesVelocityForm D uh v + stokesPressureForm D ph v = _
  suffices hloc : navierStokesLocalizedResidual M ν f w p (v : U) 0 =
      ∑ i, poissonTriangleVolumeEdgeDual M
        (fun K => (navierStokesTriangleResiduals M ν f w p K).1 i)
        (fun K a => navierStokesTriangleTractionResidual M ν w p K a i) ((v : U) i) by
    rw [← hloc]
    linarith only [h]
  let R (K : M.elems) := navierStokesTriangleResiduals M ν f w p K
  have hzero (K : M.elems) : navierStokesCellL2 M K (0 : P) = 0 := map_zero _
  change (∑ K, ((∑ i, (Elliptic.load K°[K] ((R K).1 i) (navierStokesCellTest M K ((v : U) i)) -
      ∑ a, ∫ x, navierStokesTractionJump M ν w p K a i x * M.elemTraceL 2 p₂ K ((v : U) i) x
        ∂σ[K,a])) + ⟪(R K).2, navierStokesCellL2 M K (0 : P)⟫_ℝ)) = _
  simp only [hzero, inner_zero_right, add_zero, poissonTriangleVolumeEdgeDual_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun K _ => ?_
  rw [Elliptic.load_apply_inner]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [L2.inner_eq_integral_mul]
  exact integral_congr_ae (((tractionJump_memLp M ν w p K a i).coeFn_toLp).symm.mul
    (poissonTriangleIncidenceTraceL_ae_eq M K a ((v : U) i)).symm)

set_option maxHeartbeats 4800000 in
-- The residual is tested on scalar assembled bases and the physical pressure space.
/-- The triangular weighted residual controls the weak mixed dual norm.
The momentum row must vanish on the conforming homogeneous $P_1$ tests.
The pressure term uses the unweighted weak divergence. -/
theorem navierStokesTriangularGaugeResidual_le_estimator
    {C : ℝ} (hC : 0 ≤ C) (happrox : PoissonTriangleP1WeightedApproximation M C)
    (A : NavierStokesL4Embedding D) (Q : Submodule ℝ P) (ν : ℝ) (f : Fin 2 → P)
    (uh : U) (ph : P)
    (w : ∀ K : M.elems, Fin 2 → H[2,K°[K]]) (p : ∀ K : M.elems, H[1,K°[K]])
    (hw : ∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesCellTest M K (uh i))
    (hp : ∀ K, weakDeriv (p K) 0 = navierStokesCellL2 M K ph)
    (horth : ∀ v : U₀, (∀ i, (v : U) i ∈ poissonTriangleP1ClosedTestSpace M) →
      (navierStokesGaugeResidual A T₀ Q ν (navierStokesLoad D f) uh ph).1 v = 0) :
    ‖navierStokesGaugeResidual A T₀ Q ν (navierStokesLoad D f) uh ph‖ ≤
      max (2 * C) 1 * Real.sqrt (navierStokesTriangularExplicitEstimatorSq M ν f w p) := by
  let res := navierStokesGaugeResidual A T₀ Q ν (navierStokesLoad D f) uh ph
  let r (i : Fin 2) (K : M.elems) := (navierStokesTriangleResiduals M ν f w p K).1 i
  let s (i : Fin 2) (K : M.elems) (a : Fin 3) := navierStokesTriangleTractionResidual M ν w p K a i
  let d (i : Fin 2) := poissonTriangleVolumeEdgeWeightedSq M (r i) (s i)
  let η := Real.sqrt (navierStokesTriangularExplicitEstimatorSq M ν f w p)
  have hn (i : Fin 2) : 0 ≤ d i := poissonTriangleVolumeEdgeWeightedSq_nonneg M _ _
  have hsum : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => hn i
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hηi (i : Fin 2) : Real.sqrt (d i) ≤ η := Real.sqrt_le_sqrt
    ((Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun K _ => sq_nonneg _)))
  have hdiv : ‖stokesDivergence D uh‖ ≤ η := by
    rw [← Real.sqrt_sq (norm_nonneg (stokesDivergence D uh)), ← cellL2_norm_sq_sum M]
    apply Real.sqrt_le_sqrt
    simp only [← navierStokesTriangleResiduals_divergence M ν f uh w p hw]
    exact le_add_of_nonneg_left hsum
  have horth₁ (i : Fin 2) (z : poissonTriangleP1ClosedTestSpace M) :
      poissonTriangleVolumeEdgeDual M (r i) (s i) z = 0 := by
    let v : U := PiLp.single 2 i (z : H[1,D])
    have hmem (j : Fin 2) : v j ∈ poissonTriangleP1ClosedTestSpace M := by
      by_cases hj : j = i
      · subst j
        simpa only [v, PiLp.single_eq_same] using z.property
      · rw [show v j = 0 from PiLp.single_eq_of_ne 2 hj _]
        exact Submodule.zero_mem _
    have hv : T₀ v = 0 := (stokesFullTrace_eq_zero_iff D (M.traceFamily hI) v).2
      fun j => (hmem j).2
    let v₀ : U₀ := ⟨v, hv⟩
    have hh := triangularMomentum_eq_dual M hI A Q ν f uh ph w p hw hp v₀
    rw [horth v₀ hmem, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hh
    · simpa only [v₀, v, PiLp.single_eq_same] using hh.symm
    · intro j _ hj
      change poissonTriangleVolumeEdgeDual M (r j) (s j) (v j) = 0
      rw [show v j = 0 from PiLp.single_eq_of_ne 2 hj _, map_zero]
  have hmomentum : ‖res.1‖ ≤ (2 * C) * η := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [Real.norm_eq_abs, triangularMomentum_eq_dual M hI A Q ν f uh ph w p hw hp v]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i : Fin 2, C * ‖v‖ * η := by
        refine Finset.sum_le_sum fun i _ => ?_
        have ht := poissonTriangleVolumeEdgeDual_bound M hC happrox (r i) (s i)
          (horth₁ i) ((v : U) i) (component_trace_zero M hI v i)
        exact ht.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left ((gradNorm_le_norm _).trans (PiLp.norm_apply_le (v : U) i)) hC)
          (hηi i) (Real.sqrt_nonneg _) (by positivity))
      _ = (2 * C) * η * ‖v‖ := by rw [Fin.sum_univ_two]; ring
  have hpressure : ‖res.2‖ ≤ η := by
    refine ContinuousLinearMap.opNorm_le_bound _ hη fun q => ?_
    change ‖-stokesPressureForm D (q : P) uh‖ ≤ η * ‖q‖
    rw [norm_neg, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (q : P) (stokesDivergence D uh)).trans
      ((mul_le_mul_of_nonneg_left hdiv (norm_nonneg (q : P))).trans_eq (mul_comm _ _))
  rw [Prod.norm_def]
  exact max_le
    (hmomentum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη))
    (hpressure.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right (2 * C) 1) hη))

set_option synthInstance.maxHeartbeats 300000 in
-- The pressure gauge and mixed dual coordinates carry the finite physical volume instance.
set_option maxHeartbeats 6500000 in
-- Combine the weighted norm bound with the same full-trace Newton inverse and radius.
/-- The weighted residual bound after **Proposition 8.9** of [elman2014finite]
on a fitted triangular enclosure. The exact and comparison pressures have
mean zero. Strict (8.17) gives an explicit Newton bound, and the certified
velocity radius yields quadratic absorption. -/
theorem proposition_8_9_triangular_weighted_of_strictSmallData
    [IsFiniteMeasure (volume.restrict (D : Set V))] {C : ℝ}
    (hC : 0 ≤ C) (happrox : PoissonTriangleP1WeightedApproximation M C)
    (A : NavierStokesL4Embedding D) (hzero : U₀ ≤ stokesZeroBoundaryVelocity D)
    {ν α β : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (ha : ∀ v : U₀, α * ‖v‖ ^ 2 ≤ stokesVelocityForm D v v)
    (hβ : 0 < β) (hB : stokesBStability D U₀ (stokesMeanZeroPressure D) β)
    (f : Fin 2 → P)
    (hsmall : optimalConvectionConstant D T₀ A *
      solenoidalForceNorm D T₀ (navierStokesLoad D f) < ν ^ 2)
    {u : U} {p : stokesMeanZeroPressure D} (hu : IsWeakNavierStokes D A T₀ 0 ν f u p)
    (uh : U₀) (ph : stokesMeanZeroPressure D)
    (hclose : ‖u - (uh : U)‖ ≤ enclosedNavierStokesSmallDataResidualRadius
      (M.traceFamily hI) A ν α β (navierStokesLoad D f))
    (w : ∀ K : M.elems, Fin 2 → H[2,K°[K]]) (r : ∀ K : M.elems, H[1,K°[K]])
    (hw : ∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesCellTest M K ((uh : U) i))
    (hr : ∀ K, weakDeriv (r K) 0 = navierStokesCellL2 M K (ph : P))
    (horth : ∀ v : U₀, (∀ i, (v : U) i ∈ poissonTriangleP1ClosedTestSpace M) →
      (navierStokesGaugeResidual A T₀ (stokesMeanZeroPressure D) ν
        (navierStokesLoad D f) uh ph).1 v = 0) :
    let J := navierStokesSmallDataInverseBound D T₀ A ν α β (navierStokesLoad D f)
    stokesVelocityGradientNorm (u - (uh : U)) + ‖(p : P) - (ph : P)‖ ≤
      4 * J * max (2 * C) 1 * Real.sqrt (navierStokesTriangularExplicitEstimatorSq M ν f w r) := by
  let ℓ := navierStokesLoad D f
  let Q := stokesMeanZeroPressure D
  let J := navierStokesSmallDataInverseBound D T₀ A ν α β ℓ
  let η := Real.sqrt (navierStokesTriangularExplicitEstimatorSq M ν f w r)
  let e : U₀ := ⟨u - (uh : U), by
    change T₀ (u - (uh : U)) = 0
    have hu₀ : T₀ u = 0 := hu.1
    rw [map_sub, hu₀, show T₀ uh = 0 from uh.property, sub_zero]⟩
  let x : U₀ × Q := (e, p - ph)
  have hu' : IsWeakNavierStokesForLoad D A T₀ 0 ν ℓ u p := hu
  obtain ⟨_, hlocal⟩ := enclosedNavierStokesGaugeResidual_controls_error_of_strictSmallData
    (M.traceFamily hI) A hzero ℓ hν hα ha hβ hB hsmall hu'
  have hx := hlocal x hclose
  have he : u - (x.1 : U) = (uh : U) := sub_sub_cancel _ _
  have hp : (p : P) - (x.2 : P) = (ph : P) := sub_sub_cancel _ _
  rw [he, hp] at hx
  have hres := navierStokesTriangularGaugeResidual_le_estimator M hI hC happrox
    A Q ν f uh ph w r hw hr horth
  obtain ⟨_, _, hInv⟩ :=
    enclosedNavierStokesWeakJacobian_inverse_le_of_strictSmallData_of_BStability
      D A (M.traceFamily hI) hzero ℓ hν hα ha hβ hB hsmall hu'
  have hJ : 0 ≤ J := (norm_nonneg _).trans hInv
  change stokesVelocityGradientNorm (u - (uh : U)) + ‖(p : P) - (ph : P)‖ ≤
    4 * J * max (2 * C) 1 * η
  calc
    _ ≤ ‖x‖ + ‖x‖ :=
      add_le_add ((stokesVelocityGradientNorm_le _).trans (norm_fst_le x)) (norm_snd_le x)
    _ ≤ 2 * (2 * J * ‖navierStokesGaugeResidual A T₀ Q ν ℓ uh ph‖) := by linarith only [hx]
    _ ≤ 2 * (2 * J * (max (2 * C) 1 * η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hres (by positivity)) (by norm_num)
    _ = _ := by ring

end
end ElmanSilvesterWathen.Chapter08
