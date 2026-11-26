/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ParallelogramBubbleSpace
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorEfficiency

/-!
# Local Stokes estimator efficiency on a parallelogram

On a single affine parallelogram with whole-side essential and natural
velocity data, the local bubble corrections can themselves be used as
weak tests. The full physical volume residual includes the physical
Laplacian of the discrete velocity. The prescribed natural traction
enters the correction through the physical boundary trace.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

variable {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
local notation "K" => quadrilateralOpenCell v
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

/-- The set of essential sides complementary to the selected natural sides. -/
def stokesParallelogramEssentialSides (v : Fin 4 → V) (A : Finset (Fin 4)) : Set V :=
  ⋃ a ∉ A, segment ℝ (v a) (v (a + 1))

variable (A : Finset (Fin 4))
local notation "Q" => poissonParallelogramBubbleSpace hv A
local notation "Γ" => stokesParallelogramEssentialSides v A

private def momentumLoad {B : BoundaryData K} (tr : B.TraceFamily)
    (r : StokesPressure K) (s : Lp ℝ 2 B.σ) : H[K] →L[ℝ] ℝ :=
  Elliptic.load K r - (innerSL ℝ s).comp (tr.traceL 2 p₂)

set_option maxHeartbeats 1200000 in
-- The variational solve elaborates with the dependent trace and subspace norms.
private theorem existsUnique_correction (hp : v 0 + v 2 = v 1 + v 3)
    {B : BoundaryData K} (tr : B.TraceFamily)
    (r : StokesPressure K) (s : Lp ℝ 2 B.σ) :
    ∃! z : Q, ∀ b : Q, Elliptic.dirichletForm K (z : H[K]) (b : H[K]) = momentumLoad tr r s b := by
  obtain ⟨γ, hγ, hcoer⟩ := poissonParallelogramBubbleSpace_coercive hv A hp
  exact ((Elliptic.dirichletForm K).restrict Q).laxMilgram
    ((momentumLoad tr r s).comp (Q).subtypeL) hγ hcoer

/-- The unique physical correction for the full volume residual and
the subtracted stress residual on the selected bubble space. -/
def stokesParallelogramMomentumCorrection (hp : v 0 + v 2 = v 1 + v 3)
    {B : BoundaryData K} (tr : B.TraceFamily)
    (r : StokesPressure K) (s : Lp ℝ 2 B.σ) : Q :=
  (existsUnique_correction hv A hp tr r s).exists.choose

/-- The physical energy equation defining the solved parallelogram
correction. The boundary pairing uses the physical trace of the test. -/
theorem stokesParallelogramMomentumCorrection_spec (hp : v 0 + v 2 = v 1 + v 3)
    {B : BoundaryData K} (tr : B.TraceFamily)
    (r : StokesPressure K) (s : Lp ℝ 2 B.σ) (b : Q) :
    Elliptic.dirichletForm K (stokesParallelogramMomentumCorrection hv A hp tr r s : H[K])
      (b : H[K]) = Elliptic.load K r b - ⟪s, tr.traceL 2 p₂ b⟫_ℝ := by
  simpa only [stokesParallelogramMomentumCorrection, momentumLoad, sub_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    using (existsUnique_correction hv A hp tr r s).exists.choose_spec b

private theorem correctionTest_trace_zero (hp : v 0 + v 2 = v 1 + v 3)
    {B : BoundaryData K} (tr : B.TraceFamily) (b : Q) :
    poissonBoundaryTrace tr Γ (b : H[K]) = 0 := by
  obtain ⟨c, hc⟩ := b.property
  have hfn := fn_poissonParallelogramBubbleExpansion hv A c
  rw [hc] at hfn
  let F := poissonParallelogramBubbleCombination hv A c
  have hcont : Continuous F := poissonParallelogramBubbleCombination_continuous hv A c
  have htrace := tr.traceL_ae_eq 2 p₂ b F hfn hcont.continuousOn
  have hm : MeasurableSet Γ := MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ =>
    EuclideanSpace.measurableSet_segment (v a) (v (a + 1))
  have hrestrict : (tr.traceL 2 p₂ (b : H[K]) : V → ℝ) =ᵐ[B.σ.restrict Γ] F :=
    ae_restrict_of_ae htrace
  have hzero : F =ᵐ[B.σ.restrict Γ] (0 : V → ℝ) := by
    refine (ae_restrict_mem hm).mono fun x hx => ?_
    obtain ⟨a, ha, hseg⟩ := mem_iUnion₂.mp hx
    exact poissonParallelogramBubbleCombination_zero_on_side hv A hp c ha hseg
  exact Lp.eq_zero_iff_ae_eq_zero.mpr ((poissonBoundaryTrace_ae_eq tr Γ b).trans
    (hrestrict.trans hzero))

set_option maxHeartbeats 4200000 in
-- The physical cell Green identity and the vector weak equation use distinct carriers.
private theorem correctionTest_momentum (hp : v 0 + v 2 = v 1 + v 3)
    {B : BoundaryData K} (tr : B.TraceFamily) (f : Fin 2 → StokesPressure K)
    (n : Fin 2 → Lp ℝ 2 B.σ)
    (u : StokesVelocity K) (p : StokesPressure K) (w : Fin 2 → H₂[K]) (q : H[K])
    (hweak : ∀ z : (stokesBoundaryTrace K tr Γ).ker,
      stokesVelocityForm K u z - stokesPressureForm K p z =
        ∑ k, (Elliptic.load K (f k) ((z : StokesVelocity K) k) +
          ⟪n k, tr.traceL 2 p₂ ((z : StokesVelocity K) k)⟫_ℝ))
    (b : Q) (k : Fin 2) :
    let r := f k + (stokesAposterioriResiduals w q).1 k
    let s := stokesOutwardTraction tr 1 w q k - n k
    Elliptic.load K r b - ⟪s, tr.traceL 2 p₂ b⟫_ℝ =
      stokesVelocityForm K (u - stokesVelocityOfH2 K w) (PiLp.single 2 k (b : H[K])) -
        stokesPressureForm K (p - weakDeriv q 0) (PiLp.single 2 k (b : H[K])) := by
  let z : StokesVelocity K := PiLp.single 2 k (b : H[K])
  have hz : stokesBoundaryTrace K tr Γ z = 0 := by
    apply PiLp.ext
    intro j
    rw [stokesBoundaryTrace_apply]
    change poissonBoundaryTrace tr Γ (z j) = 0
    by_cases hj : j = k
    · subst j
      simp only [z, PiLp.single_eq_same]
      exact correctionTest_trace_zero hv A hp tr b
    · simp only [z, PiLp.single_eq_of_ne 2 hj, map_zero]
  have h := hweak ⟨z, hz⟩
  change stokesVelocityForm K u z - stokesPressureForm K p z =
    ∑ j, (Elliptic.load K (f j) (z j) + ⟪n j, tr.traceL 2 p₂ (z j)⟫_ℝ) at h
  have hsum : (∑ j, (Elliptic.load K (f j) (z j) +
      ⟪n j, tr.traceL 2 p₂ (z j)⟫_ℝ)) = Elliptic.load K (f k) b + ⟪n k, tr.traceL 2 p₂ b⟫_ℝ := by
    rw [Finset.sum_eq_single k]
    · simp only [z, PiLp.single_eq_same]
    · intro j _ hj
      simp only [z, PiLp.single_eq_of_ne 2 hj, map_zero, inner_zero_right, add_zero]
    · simp
  rw [hsum] at h
  have hν : stokesVelocityForm K (stokesVelocityOfH2 K w) z =
      Elliptic.dirichletForm K (stokesVelocityOfH2 K w k) b := by
    rw [stokesVelocityForm_apply, Finset.sum_eq_single k]
    · simp only [z, PiLp.single_eq_same]
    · intro j _ hj
      simp only [z, PiLp.single_eq_of_ne 2 hj, map_zero]
    · simp
  have hq : stokesPressureForm K (weakDeriv q 0) z =
      ⟪weakDeriv q 0, weakDeriv (b : H[K]) (MultiIndexLE.single k)⟫_ℝ := by
    change ⟪weakDeriv q 0, stokesDivergence K (PiLp.single 2 k (b : H[K]))⟫_ℝ = _
    rw [stokesDivergence_single]
  have hgreen := stokesCell_residual_green tr w q (b : H[K]) k
  dsimp only
  rw [Elliptic.load_add, inner_sub_left, map_sub, sub_apply, map_sub, sub_apply, hν, hq]
  linarith only [h, hgreen]

set_option maxHeartbeats 4600000 in
-- The error fields and solved corrections carry dependent physical trace measures.
/-- Local efficiency of the physical solved estimator on a single
parallelogram with whole-side essential and natural data. The body
force and traction are square integrable. The approximant can be any
cellwise $H^2$ velocity and $H^1$ pressure, including affine-mapped
$Q_1$ and constant $P_0$. -/
theorem theorem_3_18_localEfficiency_mixed_parallelogram_cell (hp : v 0 + v 2 = v 1 + v 3)
    {B : BoundaryData K} (tr : B.TraceFamily) (f : Fin 2 → StokesPressure K)
    (n : Fin 2 → Lp ℝ 2 B.σ)
    (u : StokesVelocity K) (p : StokesPressure K) (w : Fin 2 → H₂[K]) (q : H[K])
    (hweak : ∀ z : (stokesBoundaryTrace K tr Γ).ker,
      stokesVelocityForm K u z - stokesPressureForm K p z =
        ∑ k, (Elliptic.load K (f k) ((z : StokesVelocity K) k) +
          ⟪n k, tr.traceL 2 p₂ ((z : StokesVelocity K) k)⟫_ℝ))
    (hdiv : stokesDivergence K u = 0) :
    let r (k : Fin 2) := f k + (stokesAposterioriResiduals w q).1 k
    let s (k : Fin 2) := stokesOutwardTraction tr 1 w q k - n k
    let e := u - stokesVelocityOfH2 K w
    let err := Real.sqrt (∑ k : Fin 2, gradNorm (e k) ^ 2) + ‖p - weakDeriv q 0‖
    Real.sqrt ((∑ k : Fin 2, gradNorm
      (stokesParallelogramMomentumCorrection hv A hp tr (r k) (s k) : H[K]) ^ 2) +
      ‖(stokesAposterioriResiduals w q).2‖ ^ 2) ≤ 4 * err := by
  let r (k : Fin 2) := f k + (stokesAposterioriResiduals w q).1 k
  let s (k : Fin 2) := stokesOutwardTraction tr 1 w q k - n k
  let e := u - stokesVelocityOfH2 K w
  let δ := p - weakDeriv q 0
  let G := Real.sqrt (∑ k : Fin 2, gradNorm (e k) ^ 2)
  let X := G + ‖δ‖
  let z (k : Fin 2) := stokesParallelogramMomentumCorrection hv A hp tr (r k) (s k)
  let d (k : Fin 2) := gradNorm (z k : H[K])
  let c := ‖(stokesAposterioriResiduals w q).2‖
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hX : 0 ≤ X := add_nonneg hG (norm_nonneg _)
  have hgrad (k : Fin 2) : gradNorm (e k) ≤ G := by
    apply (sq_le_sq₀ (gradNorm_nonneg _) hG).mp
    change _ ≤ (Real.sqrt (∑ j : Fin 2, gradNorm (e j) ^ 2)) ^ 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum (f := fun j : Fin 2 => gradNorm (e j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hd (k : Fin 2) : d k ≤ X := by
    have htest := correctionTest_momentum hv A hp tr f n u p w q hweak (z k) k
    have h := stokesParallelogramMomentumCorrection_spec hv A hp tr (r k) (s k) (z k)
    change Elliptic.dirichletForm K (z k : H[K]) (z k : H[K]) = _ at h
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq] at h
    have hmom := stokesCellMomentum_single_abs_le e δ (z k : H[K]) k
    have hsq : d k ^ 2 ≤ X * d k := calc
      _ = _ := h.trans htest
      _ ≤ _ := (le_abs_self _).trans (hmom.trans (mul_le_mul_of_nonneg_right
        (add_le_add (hgrad k) le_rfl) (gradNorm_nonneg _)))
    rcases (gradNorm_nonneg (z k : H[K])).eq_or_lt with hz | hz
    · change d k ≤ X
      rw [show d k = 0 from hz.symm]
      exact hX
    · apply (mul_le_mul_iff_right₀ hz).mp
      simpa only [pow_two, mul_comm X (d k)] using hsq
  have hcont : c ≤ 2 * X := by
    have he : stokesDivergence K e = - (stokesAposterioriResiduals w q).2 := by
      simp only [e, map_sub, hdiv, zero_sub, stokesAposterioriResiduals]
    have hc : c = ‖stokesDivergence K e‖ := by rw [he, norm_neg]
    calc
      c = ‖stokesDivergence K e‖ := hc
      _ ≤ ∑ k : Fin 2, gradNorm (e k) := by
        rw [stokesDivergence_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
          norm_weakDeriv_single_le_gradNorm (e k) k)
      _ ≤ ∑ _ : Fin 2, G := Finset.sum_le_sum fun k _ => hgrad k
      _ = 2 * G := by simp [two_mul]
      _ ≤ 2 * X := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) zero_le_two
  change Real.sqrt ((∑ k : Fin 2, d k ^ 2) + c ^ 2) ≤ 4 * X
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)),
    Fin.sum_univ_two]
  calc
    _ ≤ X ^ 2 + X ^ 2 + (2 * X) ^ 2 :=
      add_le_add (add_le_add (pow_le_pow_left₀ (gradNorm_nonneg _) (hd 0) 2)
        (pow_le_pow_left₀ (gradNorm_nonneg _) (hd 1) 2))
        (pow_le_pow_left₀ (norm_nonneg _) hcont 2)
    _ ≤ _ := by nlinarith only [sq_nonneg X]

/-- The residual moment paired with the physical midpoint bubble and
physical arclength on the indicated parallelogram side. -/
def stokesParallelogramMidpointMoment (a : Fin 4) (s : V → ℝ) : ℝ :=
  ∫ x, s x * poissonParallelogramBubble hv (some a) x
    ∂EuclideanSpace.edgeMeasure (v a) (v (a + 1))

set_option maxHeartbeats 3500000 in
-- The full trace is restricted to each of the physical arclength measures.
/-- With physical arclength, the solved equation tested on a generator
uses just its associated side moment. The center row has no stress term. -/
theorem stokesParallelogramMomentumCorrection_generator_row
    (hp : v 0 + v 2 = v 1 + v 3) {B : BoundaryData K} (tr : B.TraceFamily)
    (hσ : B.σ = ∑ a : Fin 4, EuclideanSpace.edgeMeasure (v a) (v (a + 1)))
    (r : StokesPressure K) (s : Lp ℝ 2 B.σ) (a : Option ↥A) :
    let b := poissonParallelogramBubbleH1 hv (a.map Subtype.val)
    Elliptic.dirichletForm K (stokesParallelogramMomentumCorrection hv A hp tr r s : H[K]) b =
      Elliptic.load K r b -
        a.elim 0 (fun j => stokesParallelogramMidpointMoment hv j.val (s : V → ℝ)) := by
  let w := poissonParallelogramBubbleH1 hv (a.map Subtype.val)
  let b : Q := ⟨w, poissonParallelogramBubbleH1_mem_space hv A a⟩
  let μ (j : Fin 4) := EuclideanSpace.edgeMeasure (v j) (v (j + 1))
  let τ := tr.traceL 2 p₂ w
  have htrace := tr.traceL_ae_eq 2 p₂ w _ (fn_poissonParallelogramBubbleH1 hv (a.map Subtype.val))
    (poissonParallelogramBubble_contDiff hv (a.map Subtype.val) (m := 0)).continuous.continuousOn
  have hμ (j : Fin 4) : μ j ≤ B.σ := by
    rw [hσ]
    exact Finset.single_le_sum (f := μ) (fun _ _ => bot_le) (Finset.mem_univ j)
  have hi (j : Fin 4) : Integrable (fun x => s x * τ x) (μ j) :=
    ((Lp.memLp s).mono_measure (hμ j)).integrable_mul ((Lp.memLp τ).mono_measure (hμ j))
  have hsum : ⟪s, τ⟫_ℝ = ∑ j : Fin 4,
      ∫ x, s x * poissonParallelogramBubble hv (a.map Subtype.val) x ∂μ j := by
    rw [L2.inner_eq_integral_mul]
    have he := congrArg (fun ν => ∫ x, s x * τ x ∂ν) hσ
    refine he.trans ((integral_finsetSum_measure (fun j _ => hi j)).trans ?_)
    exact Finset.sum_congr rfl fun j _ => integral_congr_ae
      (EventuallyEq.rfl.mul (htrace.filter_mono (ae_mono (hμ j))))
  have h := stokesParallelogramMomentumCorrection_spec hv A hp tr r s b
  change Elliptic.dirichletForm K
    (stokesParallelogramMomentumCorrection hv A hp tr r s : H[K]) w = _ - ⟪s, τ⟫_ℝ at h
  rw [hsum] at h
  cases a with
  | none =>
    simp only [Option.map_none, Option.elim] at h ⊢
    rw [show (∑ j : Fin 4,
      ∫ x, s x * poissonParallelogramBubble hv none x ∂μ j) = 0 from
      Finset.sum_eq_zero fun j _ =>
        poissonParallelogramBubble_sideMoment_eq_zero hv hp j none (by simp) (s : V → ℝ)] at h
    exact h
  | some a =>
    rw [Finset.sum_eq_single a.val] at h
    · exact h
    · intro j _ hj
      exact poissonParallelogramBubble_sideMoment_eq_zero hv hp j (some a.val)
        (fun h => hj (Option.some.inj h).symm) (s : V → ℝ)
    · simp

end

end ElmanSilvesterWathen.Chapter03
