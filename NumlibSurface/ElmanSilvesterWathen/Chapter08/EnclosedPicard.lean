/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Operator.Riesz
import Numlib.Variational.OseenPicardThreshold
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesExistence

/-!
# Elman, Silvester and Wathen, Section 8.2.2: Nonlinear iteration

For enclosed steady flow the mixed Picard iterates converge under (8.17) of
[elman2014finite]. The first unmodified Oseen step has a unique weak solution
if the diagonal divergence pairing of the initial wind lies below the Dirichlet
energy threshold. A bound using the $L^2$ divergence norm gives an explicit
sufficient condition. With compact Sobolev embedding, the Fredholm alternative
also gives the load compatibility condition for each wind and identifies a
nonzero null velocity as the obstruction to solvability for all loads.

## Deviations from the source

* Section 8.2.2 (Reading). The global convergence statement for enclosed flow
  uses a bound on the initial wind that guarantees its first Oseen solve.

## Not formalized

* Section 8.2.2, unrestricted initial velocity. The first Oseen solve for all
  homogeneous winds requires ruling out a nonzero null velocity, or constructing
  one to refute unrestricted solvability.
-/

open Filter MeasureTheory TopologicalSpace
open scoped InnerProductSpace Topology ENNReal

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {σ : Measure (FlowSpace n)}
variable (T : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)
variable (E : NavierStokesL4Embedding Ω)

local notation "V" => StokesVelocity Ω
local notation "X" => T.ker
local notation "K" => solenoidalVelocitySpace Ω T
local notation "a" => stokesVelocityForm Ω
local notation "b" => stokesPressureForm Ω
local notation "c" => navierStokesConvection Ω E
local notation "G" => navierStokesGradientNorm Ω

set_option maxHeartbeats 600000 in
-- The pressure pairing is evaluated on the closed solenoidal subspace.
private theorem oseen_solenoidal_test {ν : ℝ} {ℓ : V →L[ℝ] ℝ} {z y : V}
    {p : StokesPressure Ω} (h : IsOseenSolution Ω E T ν ℓ 0 z y p) (v : K) :
    ν * a y v + c z y v = ℓ v := by
  have hp : b p v = 0 := by
    change ⟪p, stokesDivergence Ω (v : V)⟫_ℝ = 0
    have hd : stokesDivergence Ω (v : V) = 0 := v.property.2
    rw [hd, inner_zero_right]
  simpa only [hp, sub_zero] using h.2.1 (⟨v, v.property.1⟩ : X)

private def oseenMomentumDefect (ν : ℝ) (ℓ : V →L[ℝ] ℝ) (z y : V) : V →L[ℝ] ℝ :=
  ν • a y + c z y - ℓ

set_option maxHeartbeats 1700000 in
-- The momentum defect is reconstructed on a nested Sobolev subspace.
private theorem existsUnique_enclosedOseen_pressure {Q : Submodule ℝ (StokesPressure Ω)}
    (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    {ν : ℝ} {ℓ : V →L[ℝ] ℝ} {z : V}
    (y : K) (hy : ∀ v : K, ν * a y v + c z y v = ℓ v) :
    ∃! p : Q, IsOseenSolution Ω E T ν ℓ 0 z y p := by
  let L := (oseenMomentumDefect E ν ℓ z y).comp (X).subtypeL
  have hL (v : X) (hv : stokesDivergence Ω v = 0) : L v = 0 := by
    let vk : K := ⟨v, v.property, hv⟩
    change ν * a y v + c z y v - ℓ v = 0
    exact sub_eq_zero.mpr (hy vk)
  obtain ⟨p, hp, hp_unique⟩ :=
    exists_unique_pressure_of_solenoidal_annihilator Ω T hQ hdiv hinf L hL
  have hm (q : Q) (v : X) : b q v = L v ↔ ν * a y v + c z y v - b q v = ℓ v := by
    change b q v = ν * a y v + c z y v - ℓ v ↔ _
    constructor <;> intro h <;> linarith only [h]
  exact ⟨p, ⟨y.property.1, fun v => (hm p v).1 (hp v),
    (navierStokes_continuity_iff Ω (y : V)).2 y.property.2⟩,
    fun q hq => hp_unique q fun v => (hm q v).2 (hq.2.1 v)⟩

private theorem existsUnique_enclosedOseen_of_reduced {Q : Submodule ℝ (StokesPressure Ω)}
    (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    {ν : ℝ} {ℓ : V →L[ℝ] ℝ} {z : V}
    (hred : ∃! y : K, ∀ v : K, ν * a y v + c z y v = ℓ v) :
    ∃! yp : K × Q, IsOseenSolution Ω E T ν ℓ 0 z yp.1 yp.2 := by
  obtain ⟨y, hy, hy_unique⟩ := hred
  obtain ⟨p, hp, hp_unique⟩ := existsUnique_enclosedOseen_pressure T E hQ hdiv hinf y hy
  refine ⟨(y, p), hp, ?_⟩
  rintro ⟨w, q⟩ h
  have hw : w = y := hy_unique w (oseen_solenoidal_test T E h)
  subst w
  exact Prod.ext rfl (hp_unique q h)

set_option maxHeartbeats 1200000 in
-- Lax–Milgram uses the Hilbert structure on the intersection of two kernels.
/-- For the unmodified weak Oseen system (8.34)–(8.35), coercivity on the
homogeneous solenoidal test space and the divergence inf–sup condition yield a
unique enclosed velocity and pressure in the closed gauge for every continuous load. -/
theorem existsUnique_enclosedOseen_of_coercive {Q : Submodule ℝ (StokesPressure Ω)}
    (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    {ν β : ℝ} (hβ : 0 < β) (ℓ : V →L[ℝ] ℝ) (z : V)
    (hcoer : ∀ v : K, β * ‖v‖ ^ 2 ≤ ν * a v v + c z v v) :
    ∃! yp : K × Q, IsOseenSolution Ω E T ν ℓ 0 z yp.1 yp.2 := by
  let _ : CompleteSpace K :=
    (T.isClosed_ker.inter (stokesDivergence Ω).isClosed_ker).completeSpace_coe
  let A : SesqForm ℝ K := (ν • a + c z).bilinearComp (K).subtypeL (K).subtypeL
  have hA : A.IsCoerciveWith β := (A.isCoerciveWith_real_iff _).2 hcoer
  exact existsUnique_enclosedOseen_of_reduced T E hQ hdiv hinf
    (A.laxMilgram (ℓ.comp (K).subtypeL) hβ hA)

set_option maxHeartbeats 900000 in
-- This specialization coerces the wind and the solution from nested subspaces.
/-- Each Oseen step with a solenoidal wind has a solenoidal velocity and a
pressure in the prescribed closed gauge. -/
theorem exists_enclosedOseen_of_solenoidalWind {Q : Submodule ℝ (StokesPressure Ω)}
    (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ℓ : V →L[ℝ] ℝ)
    (ha : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v) (hcancel : ∀ z v : K, c z v v = 0)
    (z : K) : ∃ y : K, ∃ p : Q, IsOseenSolution Ω E T ν ℓ 0 z y p := by
  have hcoer (v : K) : (ν * α) * ‖v‖ ^ 2 ≤ ν * a v v + c z v v := by
    rw [hcancel, add_zero, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha v) hν.le
  obtain ⟨⟨y, p⟩, hp, _⟩ :=
    existsUnique_enclosedOseen_of_coercive T E hQ hdiv hinf (mul_pos hν hα) ℓ z hcoer
  exact ⟨y, p, hp⟩

set_option maxHeartbeats 1500000 in
-- The Hölder map is between Sobolev component Lebesgue spaces.
/-- The absolute diagonal divergence pairing is bounded by the $L^2$
divergence norm times the squared scalar embedding norm and squared velocity norm. -/
theorem navierStokesDivergencePairing_self_abs_le (z v : V) :
    |navierStokesDivergencePairing E z v v| ≤
      ‖stokesDivergence Ω z‖ * ‖E.toL4‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [navierStokesDivergencePairing, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  let H := (ContinuousLinearMap.mul ℝ ℝ).holderL
    (volume.restrict (Ω : Set (FlowSpace n))) 4 4 2
  have hH : ‖H‖ ≤ 1 :=
    (ContinuousLinearMap.norm_holderL_le ..).trans (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let e := E.toL4 (v i)
  have he : ‖e‖ ≤ ‖E.toL4‖ * ‖v i‖ := E.toL4.le_opNorm (v i)
  have hHe : ‖H e e‖ ≤ ‖e‖ ^ 2 := by
    calc
      ‖H e e‖ ≤ ‖H‖ * ‖e‖ * ‖e‖ := H.le_opNorm₂ e e
      _ ≤ 1 * ‖e‖ * ‖e‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
          (norm_nonneg _)
      _ = ‖e‖ ^ 2 := by ring
  calc
    |⟪H e e, stokesDivergence Ω z⟫_ℝ| ≤ ‖H e e‖ * ‖stokesDivergence Ω z‖ := by
      simpa only [Real.norm_eq_abs] using
        norm_inner_le_norm (𝕜 := ℝ) (H e e) (stokesDivergence Ω z)
    _ ≤ (‖E.toL4‖ * ‖v i‖) ^ 2 * ‖stokesDivergence Ω z‖ :=
      mul_le_mul_of_nonneg_right
        (hHe.trans (pow_le_pow_left₀ (norm_nonneg _) he 2)) (norm_nonneg _)
    _ = ‖stokesDivergence Ω z‖ * ‖E.toL4‖ ^ 2 * ‖v i‖ ^ 2 := by ring

set_option maxHeartbeats 1700000 in
-- The Green identity is applied to a homogeneous Sobolev representative.
/-- For **equations (8.34)–(8.35)** of [elman2014finite], suppose the homogeneous
test space has zero Sobolev trace, the Stokes form is coercive on its solenoidal
subspace, and divergence has inf–sup into the closed pressure gauge. A wind
whose divergence pairing is bounded above on the diagonal by $\delta$ times
the Dirichlet energy, with $\delta < 2\nu$, gives a unique first Oseen solution
in this gauge for every continuous load. -/
theorem navierStokes_picard_initialOseen_of_divergenceBound
    {Q : Submodule ℝ (StokesPressure Ω)} (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    (hzero : X ≤ stokesZeroBoundaryVelocity Ω)
    {ν α δ : ℝ} (hα : 0 < α) (hδ : δ < 2 * ν)
    (ha : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v) (z : V)
    (hz : ∀ v : K, navierStokesDivergencePairing E z v v ≤ δ * a v v)
    (ℓ : V →L[ℝ] ℝ) :
    ∃! yp : K × Q, IsOseenSolution Ω E T ν ℓ 0 z yp.1 yp.2 := by
  have hνδ : 0 < ν - δ / 2 := by linarith
  apply existsUnique_enclosedOseen_of_coercive T E hQ hdiv hinf (mul_pos hνδ hα) ℓ z
  intro v
  have hGreen := navierStokesConvection_green_of_zeroTraceTest E z (v : V)
    (⟨v, hzero v.property.1⟩ : stokesZeroBoundaryVelocity Ω)
  calc
    ((ν - δ / 2) * α) * ‖v‖ ^ 2 ≤ (ν - δ / 2) * a v v := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ha v) hνδ.le
    _ ≤ ν * a v v + c z v v := by
      linarith only [hGreen, hz v]

set_option maxHeartbeats 1700000 in
-- The estimate combines the Sobolev embedding norm and the subspace norm.
/-- Under the same closed-gauge inf–sup, zero-trace and Stokes coercivity hypotheses,
the first Oseen system has a unique solution for each continuous load whenever
$\|\nabla\cdot z\|_{L^2}\|E\|^2 < 2\nu\alpha$, where $E$ is the scalar
$H^1\to L^4$ embedding and $\alpha$ is the Stokes coercivity constant. -/
theorem navierStokes_picard_initialOseen_of_divergenceNorm
    {Q : Submodule ℝ (StokesPressure Ω)} (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    (hzero : X ≤ stokesZeroBoundaryVelocity Ω)
    {ν α : ℝ} (hα : 0 < α) (ha : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v) (z : V)
    (hz : ‖stokesDivergence Ω z‖ * ‖E.toL4‖ ^ 2 < 2 * ν * α)
    (ℓ : V →L[ℝ] ℝ) :
    ∃! yp : K × Q, IsOseenSolution Ω E T ν ℓ 0 z yp.1 yp.2 := by
  let D := ‖stokesDivergence Ω z‖ * ‖E.toL4‖ ^ 2
  apply navierStokes_picard_initialOseen_of_divergenceBound T E hQ hdiv hinf hzero
    hα (δ := D / α) ((div_lt_iff₀ hα).2 hz) ha z _ ℓ
  intro v
  calc
    navierStokesDivergencePairing E z v v ≤ D * ‖v‖ ^ 2 :=
      (le_abs_self _).trans (navierStokesDivergencePairing_self_abs_le E z v)
    _ = (D / α) * (α * ‖v‖ ^ 2) := by rw [← mul_assoc, div_mul_cancel₀ D hα.ne']
    _ ≤ (D / α) * a v v :=
      mul_le_mul_of_nonneg_left (ha v) (div_nonneg (by positivity) hα.le)

private def enclosedOseenForm (ν : ℝ) (z : V) : SesqForm ℝ K :=
  (ν • a + c z).bilinearComp (K).subtypeL (K).subtypeL

set_option maxHeartbeats 2500000 in
-- The Stokes inverse and the Riesz map are built on the closed solenoidal space.
private theorem enclosedOseenForm_fredholm [CompleteSpace K]
    (hE : IsCompactOperator E.toL4) {ν α : ℝ} (hν : ν ≠ 0) (hα : 0 < α)
    (ha : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v) (z : V) :
    let M := (enclosedOseenForm T E ν z).toOperator
    IsClosed (M.range : Set K) ∧ (Function.Injective M ↔ Function.Surjective M) := by
  let A : SesqForm ℝ K := (a).bilinearComp (K).subtypeL (K).subtypeL
  let C : SesqForm ℝ K := (c z).bilinearComp (K).subtypeL (K).subtypeL
  let M := (enclosedOseenForm T E ν z).toOperator
  have hA := (A.isCoerciveWith_real_iff α).2 ha
  obtain ⟨e, he, _⟩ := ContinuousLinearMap.exists_equiv_of_isCoerciveWith hα
    ((A.isCoerciveWith_iff_toOperator α).1 hA)
  let R : (K →L[ℝ] ℝ) →L[ℝ] K :=
    (InnerProductSpace.toDual ℝ K).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let S := (ContinuousLinearMap.compL ℝ K V ℝ).flip (K).subtypeL
  have hC : IsCompactOperator C.toOperator := by
    change IsCompactOperator (R.comp (S.comp ((c z).comp (K).subtypeL)))
    exact (((navierStokesConvection_isCompactOperator Ω E hE z).comp_clm
      (K).subtypeL).clm_comp S).clm_comp R
  have hM : M = ν • A.toOperator + C.toOperator := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    change ⟪(enclosedOseenForm T E ν z).toOperator u, v⟫_ℝ =
      ⟪ν • A.toOperator u + C.toOperator u, v⟫_ℝ
    rw [SesqForm.inner_toOperator, inner_add_left, real_inner_smul_left,
      SesqForm.inner_toOperator, SesqForm.inner_toOperator]
    rfl
  let J := -e.symm.toContinuousLinearMap.comp C.toOperator
  have hJ : IsCompactOperator J := (hC.clm_comp e.symm.toContinuousLinearMap).neg
  let F := ν • (1 : K →L[ℝ] K) - J
  have hfactor (u : K) : F u = e.symm (M u) := by
    simp only [F, J, hM, smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      add_apply, map_add, map_smul, sub_neg_eq_add, ← he,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  have hRange : (M.range : Set K) = e.symm ⁻¹' (F.range : Set K) := by
    ext w
    change (∃ u, M u = w) ↔ ∃ u, F u = e.symm w
    simp only [hfactor, e.symm.injective.eq_iff]
  have hClosed : IsClosed (F.range : Set K) := hJ.isClosed_range_smul_sub hν
  have hFredholm : Function.Injective F ↔ Function.Surjective F :=
    hJ.injective_iff_surjective_smul_one_sub hν
  have hF : (F : K → K) = e.symm ∘ M := funext hfactor
  rw [hF, Function.Injective.of_comp_iff e.symm.injective,
    Function.Surjective.of_comp_iff' e.symm.bijective] at hFredholm
  refine ⟨?_, hFredholm⟩
  rw [hRange]
  exact hClosed.preimage e.symm.continuous

set_option maxHeartbeats 2300000 in
-- Orthogonality is computed in the Hilbert space of homogeneous solenoidal velocities.
/-- For **equations (8.34)–(8.35)** of [elman2014finite], assume nonzero viscosity,
solenoidal Stokes coercivity, compactness of the scalar $H^1\to L^4$ embedding,
and divergence inf–sup into the closed pressure gauge. For any initial wind,
the first weak Oseen system is solvable for a given continuous load if and only
if the load vanishes on every homogeneous solenoidal test velocity annihilating
the frozen Oseen form in its first argument. -/
theorem navierStokes_picard_initialOseen_solvable_iff
    {Q : Submodule ℝ (StokesPressure Ω)} (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    (hE : IsCompactOperator E.toL4)
    {ν α : ℝ} (hν : ν ≠ 0) (hα : 0 < α) (ha : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v)
    (z : V) (ℓ : V →L[ℝ] ℝ) :
    (∃ yp : K × Q, IsOseenSolution Ω E T ν ℓ 0 z yp.1 yp.2) ↔
      ∀ v : K, (∀ y : K, ν * a y v + c z y v = 0) → ℓ v = 0 := by
  constructor
  · rintro ⟨⟨y, p⟩, hy⟩ v hv
    exact (oseen_solenoidal_test T E hy v).symm.trans (hv y)
  · intro h
    let _ : CompleteSpace K :=
      (T.isClosed_ker.inter (stokesDivergence Ω).isClosed_ker).completeSpace_coe
    let A := enclosedOseenForm T E ν z
    let M := A.toOperator
    let f := SesqForm.rieszRep (ℓ.comp (K).subtypeL)
    have hM : IsClosed (M.range : Set K) :=
      (enclosedOseenForm_fredholm T E hE hν hα ha z).1
    have hf : f ∈ M.rangeᗮᗮ := by
      apply (Submodule.mem_orthogonal' _ _).2
      intro v hv
      rw [SesqForm.inner_rieszRep]
      apply h v
      intro y
      exact (A.inner_toOperator y v).symm.trans
        ((Submodule.mem_orthogonal _ _).1 hv (M y) ⟨y, rfl⟩)
    let _ : CompleteSpace M.range := hM.completeSpace_coe
    rw [Submodule.orthogonal_orthogonal] at hf
    obtain ⟨y, hy⟩ := hf
    have hyn : ∀ v : K, ν * a y v + c z y v = ℓ v :=
      (A.forall_apply_eq_iff_toOperator_eq (ℓ.comp (K).subtypeL) y).2 hy
    obtain ⟨p, hp, _⟩ := existsUnique_enclosedOseen_pressure T E hQ hdiv hinf y hyn
    exact ⟨(y, p), hp⟩

set_option maxHeartbeats 2300000 in
-- Surjectivity is tested on all Riesz loads, extended to the ambient velocity space.
/-- Under the compactness, Stokes coercivity and pressure inf–sup hypotheses,
a fixed wind admits a weak Oseen solution for every continuous load if and only
if the zero-load solenoidal velocity equation has trivial kernel. -/
theorem navierStokes_picard_initialOseen_allLoads_iff
    {Q : Submodule ℝ (StokesPressure Ω)} (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    (hE : IsCompactOperator E.toL4)
    {ν α : ℝ} (hν : ν ≠ 0) (hα : 0 < α) (ha : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v)
    (z : V) :
    (∀ ℓ : V →L[ℝ] ℝ, ∃ yp : K × Q, IsOseenSolution Ω E T ν ℓ 0 z yp.1 yp.2) ↔
      ∀ y : K, (∀ v : K, ν * a y v + c z y v = 0) → y = 0 := by
  let _ : CompleteSpace K :=
    (T.isClosed_ker.inter (stokesDivergence Ω).isClosed_ker).completeSpace_coe
  let A := enclosedOseenForm T E ν z
  let M := A.toOperator
  have hFredholm : Function.Injective M ↔ Function.Surjective M :=
    (enclosedOseenForm_fredholm T E hE hν hα ha z).2
  constructor
  · intro h y hy
    have hsur : Function.Surjective M := by
      intro f
      let ℓ : V →L[ℝ] ℝ := innerSL ℝ (f : V)
      have hℓ (v : K) : ℓ v = ⟪f, v⟫_ℝ := rfl
      obtain ⟨⟨w, p⟩, hw⟩ := h ℓ
      refine ⟨w, ext_inner_right ℝ fun v => ?_⟩
      rw [A.inner_toOperator, ← hℓ]
      exact oseen_solenoidal_test T E hw v
    have hzero : M y = M 0 := by
      apply ext_inner_right ℝ
      intro v
      rw [map_zero, inner_zero_left, A.inner_toOperator]
      exact hy v
    exact hFredholm.mpr hsur hzero
  · intro h ℓ
    have hinj : Function.Injective M := by
      apply LinearMap.ker_eq_bot.mp
      rw [Submodule.eq_bot_iff]
      intro y hy
      have hy₀ : M y = 0 := hy
      apply h y
      intro v
      change A y v = 0
      rw [← A.inner_toOperator, hy₀, inner_zero_left]
    obtain ⟨y, hy⟩ := hFredholm.mp hinj (SesqForm.rieszRep (ℓ.comp (K).subtypeL))
    have hyn : ∀ v : K, ν * a y v + c z y v = ℓ v :=
      (A.forall_apply_eq_iff_toOperator_eq (ℓ.comp (K).subtypeL) y).2 hy
    obtain ⟨p, hp, _⟩ := existsUnique_enclosedOseen_pressure T E hQ hdiv hinf y hyn
    exact ⟨(y, p), hp⟩

set_option maxHeartbeats 1400000 in
-- The difference equation uses the solenoidal subtype and the ambient weak operators.
/-- If the zero-load solenoidal Oseen equation has trivial kernel, the
compactness and inf–sup hypotheses give a unique weak first solution for each load. -/
theorem navierStokes_picard_initialOseen_of_noNullVelocity
    {Q : Submodule ℝ (StokesPressure Ω)} (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    (hE : IsCompactOperator E.toL4)
    {ν α : ℝ} (hν : ν ≠ 0) (hα : 0 < α) (ha : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v)
    (z : V) (hnull : ∀ y : K, (∀ v : K, ν * a y v + c z y v = 0) → y = 0)
    (ℓ : V →L[ℝ] ℝ) :
    ∃! yp : K × Q, IsOseenSolution Ω E T ν ℓ 0 z yp.1 yp.2 := by
  obtain ⟨⟨y, p⟩, hy⟩ :=
    (navierStokes_picard_initialOseen_allLoads_iff T E hQ hdiv hinf hE hν hα ha z).2 hnull ℓ
  have hy' := oseen_solenoidal_test T E hy
  apply existsUnique_enclosedOseen_of_reduced T E hQ hdiv hinf
  refine ⟨y, hy', fun w hw => sub_eq_zero.mp (hnull (w - y) fun v => ?_)⟩
  change ν * a ((w : V) - y) v + c z ((w : V) - y) v = 0
  simp only [map_sub, sub_apply]
  linarith only [hw v, hy' v]

set_option maxHeartbeats 1700000 in
-- The load pairs each velocity component with its injective Sobolev value map.
private theorem navierStokesLoad_of_velocity_pos {v : V} (hv : v ≠ 0) :
    let f (i : Fin n) := SobolevMultiIndex.weakDeriv (v i) 0
    0 < navierStokesLoad Ω f v := by
  classical
  intro f
  have hcomponent : ∃ i : Fin n, v i ≠ 0 := by
    by_contra! h
    apply hv
    exact PiLp.ext fun i => h i
  obtain ⟨i, hi⟩ := hcomponent
  have hfi : f i ≠ 0 := by
    intro hf
    apply hi
    apply SobolevMultiIndex.fnL_injective
    change f i = _
    rw [map_zero]
    exact hf
  have hload : navierStokesLoad Ω f v = ∑ j : Fin n, ⟪f j, f j⟫_ℝ := by
    simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply,
      Elliptic.load_apply_inner]
    rfl
  rw [hload]
  exact (Finset.sum_pos_iff_of_nonneg fun _ _ => real_inner_self_nonneg).2
    ⟨i, Finset.mem_univ i, real_inner_self_pos.2 hfi⟩

set_option maxHeartbeats 2000000 in
-- An adjoint null test supplies a physical volume load through its L² velocity components.
/-- If a frozen wind has a nonzero null velocity, the first system fails for
some volume body force with arbitrarily small solenoidal force norm. This
uses nonzero viscosity, Stokes coercivity, compactness of the scalar embedding,
and divergence inf–sup into the closed pressure gauge. -/
theorem navierStokes_picard_initialOseen_noSolution_of_nullVelocity
    {Q : Submodule ℝ (StokesPressure Ω)} (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    (hE : IsCompactOperator E.toL4)
    {ν α : ℝ} (hν : ν ≠ 0) (hα : 0 < α) (ha : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v)
    (z : V) {y : K} (hy : y ≠ 0)
    (hnull : ∀ v : K, ν * a y v + c z y v = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Fin n → StokesPressure Ω, solenoidalForceNorm Ω T (navierStokesLoad Ω f) < ε ∧
      ¬ ∃ yp : K × Q, IsOseenSolution Ω E T ν (navierStokesLoad Ω f) 0 z yp.1 yp.2 := by
  classical
  have hall : ¬ ∀ ℓ : V →L[ℝ] ℝ, ∃ yp : K × Q, IsOseenSolution Ω E T ν ℓ 0 z yp.1 yp.2 :=
    fun h => hy ((navierStokes_picard_initialOseen_allLoads_iff T E hQ hdiv hinf hE hν hα ha z).1
      h y hnull)
  obtain ⟨ℓ, hℓ⟩ := not_forall.mp hall
  have hcriterion := navierStokes_picard_initialOseen_solvable_iff T E hQ hdiv hinf hE hν hα ha z ℓ
  have hbad := mt hcriterion.2 hℓ
  obtain ⟨v, hv⟩ := not_forall.mp hbad
  have hker : ∀ w : K, ν * a w v + c z w v = 0 := by
    by_contra h
    exact hv (fun hv' => (h hv').elim)
  have hne : (v : V) ≠ 0 := by
    intro h
    exact hv (fun _ => by rw [h, map_zero])
  let f (i : Fin n) := SobolevMultiIndex.weakDeriv ((v : V) i) 0
  let L := navierStokesLoad Ω f
  let F := solenoidalForceNorm Ω T L
  obtain ⟨hF, hbound⟩ := (solenoidalForceNorm_isLeast Ω T L hα ha).1
  let t := ε / (F + 1)
  have hden : 0 < F + 1 := by linarith
  have ht : 0 < t := div_pos hε hden
  have htF : t * F < ε := by
    rw [show t * F = (ε * F) / (F + 1) by unfold t; ring]
    exact (div_lt_iff₀ hden).2 (by nlinarith only [hε])
  have hscale : navierStokesLoad Ω (t • f) = t • L := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [L, navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply,
      smul_apply, smul_eq_mul, Pi.smul_apply, Elliptic.load_apply_inner,
      real_inner_smul_left, Finset.mul_sum]
  have hsmall : solenoidalForceNorm Ω T (t • L) ≤ t * F := by
    apply (solenoidalForceNorm_isLeast Ω T (t • L) hα ha).2
    refine ⟨mul_nonneg ht.le hF, fun w => ?_⟩
    change |t * L w| ≤ (t * F) * G w
    rw [abs_mul, abs_of_pos ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound w) ht.le
  refine ⟨t • f, hscale ▸ hsmall.trans_lt htF, fun h => ?_⟩
  have hcompat := (navierStokes_picard_initialOseen_solvable_iff T E hQ hdiv hinf hE hν hα ha
    z (navierStokesLoad Ω (t • f))).1 h v hker
  rw [hscale] at hcompat
  exact (mul_pos ht (navierStokesLoad_of_velocity_pos hne)).ne' hcompat

set_option maxHeartbeats 1700000 in
-- Pressure reconstruction uses a bounded divergence lift and the Riesz equivalence.
private theorem oseen_pressure_tendsto {Q : Submodule ℝ (StokesPressure Ω)}
    (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    {ν : ℝ} {ℓ : V →L[ℝ] ℝ} {u : K} {p : Q}
    (hu : IsWeakNavierStokesForLoad Ω E T 0 ν ℓ u p)
    (U : ℕ → K) (P : ℕ → Q) (hU : Tendsto U atTop (𝓝 u))
    (hstep : ∀ k, IsOseenSolution Ω E T ν ℓ 0 (U k) (U (k + 1)) (P (k + 1))) :
    Tendsto P atTop (𝓝 p) := by
  let _ : CompleteSpace Q := hQ.completeSpace_coe
  obtain ⟨R, hR⟩ := stokesDivergenceOnGauge_exists_rightInverse Ω T hQ hdiv hinf
  let R' : Q →L[ℝ] V := (X).subtypeL.comp R
  let Pmap (zy : V × V) : Q := SesqForm.rieszRep
    ((oseenMomentumDefect E ν ℓ zy.1 zy.2).comp R')
  have hPmap : Continuous Pmap := by
    have hD : Continuous (fun zy : V × V => oseenMomentumDefect E ν ℓ zy.1 zy.2) := by
      unfold oseenMomentumDefect
      exact (((a).continuous.comp continuous_snd).const_smul ν).add
        (((c).continuous.comp continuous_fst).clm_apply continuous_snd) |>.sub continuous_const
    exact (InnerProductSpace.toDual ℝ Q).symm.continuous.comp (hD.clm_comp_const R')
  have hmeas {z y : V} {r : Q} (hr : IsOseenSolution Ω E T ν ℓ 0 z y r) :
      Pmap (z, y) = r := by
    apply ext_inner_right ℝ
    intro q
    rw [show Pmap (z, y) = SesqForm.rieszRep
      ((oseenMomentumDefect E ν ℓ z y).comp R') from rfl, SesqForm.inner_rieszRep]
    have h := hr.2.1 (R q)
    have hD : b r (R q) = ⟪r, q⟫_ℝ := by
      change ⟪r, stokesDivergenceOnGauge Ω T Q hdiv (R q)⟫_ℝ = _
      rw [hR q]
    change ν * a y (R q) + c z y (R q) - ℓ (R q) = _
    linarith only [h, hD]
  have hUp : Tendsto (fun k => U (k + 1)) atTop (𝓝 u) :=
    (tendsto_add_atTop_iff_nat 1).2 hU
  have h₁ := (K).subtypeL.continuous.continuousAt.tendsto.comp hU
  have h₂ := (K).subtypeL.continuous.continuousAt.tendsto.comp hUp
  have hlim := (hPmap.tendsto ((u : V), (u : V))).comp (h₁.prodMk_nhds h₂)
  have hp := hmeas ((isOseenSolution_self_iff Ω E T ν ℓ 0 u p).2 hu)
  rw [hp] at hlim
  apply (tendsto_add_atTop_iff_nat 1).1
  exact hlim.congr (fun k => hmeas (hstep k))

set_option maxHeartbeats 2200000 in
-- The iteration retains the exact homogeneous trace and the closed pressure gauge.
/-- Under (8.17), from every solenoidal initial velocity and every initial
pressure in the gauge there is a mixed Picard trajectory converging to the
steady velocity in H¹ and to its pressure in L². -/
theorem navierStokes_picard_trajectory_of_smallData {Q : Submodule ℝ (StokesPressure Ω)}
    (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ v : X, stokesDivergence Ω v ∈ Q)
    {γ : ℝ} (hinf : continuousStokesInfSup Ω T Q γ)
    {ν F Γ α : ℝ} (hν : 0 < ν) (hF : 0 ≤ F) (hΓ : 0 ≤ Γ) (hα : 0 < α)
    (hsmall : Γ * F ≤ ν ^ 2) (ℓ : V →L[ℝ] ℝ)
    (ha : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v) (hcancel : ∀ z v : K, c z v v = 0)
    (hload : ∀ v : K, |ℓ v| ≤ F * G v)
    (hconv : ∀ z y v : K, |c z y v| ≤ Γ * G z * G y * G v)
    {u : K} {p : Q} (hu : IsWeakNavierStokesForLoad Ω E T 0 ν ℓ u p)
    (u₀ : K) (p₀ : Q) :
    ∃ U : ℕ → K, ∃ P : ℕ → Q,
      U 0 = u₀ ∧ P 0 = p₀ ∧
      (∀ k, IsOseenSolution Ω E T ν ℓ 0 (U k) (U (k + 1)) (P (k + 1))) ∧
      Tendsto U atTop (𝓝 u) ∧ Tendsto P atTop (𝓝 p) := by
  choose nextU nextP hnext using
    exists_enclosedOseen_of_solenoidalWind T E hQ hdiv hinf hν hα ℓ ha hcancel
  let seq : ℕ → K × Q := Nat.rec (u₀, p₀) (fun _ x => (nextU x.1, nextP x.1))
  let U (k : ℕ) := (seq k).1
  let P (k : ℕ) := (seq k).2
  have hstep (k : ℕ) : IsOseenSolution Ω E T ν ℓ 0 (U k) (U (k + 1)) (P (k + 1)) :=
    hnext (U k)
  let _ : CompleteSpace K :=
    (T.isClosed_ker.inter (stokesDivergence Ω).isClosed_ker).completeSpace_coe
  let A : SesqForm ℝ K := (a).bilinearComp (K).subtypeL (K).subtypeL
  let C (z : K) : SesqForm ℝ K := (c z).bilinearComp (K).subtypeL (K).subtypeL
  have hsub (x y w v : K) : C (x - y) w v = C x w v - C y w v := by
    change c ((x : V) - y) w v = c x w v - c y w v
    simp only [map_sub, sub_apply]
  have hU := SesqForm.oseen_picard_tendsto_of_smallData A C (ℓ.comp (K).subtypeL)
    hν hF hΓ hα hsmall ((A.isCoerciveWith_real_iff α).2 ha)
    (A.isHermitian_real_iff.2 fun x y => stokesVelocityForm_symmetric Ω x y)
    hsub hcancel hload hconv u
    (oseen_solenoidal_test T E ((isOseenSolution_self_iff Ω E T ν ℓ 0 u p).2 hu))
    U (fun k => oseen_solenoidal_test T E (hstep k))
  exact ⟨U, P, rfl, rfl, hstep, hU, oseen_pressure_tendsto T E hQ hdiv hinf hu U P hU hstep⟩



set_option maxHeartbeats 900000 in
-- The initial wind need not belong to the solenoidal subtype.
/-- A first Oseen solve from a general initial wind can be prepended to
a convergent solenoidal Picard trajectory. -/
theorem navierStokes_picard_prepend_oseen {Q : Submodule ℝ (StokesPressure Ω)}
    {ν : ℝ} {ℓ : V →L[ℝ] ℝ} {u : K} {p : Q}
    (U : ℕ → K) (P : ℕ → Q)
    (hstep : ∀ k, IsOseenSolution Ω E T ν ℓ 0 (U k) (U (k + 1)) (P (k + 1)))
    (hU : Tendsto U atTop (𝓝 u)) (hP : Tendsto P atTop (𝓝 p))
    (z₀ : V) (p₀ : Q) (hfirst : IsOseenSolution Ω E T ν ℓ 0 z₀ (U 0) (P 0)) :
    ∃ u' : ℕ → V, ∃ p' : ℕ → Q,
      u' 0 = z₀ ∧ p' 0 = p₀ ∧
      (∀ k, IsOseenSolution Ω E T ν ℓ 0 (u' k) (u' (k + 1)) (p' (k + 1))) ∧
      Tendsto u' atTop (𝓝 (u : V)) ∧ Tendsto p' atTop (𝓝 p) := by
  let u' : ℕ → V
    | 0 => z₀
    | k + 1 => U k
  let p' : ℕ → Q
    | 0 => p₀
    | k + 1 => P k
  refine ⟨u', p', rfl, rfl, ?_, (tendsto_add_atTop_iff_nat 1).1 ?_,
    (tendsto_add_atTop_iff_nat 1).1 hP⟩
  · intro k
    cases k with
    | zero => exact hfirst
    | succ k => exact hstep k
  · exact (K).subtypeL.continuous.continuousAt.tendsto.comp hU

set_option maxHeartbeats 1500000 in
-- The pressure gauge, full trace and Sobolev velocity space use different subtypes.
private theorem enclosedPicard_stokes_data
    {d : ℕ} {O : Opens (FlowSpace (d + 1))}
    [IsFiniteMeasure (volume.restrict (O : Set (FlowSpace (d + 1))))]
    {B : BoundaryData O} (tr : B.TraceFamily)
    (hO : Bornology.IsBounded (O : Set (FlowSpace (d + 1))))
    (hzero : (stokesBoundaryTrace O tr Set.univ).ker ≤ stokesZeroBoundaryVelocity O)
    {L : ℝ} (hL : 0 < L)
    (hlift : ∀ q : stokesMeanZeroPressure O, ∃ v : stokesZeroBoundaryVelocity O,
      stokesDivergence O v = q ∧ ‖v‖ ≤ L * ‖q‖) :
    let S := stokesBoundaryTrace O tr Set.univ
    let Q := stokesMeanZeroPressure O
    IsClosed (Q : Set (StokesPressure O)) ∧
    (∀ v : S.ker, stokesDivergence O v ∈ Q) ∧
    continuousStokesInfSup O S Q (1 / L) ∧
    ∃ α > 0, ∀ v : S.ker, α * ‖v‖ ^ 2 ≤ stokesVelocityForm O v v := by
  let S := stokesBoundaryTrace O tr Set.univ
  let Q := stokesMeanZeroPressure O
  have hsub : stokesZeroBoundaryVelocity O ≤ S.ker :=
    stokesZeroBoundaryVelocity_le_ker_trace O tr Set.univ
  have hinf : continuousStokesInfSup O S Q (1 / L) :=
    continuousStokesInfSup_of_divergenceLift O S Q hL (fun q => by
      obtain ⟨v, hv, hnorm⟩ := hlift q
      exact ⟨Submodule.inclusion hsub v, hv, hnorm⟩)
  have hQ : IsClosed (Q : Set (StokesPressure O)) := ContinuousLinearMap.isClosed_ker _
  have hdiv (v : S.ker) : stokesDivergence O v ∈ Q :=
    (mem_stokesMeanZeroPressure O _).2
      (stokesDivergence_integral_eq_zero_of_fullTrace O tr v.property)
  exact ⟨hQ, hdiv, hinf, stokesVelocityForm_coercive_of_zeroTraceComponents hO S.ker
    (fun v => hzero v.property)⟩

set_option maxHeartbeats 3400000 in
-- The divergence lift fixes the physical pressure gauge on the full trace space.
/-- The enclosed Picard iteration of §8.2.2 converges under (8.17),
including equality, from any homogeneous solenoidal initial velocity.
The limiting weak pair has mean-zero pressure and is unique in that gauge. -/
theorem navierStokes_picard_global_of_smallData
    {d : ℕ} {O : Opens (FlowSpace (d + 1))}
    [IsFiniteMeasure (volume.restrict (O : Set (FlowSpace (d + 1))))]
    {B : BoundaryData O} (tr : B.TraceFamily) (E₀ : NavierStokesL4Embedding O)
    (hE : IsCompactOperator E₀.toL4)
    (hO : Bornology.IsBounded (O : Set (FlowSpace (d + 1))))
    (hzero : (stokesBoundaryTrace O tr Set.univ).ker ≤ stokesZeroBoundaryVelocity O)
    {L : ℝ} (hL : 0 < L)
    (hlift : ∀ q : stokesMeanZeroPressure O, ∃ v : stokesZeroBoundaryVelocity O,
      stokesDivergence O v = q ∧ ‖v‖ ≤ L * ‖q‖)
    {ν : ℝ} (hν : 0 < ν) (ℓ : StokesVelocity O →L[ℝ] ℝ)
    (hsmall : optimalConvectionConstant O (stokesBoundaryTrace O tr Set.univ) E₀ *
      solenoidalForceNorm O (stokesBoundaryTrace O tr Set.univ) ℓ ≤ ν ^ 2) :
    let S := stokesBoundaryTrace O tr Set.univ
    let K₀ := solenoidalVelocitySpace O S
    let Q := stokesMeanZeroPressure O
    ∃ u : K₀, ∃ p : Q,
      IsWeakNavierStokesForLoad O E₀ S 0 ν ℓ u p ∧
      (∀ (y : K₀) (r : Q), IsWeakNavierStokesForLoad O E₀ S 0 ν ℓ y r → y = u ∧ r = p) ∧
      ∀ (u₀ : K₀) (p₀ : Q), ∃ U : ℕ → K₀, ∃ P : ℕ → Q,
        U 0 = u₀ ∧ P 0 = p₀ ∧
        (∀ k, IsOseenSolution O E₀ S ν ℓ 0 (U k) (U (k + 1)) (P (k + 1))) ∧
        Tendsto U atTop (𝓝 u) ∧ Tendsto P atTop (𝓝 p) := by
  let S := stokesBoundaryTrace O tr Set.univ
  let K₀ := solenoidalVelocitySpace O S
  let Q := stokesMeanZeroPressure O
  obtain ⟨hQ, hdiv, hinf, α, hα, ha⟩ := enclosedPicard_stokes_data tr hO hzero hL hlift
  have hak (v : K₀) : α * ‖v‖ ^ 2 ≤ stokesVelocityForm O v v :=
    ha (⟨v, v.property.1⟩ : S.ker)
  obtain ⟨hF, hℓ⟩ := (solenoidalForceNorm_isLeast O S ℓ hα hak).1
  obtain ⟨hΓ, hc⟩ := (optimalConvectionConstant_isLeast O S E₀ hα ha).1
  have hcancel (z v : K₀) : navierStokesConvection O E₀ z v v = 0 :=
    navierStokesConvection_self_eq_zero_of_zeroTrace E₀ z
      (⟨v, hzero v.property.1⟩ : stokesZeroBoundaryVelocity O) z.property.2
  obtain ⟨w, p, hw, _⟩ := exists_weakNavierStokes_enclosed_of_compactEmbedding
    S E₀ hE hzero hQ hdiv hinf hν hα hF ℓ ha hℓ
  let u : K₀ := ⟨w, w.property, (navierStokes_continuity_iff O w).1 hw.2.2⟩
  have hu : IsWeakNavierStokesForLoad O E₀ S 0 ν ℓ u p := hw
  refine ⟨u, p, hu, ?_, ?_⟩
  · intro y r hy
    obtain ⟨he, t, hpr⟩ := equation_8_17 O E₀ tr ℓ hα hν ha hcancel hinf hsmall hy hu
    refine ⟨Subtype.ext he, ?_⟩
    have hrp := (mem_stokesMeanZeroPressure_iff_inner O (r - p : Q)).1 (r - p).property
    change ⟪stokesConstantPressure O, (r : StokesPressure O) - p⟫_ℝ = 0 at hrp
    have hpp : (r : StokesPressure O) - p = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      nth_rw 1 [hpr]
      rw [real_inner_smul_left, hrp, mul_zero]
    exact Subtype.ext (sub_eq_zero.mp hpp)
  · intro u₀ p₀
    exact navierStokes_picard_trajectory_of_smallData S E₀ hQ hdiv hinf
      hν hF hΓ hα hsmall ℓ hak hcancel hℓ
      (fun z v q => hc ⟨z, z.property.1⟩ ⟨v, v.property.1⟩ ⟨q, q.property.1⟩) hu u₀ p₀

set_option maxHeartbeats 2200000 in
-- The trace kernel and the divergence lift determine the spaces in the mixed step.
/-- **Section 8.2.2** of [elman2014finite], enclosed flow. Under (8.17) and
the hypotheses of `navierStokes_picard_global_of_smallData`, let the initial wind
have homogeneous trace and its diagonal divergence pairing be bounded above by
$\delta$ times the Dirichlet energy on solenoidal tests, where $\delta < 2\nu$.
There is a unique first mixed Oseen solution for the prescribed load. From that
solution the mixed iterates converge in $H^1\times L^2$ to the unique steady
velocity and mean-zero pressure. The initial pressure can be any pressure in the gauge.

**Reading.** The source's convergence statement refers to any initial velocity.
Here the bound on the divergence pairing supplies well-posedness of the first
unmodified Oseen step. The same small-data condition applies to the ensuing trajectory. -/
theorem navierStokes_picard_global_of_smallData_of_divergenceBound
    {d : ℕ} {O : Opens (FlowSpace (d + 1))}
    [IsFiniteMeasure (volume.restrict (O : Set (FlowSpace (d + 1))))]
    {B : BoundaryData O} (tr : B.TraceFamily) (E₀ : NavierStokesL4Embedding O)
    (hE : IsCompactOperator E₀.toL4)
    (hO : Bornology.IsBounded (O : Set (FlowSpace (d + 1))))
    (hzero : (stokesBoundaryTrace O tr Set.univ).ker ≤ stokesZeroBoundaryVelocity O)
    {L : ℝ} (hL : 0 < L)
    (hlift : ∀ q : stokesMeanZeroPressure O, ∃ v : stokesZeroBoundaryVelocity O,
      stokesDivergence O v = q ∧ ‖v‖ ≤ L * ‖q‖)
    {ν : ℝ} (hν : 0 < ν) (ℓ : StokesVelocity O →L[ℝ] ℝ)
    (hsmall : optimalConvectionConstant O (stokesBoundaryTrace O tr Set.univ) E₀ *
      solenoidalForceNorm O (stokesBoundaryTrace O tr Set.univ) ℓ ≤ ν ^ 2) :
    let S := stokesBoundaryTrace O tr Set.univ
    let K₀ := solenoidalVelocitySpace O S
    let Q := stokesMeanZeroPressure O
    ∃ u : K₀, ∃ p : Q,
      IsWeakNavierStokesForLoad O E₀ S 0 ν ℓ u p ∧
      (∀ (y : K₀) (r : Q), IsWeakNavierStokesForLoad O E₀ S 0 ν ℓ y r → y = u ∧ r = p) ∧
      ∀ (z₀ : S.ker) (p₀ : Q) {δ : ℝ}, δ < 2 * ν →
        (∀ v : K₀, navierStokesDivergencePairing E₀ z₀ v v ≤
          δ * stokesVelocityForm O v v) →
        (∃! yp : K₀ × Q, IsOseenSolution O E₀ S ν ℓ 0 z₀ yp.1 yp.2) ∧
        ∃ U : ℕ → StokesVelocity O, ∃ P : ℕ → Q,
          U 0 = z₀ ∧ P 0 = p₀ ∧
          (∀ k, IsOseenSolution O E₀ S ν ℓ 0 (U k) (U (k + 1)) (P (k + 1))) ∧
          Tendsto U atTop (𝓝 (u : StokesVelocity O)) ∧ Tendsto P atTop (𝓝 p) := by
  let S := stokesBoundaryTrace O tr Set.univ
  let K₀ := solenoidalVelocitySpace O S
  let Q := stokesMeanZeroPressure O
  obtain ⟨u, p, hu, hu_unique, htail⟩ :=
    navierStokes_picard_global_of_smallData tr E₀ hE hO hzero hL hlift hν ℓ hsmall
  obtain ⟨hQ, hdiv, hinf, α, hα, ha⟩ := enclosedPicard_stokes_data tr hO hzero hL hlift
  have hak (v : K₀) : α * ‖v‖ ^ 2 ≤ stokesVelocityForm O v v :=
    ha (⟨v, v.property.1⟩ : S.ker)
  refine ⟨u, p, hu, hu_unique, fun z₀ p₀ δ hδ hz => ?_⟩
  have hfirst := navierStokes_picard_initialOseen_of_divergenceBound S E₀
    hQ hdiv hinf hzero hα hδ hak z₀ hz ℓ
  refine ⟨hfirst, ?_⟩
  obtain ⟨⟨u₁, p₁⟩, h₁, _⟩ := hfirst
  obtain ⟨U, P, hU₀, hP₀, hsteps, hU, hP⟩ := htail u₁ p₁
  exact navierStokes_picard_prepend_oseen S E₀ U P hsteps hU hP z₀ p₀ (by
    simpa only [hU₀, hP₀] using h₁)


end

end ElmanSilvesterWathen.Chapter08
