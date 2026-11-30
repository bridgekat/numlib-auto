/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.Mixed.MixedKernelCoercivity
import NumlibSurface.ElmanSilvesterWathen.Chapter08.OptimalConstants
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevConvectionGreen
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedContinuousStokes

/-!
# Elman, Silvester and Wathen, Chapter 8: Quantitative nonsingularity of enclosed small-data flow

The strict version of (8.17) controls the Newton velocity form on solenoidal corrections. Continuous
divergence stability bounds the lift of an arbitrary continuity right-hand side and gives an inverse
on the mean-zero pressure gauge. This material accompanies Chapter 8 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {n : ℕ} (Ω : Opens (FlowSpace n)) {σ : Measure (FlowSpace n)}
variable (tr : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "V" => tr.ker
local notation "a" => stokesVelocityForm Ω
local notation "b" => stokesPressureForm Ω
local notation "G" => navierStokesGradientNorm Ω
local notation "K" => solenoidalVelocitySpace Ω tr

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

section Divergence

variable {Q : Submodule ℝ (StokesPressure Ω)}

set_option maxHeartbeats 4500000 in
-- The adjoint acts between two dependent Hilbert subtypes.
/-- The continuous pressure inf–sup constant bounds the norm of the divergence
lift on any closed pressure gauge containing the divergence range. -/
theorem stokesDivergenceOnGauge_exists_rightInverse_norm_le
    (hQ : IsClosed (Q : Set P)) (hdiv : ∀ v : V, stokesDivergence Ω v ∈ Q)
    {β : ℝ} (hinf : continuousStokesInfSup Ω tr Q β) :
    ∃ R : Q →L[ℝ] V, Function.RightInverse R (stokesDivergenceOnGauge Ω tr Q hdiv) ∧
      ‖R‖ ≤ 1 / β := by
  let _ : CompleteSpace V := tr.isClosed_ker.completeSpace_coe
  let _ : CompleteSpace Q := hQ.completeSpace_coe
  let D := stokesDivergenceOnGauge Ω tr Q hdiv
  change ∃ R : Q →L[ℝ] V, Function.RightInverse R D ∧ ‖R‖ ≤ 1 / β
  refine D.exists_rightInverse_norm_le_of_adjoint_lowerBound hinf.1 fun q => ?_
  by_cases hq : q = 0
  · simp [hq]
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  apply (le_div_iff₀ hqn).1
  have hsup : β ≤ ⨆ v : V, |⟪q, D v⟫_ℝ| / (‖v‖ * ‖q‖) := hinf.2 q hq
  refine hsup.trans (ciSup_le fun v => ?_)
  rw [← D.adjoint_inner_left]
  by_cases hv : v = 0
  · simpa only [hv, map_zero, inner_zero_right, abs_zero, norm_zero, zero_mul, zero_div] using
      (div_nonneg (norm_nonneg (D.adjoint q)) hqn.le)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  apply (div_le_iff₀ (mul_pos hvn hqn)).2
  calc
    _ ≤ ‖D.adjoint q‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ = ‖D.adjoint q‖ / ‖q‖ * (‖v‖ * ‖q‖) := by field_simp

set_option maxHeartbeats 1600000 in
-- The physical mixed norm and its test projections carry dependent velocity and pressure types.
/-- The continuous Stokes mixed B-stability bound controls the pressure
inf–sup with the same constant, by taking a pure pressure trial pair. -/
theorem continuousStokesInfSup_of_stokesBStability
    {β : ℝ} (hβ : 0 < β) (hB : stokesBStability Ω V Q β) :
    continuousStokesInfSup Ω tr Q β := by
  refine ⟨hβ, fun q hq => ?_⟩
  let y : StokesDiscretePair Ω V Q := WithLp.toLp 1 (0, q)
  let f := (b (q : P)).comp (V).subtypeL
  have hnorm : ‖y‖ = ‖q‖ := by simp [y]
  have hdual : ‖stokesDiscreteMixedForm Ω V Q y‖ ≤ ‖f‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    have hvalue : stokesDiscreteMixedForm Ω V Q y z = -f z.fst := by
      rw [stokesDiscreteMixedForm_apply, stokesMixedForms_apply]
      change a 0 z.fst - b z.snd 0 - b q z.fst = -b q z.fst
      simp
    rw [hvalue, norm_neg]
    exact (f.le_opNorm z.fst).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le (V) z) (norm_nonneg _))
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
  let T (v : V) := |b q v| / (‖v‖ * ‖q‖)
  have hT (v : V) : T v ≤ ‖f‖ / ‖q‖ := by
    change ‖f v‖ / (‖v‖ * ‖q‖) ≤ _
    rw [← div_div]
    exact div_le_div_of_nonneg_right (f.ratio_le_opNorm v) hqnorm.le
  have hbd : BddAbove (Set.range T) := ⟨_, Set.forall_mem_range.2 hT⟩
  have hT₀ : 0 ≤ ⨆ v, T v := (by positivity : 0 ≤ T 0).trans (le_ciSup hbd 0)
  have hf : ‖f‖ ≤ (⨆ v, T v) * ‖q‖ := by
    rw [← f.iSup_norm_apply_div_eq_opNorm]
    refine Real.iSup_le (fun v => ?_) (mul_nonneg hT₀ hqnorm.le)
    apply (div_le_iff₀ hqnorm).mp
    have hv := le_ciSup hbd (v : V)
    change ‖f (v : V)‖ / (‖(v : V)‖ * ‖q‖) ≤ ⨆ w, T w at hv
    simpa only [← div_div] using hv
  change β ≤ ⨆ v, T v
  apply le_of_mul_le_mul_right _ hqnorm
  simpa only [hnorm] using (hB y).trans (hdual.trans hf)

end Divergence

variable (E : NavierStokesL4Embedding Ω)

local notation "c" => navierStokesConvection Ω E
local notation "Γ" => optimalConvectionConstant Ω tr E

set_option maxHeartbeats 1500000 in
-- The energy test is coerced from the solenoidal subtype into the physical Sobolev space.
/-- The source energy estimate for any homogeneous weak solution, in terms
of the actual solenoidal force norm of (8.17). -/
theorem navierStokes_gradient_le_solenoidalForceNorm
    (ℓ : U →L[ℝ] ℝ) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hA : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hcancel : ∀ z v : K, c z v v = 0)
    {u : U} {p : P} (hu : IsWeakNavierStokesForLoad Ω E tr 0 ν ℓ u p) :
    G u ≤ solenoidalForceNorm Ω tr ℓ / ν := by
  let uk : K := ⟨u, hu.1, (navierStokes_continuity_iff Ω u).1 hu.2.2⟩
  let u₀ : V := ⟨u, hu.1⟩
  obtain ⟨hF, hload⟩ :=
    (solenoidalForceNorm_isLeast Ω tr ℓ hα fun v => hA ⟨v, v.property.1⟩).1
  have hb : b p u = 0 := hu.2.2 p
  have hc : c u u u = 0 := hcancel uk uk
  have he : ν * a u u = ℓ u := by
    have h := hu.2.1 u₀
    change ν * a u u + c u u u - b p u = ℓ u at h
    simpa only [hc, hb, add_zero, sub_zero] using h
  have hsq : G u ^ 2 = a u u := Real.sq_sqrt (stokesVelocityForm_self_nonneg Ω u)
  have hineq : ν * G u ^ 2 ≤ solenoidalForceNorm Ω tr ℓ * G u := by
    rw [hsq, he]
    exact (le_abs_self _).trans (hload uk)
  rcases (Real.sqrt_nonneg (a u u)).eq_or_lt with hz | hp
  · change 0 = G u at hz
    rw [← hz]
    exact div_nonneg hF hν.le
  · apply (le_div_iff₀ hν).2
    apply le_of_mul_le_mul_right _ hp
    calc
      G u * ν * G u = ν * G u ^ 2 := by ring
      _ ≤ _ := hineq

/-- The positive viscosity margin supplied by strict (8.17). -/
def navierStokesSmallDataCoercivityMargin (ν : ℝ) (ℓ : U →L[ℝ] ℝ) : ℝ :=
  ν - Γ * (solenoidalForceNorm Ω tr ℓ / ν)

/-- The bound on the continuous Newton inverse in the maximum product
norms of the two weak equations. The inputs `α` and `β` are the velocity
coercivity and pressure inf–sup lower bounds. -/
def navierStokesSmallDataInverseBound (ν α β : ℝ) (ℓ : U →L[ℝ] ℝ) : ℝ :=
  let F := solenoidalForceNorm Ω tr ℓ
  let M := (ν + 2 * Γ * (F / ν)) * ‖a‖
  let L := 1 / β
  let Cv := L + (1 + M * L) / (α * navierStokesSmallDataCoercivityMargin Ω tr E ν ℓ)
  max Cv (L * (M * Cv + 1))

private def newtonVelocityForm (ν : ℝ) (u : U) : SesqForm ℝ V :=
  (ν • a + c u + (c).flip u).bilinearComp (V).subtypeL (V).subtypeL

private theorem newtonVelocityForm_apply (ν : ℝ) (u : U) (v w : V) :
    newtonVelocityForm Ω tr E ν u v w = ν * a v w + c u v w + c v u w := rfl

set_option maxHeartbeats 4100000 in
-- Estimate both convection terms between the physical Sobolev subspaces.
private theorem newtonVelocityForm_norm_le
    {ν N : ℝ} (hν : 0 < ν)
    (hΓ : 0 ≤ Γ) (hconv : ∀ z w v : V, |c z w v| ≤ Γ * G z * G w * G v)
    (u : V) (huG : G u ≤ N) :
    ‖newtonVelocityForm Ω tr E ν (u : U)‖ ≤ (ν + 2 * Γ * N) * ‖a‖ := by
  have hG (v : U) : G v ≤ Real.sqrt ‖a‖ * ‖v‖ := by
    unfold navierStokesGradientNorm navierStokesVelocityGradientNorm
    calc
      Real.sqrt (a v v) ≤ Real.sqrt (‖a‖ * ‖v‖ * ‖v‖) :=
        Real.sqrt_le_sqrt ((le_abs_self _).trans ((a).le_opNorm₂ v v))
      _ = _ := by
        rw [mul_assoc, Real.sqrt_mul (norm_nonneg a), ← pow_two, Real.sqrt_sq (norm_nonneg v)]
  have hMix (v w : V) :
      Γ * N * G v * G w ≤ Γ * N * ‖a‖ * ‖v‖ * ‖w‖ := by
    have hΓF := mul_nonneg hΓ ((Real.sqrt_nonneg _).trans huG)
    calc
      _ ≤ Γ * N * (Real.sqrt ‖a‖ * ‖v‖) * (Real.sqrt ‖a‖ * ‖w‖) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hG v) hΓF) (hG w)
          (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by
        have he : (Real.sqrt ‖a‖) ^ 2 = ‖a‖ := Real.sq_sqrt (norm_nonneg a)
        linear_combination (Γ * N * ‖v‖ * ‖w‖) * he
  apply (newtonVelocityForm Ω tr E ν (u : U)).opNorm_le_bound₂
  · exact mul_nonneg (add_nonneg hν.le
      (mul_nonneg (mul_nonneg (by norm_num) hΓ) ((Real.sqrt_nonneg _).trans huG)))
      (norm_nonneg _)
  intro v w
  rw [newtonVelocityForm_apply, Real.norm_eq_abs]
  have h₁ : |c u v w| ≤ Γ * N * G v * G w :=
    (hconv u v w).trans (by gcongr <;> exact Real.sqrt_nonneg _)
  have h₂ : |c v u w| ≤ Γ * N * G v * G w := by
    calc
      _ ≤ Γ * G v * G u * G w := hconv v u w
      _ = Γ * G u * G v * G w := by ring
      _ ≤ _ := by gcongr <;> exact Real.sqrt_nonneg _
  calc
    _ ≤ |ν * a v w| + |c u v w| + |c v u w| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ν * (‖a‖ * ‖v‖ * ‖w‖) +
        Γ * N * ‖a‖ * ‖v‖ * ‖w‖ + Γ * N * ‖a‖ * ‖v‖ * ‖w‖ := by
      rw [abs_mul, abs_of_pos hν]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ((a).le_opNorm₂ v w) hν.le)
        (h₁.trans (hMix v w))) (h₂.trans (hMix v w))
    _ = _ := by ring

set_option maxHeartbeats 4200000 in
-- The Newton rows use the nested constraint kernel and the two Sobolev dual spaces.
/-- Under the strict source condition `Γ F < ν²` the physical mixed
linearization is a continuous linear equivalence. The pressure row retains
its full dual right-hand side on the chosen closed gauge. -/
theorem navierStokesWeakJacobian_exists_equiv_of_strictSmallData
    {Q : Submodule ℝ P} (hQ : IsClosed (Q : Set P))
    (hdiv : ∀ v : V, stokesDivergence Ω v ∈ Q)
    (ℓ : U →L[ℝ] ℝ) {ν α β : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hA : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hinf : continuousStokesInfSup Ω tr Q β)
    (hcancel : ∀ z v : K, c z v v = 0)
    (hsmall : Γ * solenoidalForceNorm Ω tr ℓ < ν ^ 2)
    {u : U} {p : Q} (hu : IsWeakNavierStokesForLoad Ω E tr 0 ν ℓ u p) :
    0 < navierStokesSmallDataCoercivityMargin Ω tr E ν ℓ ∧
    ∃ J : (V × Q) ≃L[ℝ] ((V →L[ℝ] ℝ) × (Q →L[ℝ] ℝ)),
      J.toContinuousLinearMap = navierStokesWeakJacobian Ω E tr Q ν u ∧
      ‖J.symm.toContinuousLinearMap‖ ≤ navierStokesSmallDataInverseBound Ω tr E ν α β ℓ := by
  let F := solenoidalForceNorm Ω tr ℓ
  let δ := ν - Γ * (F / ν)
  let M := (ν + 2 * Γ * (F / ν)) * ‖a‖
  let L := 1 / β
  have hδ : 0 < δ := by
    apply sub_pos.mpr
    rw [← mul_div_assoc, div_lt_iff₀ hν]
    simpa only [pow_two] using hsmall
  let _ : CompleteSpace V := tr.isClosed_ker.completeSpace_coe
  let _ : CompleteSpace Q := hQ.completeSpace_coe
  let D := stokesDivergenceOnGauge Ω tr Q hdiv
  obtain ⟨R, hR, hRL⟩ := stokesDivergenceOnGauge_exists_rightInverse_norm_le Ω tr hQ hdiv hinf
  obtain ⟨hΓ, hconv⟩ := (optimalConvectionConstant_isLeast Ω tr E hα hA).1
  have huG := navierStokes_gradient_le_solenoidalForceNorm Ω tr E ℓ hν hα hA hcancel hu
  have huDiv := (navierStokes_continuity_iff Ω u).1 hu.2.2
  let u₀ : V := ⟨u, hu.1⟩
  let A := newtonVelocityForm Ω tr E ν u
  have hApply (v w : V) : A v w = ν * a v w + c u v w + c v u w :=
    newtonVelocityForm_apply Ω tr E ν u v w
  have hnormA : ‖A‖ ≤ M := newtonVelocityForm_norm_le Ω tr E hν hΓ hconv u₀ huG
  have hcoer (v : D.ker) : (α * δ) * ‖v‖ ^ 2 ≤ A v v := by
    let v₀ : V := v
    have hvDiv : stokesDivergence Ω v₀ = 0 :=
      congrArg Subtype.val (show D v₀ = 0 from v.property)
    let vk : K := ⟨v₀, v₀.property, hvDiv⟩
    let uk : K := ⟨u, hu.1, huDiv⟩
    have hskew : c u v₀ v₀ = 0 := hcancel uk vk
    have hsq : G v₀ ^ 2 = a v₀ v₀ := Real.sq_sqrt (stokesVelocityForm_self_nonneg Ω v₀)
    have hcross : -c v₀ u v₀ ≤ Γ * (F / ν) * a v₀ v₀ := calc
      _ ≤ |c v₀ u v₀| := neg_le_abs _
      _ ≤ Γ * G v₀ * G u * G v₀ := hconv v₀ u₀ v₀
      _ = Γ * G u * G v₀ ^ 2 := by ring
      _ ≤ Γ * (F / ν) * G v₀ ^ 2 := by gcongr
      _ = _ := by rw [hsq]
    change (α * δ) * ‖v₀‖ ^ 2 ≤ A v₀ v₀
    rw [hApply, hskew, add_zero]
    calc
      _ = δ * (α * ‖v₀‖ ^ 2) := by ring
      _ ≤ δ * a v₀ v₀ := mul_le_mul_of_nonneg_left (hA v₀) hδ.le
      _ = ν * a v₀ v₀ - Γ * (F / ν) * a v₀ v₀ := by dsimp [δ]; ring
      _ ≤ _ := by linarith only [hcross]
  refine ⟨hδ, ?_⟩
  refine ContinuousLinearMap.exists_equiv_of_mixed_kernel_coercive A D R
    (navierStokesWeakJacobian Ω E tr Q ν u) (mul_pos hα hδ) hnormA hRL hcoer hR ?_ ?_
  · intro x v
    rw [hApply]
    exact navierStokesWeakJacobian_momentum Ω E tr Q ν u x v
  · intro x q
    exact (navierStokesWeakJacobian_continuity Ω E tr Q ν u x q).trans
      (real_inner_comm (D x.1) q)

section FullTrace

variable [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))]
variable {B : BoundaryData Ω} (T : B.TraceFamily)

local notation "T₀" => stokesBoundaryTrace Ω T Set.univ
local notation "Q₀" => stokesMeanZeroPressure Ω

set_option maxHeartbeats 2000000 in
-- The full trace and gauged inverse carry the physical boundary and volume measures.
/-- On the physical full-trace space, strict (8.17) makes the continuous
enclosed linearization invertible on the mean-zero pressure gauge. The
cancellation follows from the Sobolev Green identity whenever the trace
kernel is contained in the componentwise homogeneous Sobolev space. -/
theorem enclosedNavierStokesWeakJacobian_inverse_le_of_strictSmallData
    (hzero : (T₀).ker ≤ stokesZeroBoundaryVelocity Ω)
    (ℓ : U →L[ℝ] ℝ) {ν α β : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hA : ∀ v : (T₀).ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hinf : continuousStokesInfSup Ω T₀ Q₀ β)
    (hsmall : optimalConvectionConstant Ω T₀ E * solenoidalForceNorm Ω T₀ ℓ < ν ^ 2)
    {u : U} {p : Q₀} (hu : IsWeakNavierStokesForLoad Ω E T₀ 0 ν ℓ u p) :
    let J := navierStokesWeakJacobian Ω E T₀ Q₀ ν u
    0 < navierStokesSmallDataCoercivityMargin Ω T₀ E ν ℓ ∧ J.IsInvertible ∧
      ‖J.inverse‖ ≤ navierStokesSmallDataInverseBound Ω T₀ E ν α β ℓ := by
  have hQ : IsClosed (Q₀ : Set P) := ContinuousLinearMap.isClosed_ker _
  have hdiv (v : (T₀).ker) : stokesDivergence Ω v ∈ Q₀ :=
    (mem_stokesMeanZeroPressure Ω _).2
      (stokesDivergence_integral_eq_zero_of_fullTrace Ω T v.property)
  have hcancel (z v : solenoidalVelocitySpace Ω T₀) : c z v v = 0 :=
    navierStokesConvection_self_eq_zero_of_zeroTrace E (z : U)
      ⟨v, hzero v.property.1⟩ z.property.2
  obtain ⟨hδ, e, he, hbound⟩ :=
    navierStokesWeakJacobian_exists_equiv_of_strictSmallData Ω T₀ E
      hQ hdiv ℓ hν hα hA hinf hcancel hsmall hu
  refine ⟨hδ, ⟨e, he⟩, ?_⟩
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact hbound

set_option maxHeartbeats 1600000 in
-- The physical mixed norm and its test projections carry dependent velocity and pressure types.
/-- The Stokes B-stability constant on the physical homogeneous velocity and
mean-zero pressure spaces can be used directly in the small-data inverse bound. -/
theorem enclosedNavierStokesWeakJacobian_inverse_le_of_strictSmallData_of_BStability
    (hzero : (T₀).ker ≤ stokesZeroBoundaryVelocity Ω)
    (ℓ : U →L[ℝ] ℝ) {ν α β : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hA : ∀ v : (T₀).ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hβ : 0 < β) (hB : stokesBStability Ω (T₀).ker Q₀ β)
    (hsmall : optimalConvectionConstant Ω T₀ E * solenoidalForceNorm Ω T₀ ℓ < ν ^ 2)
    {u : U} {p : Q₀} (hu : IsWeakNavierStokesForLoad Ω E T₀ 0 ν ℓ u p) :
    let J := navierStokesWeakJacobian Ω E T₀ Q₀ ν u
    0 < navierStokesSmallDataCoercivityMargin Ω T₀ E ν ℓ ∧ J.IsInvertible ∧
      ‖J.inverse‖ ≤ navierStokesSmallDataInverseBound Ω T₀ E ν α β ℓ :=
  enclosedNavierStokesWeakJacobian_inverse_le_of_strictSmallData Ω E T
    hzero ℓ hν hα hA (continuousStokesInfSup_of_stokesBStability Ω T₀ hβ hB) hsmall hu

end FullTrace

set_option maxHeartbeats 4500000 in
-- The physical trace depends on the domain chart and boundedness proofs.
/-- A bounded $C^1$ enclosure supplies both the homogeneous Sobolev trace
kernel and the velocity coercivity bound. Only Stokes B-stability and the
strict small-data condition are required in addition to the weak solution. -/
theorem enclosedNavierStokesWeakJacobian_inverse_le_C1FullTrace
    {d : ℕ} {O : Opens (FlowSpace (d + 1))}
    [IsFiniteMeasure (volume.restrict (O : Set (FlowSpace (d + 1))))]
    (hO : IsContDiffDomain 1 (O : Set (FlowSpace (d + 1))))
    (hb : Bornology.IsBounded (O : Set (FlowSpace (d + 1))))
    (E₀ : NavierStokesL4Embedding O) (ℓ : StokesVelocity O →L[ℝ] ℝ)
    {ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β)
    (hB : stokesBStability O (stokesBoundaryTrace O (hO.traceFamily hb) Set.univ).ker
      (stokesMeanZeroPressure O) β)
    (hsmall : optimalConvectionConstant O (stokesBoundaryTrace O (hO.traceFamily hb) Set.univ) E₀ *
      solenoidalForceNorm O (stokesBoundaryTrace O (hO.traceFamily hb) Set.univ) ℓ < ν ^ 2)
    {u : StokesVelocity O} {p : stokesMeanZeroPressure O}
    (hu : IsWeakNavierStokesForLoad O E₀ (stokesBoundaryTrace O (hO.traceFamily hb) Set.univ)
      0 ν ℓ u p) :
    let tr := stokesBoundaryTrace O (hO.traceFamily hb) Set.univ
    let J := navierStokesWeakJacobian O E₀ tr (stokesMeanZeroPressure O) ν u
    ∃ α > 0, J.IsInvertible ∧ ‖J.inverse‖ ≤ navierStokesSmallDataInverseBound O tr E₀ ν α β ℓ := by
  let tr := stokesBoundaryTrace O (hO.traceFamily hb) Set.univ
  obtain ⟨α, hα, hA⟩ := stokesC1FullTrace_coercive hO hb
  have hzero : tr.ker ≤ stokesZeroBoundaryVelocity O := fun v hv =>
    (stokesC1FullTrace_eq_zero_iff hO hb v).1 hv
  obtain ⟨_, hJ, hbound⟩ :=
    enclosedNavierStokesWeakJacobian_inverse_le_of_strictSmallData_of_BStability O E₀
      (hO.traceFamily hb) hzero ℓ hν hα hA hβ hB hsmall hu
  exact ⟨α, hα, hJ, hbound⟩

end
end ElmanSilvesterWathen.Chapter08
