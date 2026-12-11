/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.ContinuousSmallData

/-!
# Elman, Silvester and Wathen, Chapter 8: Optimal energy bounds for enclosed Navier–Stokes flow

The force norm from (8.17) tests only solenoidal velocities. The convection constant from (8.16)
controls all homogeneous velocity triples. Its restriction to solenoidal triples gives a potentially
smaller uniqueness threshold constant. These are least bounds in the gradient norm, with finiteness
supplied by Dirichlet Poincaré and the continuity of the underlying forms. At the threshold in
(8.17), saturation of the energy estimate determines the velocity from the Riesz vector of the load.
Existence at equality and the physical cancellation and inf–sup proofs remain open. This material
accompanies Chapter 8 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 MeasureTheory TopologicalSpace
open scoped InnerProductSpace

noncomputable section

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (Ω : Opens (FlowSpace n))
variable {σD : Measure (FlowSpace n)}
variable (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)

local notation "U" => StokesVelocity Ω
local notation "X" => traceD.ker
local notation "K" => solenoidalVelocitySpace Ω traceD
local notation "a" => stokesVelocityForm Ω
local notation "b" => stokesPressureForm Ω
local notation "G" => navierStokesGradientNorm Ω

private theorem grad_nonneg (v : U) : 0 ≤ G v := Real.sqrt_nonneg _

private theorem grad_sq (v : U) : G v ^ 2 = a v v :=
  Real.sq_sqrt (stokesVelocityForm_self_nonneg Ω v)

private theorem norm_le_grad_of_coercive {V : Submodule ℝ U} {α : ℝ} (hα : 0 < α)
    (hA : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (v : V) :
    ‖v‖ ≤ (Real.sqrt α)⁻¹ * G v := by
  have h := Real.sqrt_le_sqrt (hA v)
  rw [Real.sqrt_mul hα.le, Real.sqrt_sq (norm_nonneg _)] at h
  rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hα), mul_comm]
  exact h

private theorem grad_pos_of_coercive {V : Submodule ℝ U} {α : ℝ} (hα : 0 < α)
    (hA : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) {v : V} (hv : v ≠ 0) : 0 < G v :=
  Real.sqrt_pos.2 ((mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hA v))

private theorem isLeast_iSup_ratio {I : Type*} [Nonempty I] (N D : I → ℝ)
    (hN : ∀ i, 0 ≤ N i) (hD : ∀ i, 0 ≤ D i)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, N i ≤ C * D i) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ i, N i ≤ C * D i} (⨆ i, N i / D i) := by
  have ratio_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, N i ≤ C * D i) (i : I) :
      N i / D i ≤ C := by
    rcases (hD i).eq_or_lt with hzero | hpos
    · simpa only [← hzero, div_zero] using hC
    · exact (div_le_iff₀ hpos).2 (h i)
  obtain ⟨C, hC, h⟩ := hb
  have hbdd : BddAbove (Set.range fun i => N i / D i) :=
    ⟨C, Set.forall_mem_range.2 (ratio_le hC h)⟩
  refine ⟨⟨(div_nonneg (hN (Classical.arbitrary I)) (hD _)).trans (le_ciSup hbdd _), ?_⟩, ?_⟩
  · intro i
    rcases (hD i).eq_or_lt with hzero | hpos
    · simpa only [← hzero, mul_zero] using h i
    · exact (div_le_iff₀ hpos).1 (le_ciSup hbdd i)
  · rintro C' ⟨hC', h'⟩
    exact ciSup_le (ratio_le hC' h')

/-- The force norm in (8.17), namely the operator norm of the load restricted to
the solenoidal space with its gradient norm. Including the zero test contributes zero. -/
def solenoidalForceNorm (ℓ : U →L[ℝ] ℝ) : ℝ :=
  ⨆ v : K, |ℓ v| / G v

/-- Dirichlet coercivity makes the force norm finite and equal to the least
nonnegative bound on the load in the gradient norm. -/
theorem solenoidalForceNorm_isLeast (ℓ : U →L[ℝ] ℝ)
    {α : ℝ} (hα : 0 < α) (hA : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v) :
    IsLeast {F : ℝ | 0 ≤ F ∧ ∀ v : K, |ℓ v| ≤ F * G v} (solenoidalForceNorm Ω traceD ℓ) := by
  apply isLeast_iSup_ratio (fun v : K => |ℓ v|) (fun v : K => G v) (fun _ => abs_nonneg _)
    (fun _ => grad_nonneg Ω _)
  refine ⟨‖ℓ‖ * (Real.sqrt α)⁻¹, by positivity, fun v => ?_⟩
  calc
    |ℓ v| ≤ ‖ℓ‖ * ‖v‖ := by
      simpa only [Real.norm_eq_abs, Submodule.norm_coe] using ℓ.le_opNorm (v : U)
    _ ≤ ‖ℓ‖ * ((Real.sqrt α)⁻¹ * G v) :=
      mul_le_mul_of_nonneg_left (norm_le_grad_of_coercive Ω hα hA v) (norm_nonneg _)
    _ = _ := by ring

/-- The signed supremum in the book equals the absolute-value form of the force
norm by symmetry of the solenoidal space. -/
theorem solenoidalForceNorm_eq_iSup_signed (ℓ : U →L[ℝ] ℝ)
    {α : ℝ} (hα : 0 < α) (hA : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v) :
    solenoidalForceNorm Ω traceD ℓ = ⨆ v : K, ℓ v / G v := by
  let F := solenoidalForceNorm Ω traceD ℓ
  obtain ⟨hF, hL⟩ := (solenoidalForceNorm_isLeast Ω traceD ℓ hα hA).1
  have hs (v : K) : ℓ v / G v ≤ F := by
    rcases (grad_nonneg Ω v).eq_or_lt with hz | hp
    · simpa only [← hz, div_zero] using hF
    · exact (div_le_iff₀ hp).2 ((le_abs_self (ℓ v)).trans (hL v))
  have hb : BddAbove (Set.range fun v : K => ℓ v / G v) :=
    ⟨F, Set.forall_mem_range.2 hs⟩
  refine le_antisymm (ciSup_le fun v => ?_) (ciSup_le hs)
  rcases le_or_gt 0 (ℓ v) with hp | hn
  · rw [abs_of_nonneg hp]
    exact le_ciSup hb v
  · have hneg : G ((-v : K) : U) = G v := by
      change Real.sqrt (a (-(v : U)) (-(v : U))) = Real.sqrt (a v v)
      simp only [map_neg, neg_apply, neg_neg]
    rw [abs_of_neg hn, ← hneg, ← map_neg]
    exact le_ciSup hb (-v)

/-- The force norm vanishes when the load annihilates the solenoidal tests. -/
theorem solenoidalForceNorm_eq_zero_of_annihilates (ℓ : U →L[ℝ] ℝ)
    (hℓ : ∀ v : K, ℓ v = 0) : solenoidalForceNorm Ω traceD ℓ = 0 := by
  simp only [solenoidalForceNorm, hℓ, abs_zero, zero_div, ciSup_const]

variable (E : NavierStokesL4Embedding Ω)
local notation "c" => navierStokesConvection Ω E

/-- The optimal constant in (8.16), over all homogeneous velocity triples.
A triple with a zero factor contributes zero to the supremum. -/
def optimalConvectionConstant : ℝ :=
  ⨆ z : X × X × X, |c z.1 z.2.1 z.2.2| / (G z.1 * G z.2.1 * G z.2.2)

local notation "Γ*" => optimalConvectionConstant Ω traceD E

set_option maxHeartbeats 800000 in
-- The normalized pairings form a supremum over triples in the velocity subspace.
/-- A finite gradient bound for convection implies that the supremum of the
normalized pairings is the least bound. -/
theorem optimalConvectionConstant_isLeast_of_bound
    (hb : ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ z u v : X, |c z u v| ≤ Γ * G z * G u * G v) :
    IsLeast {Γ : ℝ | 0 ≤ Γ ∧ ∀ z u v : X, |c z u v| ≤ Γ * G z * G u * G v} Γ* := by
  have hprod (Γ : ℝ) :
      (∀ z : X × X × X, |c z.1 z.2.1 z.2.2| ≤ Γ * (G z.1 * G z.2.1 * G z.2.2)) ↔
        ∀ z u v : X, |c z u v| ≤ Γ * G z * G u * G v := by
    simp only [Prod.forall, mul_assoc]
  have hsets :
      {Γ : ℝ | 0 ≤ Γ ∧ ∀ z : X × X × X,
        |c z.1 z.2.1 z.2.2| ≤ Γ * (G z.1 * G z.2.1 * G z.2.2)} =
      {Γ : ℝ | 0 ≤ Γ ∧ ∀ z u v : X, |c z u v| ≤ Γ * G z * G u * G v} := by
    ext Γ
    exact and_congr_right fun _ => hprod Γ
  rw [← hsets]
  exact isLeast_iSup_ratio (fun z : X × X × X => |c z.1 z.2.1 z.2.2|)
    (fun z => G z.1 * G z.2.1 * G z.2.2) (fun _ => abs_nonneg _)
    (fun z => mul_nonneg (mul_nonneg (grad_nonneg Ω _) (grad_nonneg Ω _)) (grad_nonneg Ω _))
    (let ⟨Γ, hΓ, h⟩ := hb; ⟨Γ, hΓ, (hprod Γ).mpr h⟩)

/-- On the homogeneous test space, coercivity and continuity of the trilinear
form give a finite least gradient bound in (8.16). -/
theorem optimalConvectionConstant_isLeast {α : ℝ} (hα : 0 < α)
    (hA : ∀ v : X, α * ‖v‖ ^ 2 ≤ a v v) :
    IsLeast {Γ : ℝ | 0 ≤ Γ ∧ ∀ z u v : X, |c z u v| ≤ Γ * G z * G u * G v} Γ* := by
  let M := (Real.sqrt α)⁻¹
  refine optimalConvectionConstant_isLeast_of_bound Ω traceD E
    ⟨‖c‖ * M ^ 3, by positivity, fun z u v => ?_⟩
  have hN (w : X) : ‖(w : U)‖ ≤ M * G w :=
    norm_le_grad_of_coercive Ω hα hA w
  calc
    |c z u v| ≤ ‖c z‖ * ‖(u : U)‖ * ‖(v : U)‖ := by
      simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm₂ (c z) (u : U) (v : U)
    _ ≤ ‖c‖ * ‖(z : U)‖ * ‖(u : U)‖ * ‖(v : U)‖ := by
      gcongr
      exact (c).le_opNorm z
    _ ≤ ‖c‖ * (M * G z) * (M * G u) * (M * G v) := by
      have hz := (norm_nonneg _).trans (hN z)
      have hu := (norm_nonneg _).trans (hN u)
      gcongr <;> exact hN _
    _ = _ := by ring

/-- The least convection constant when the wind, advected velocity, and
test velocity are all solenoidal. -/
def solenoidalConvectionConstant : ℝ :=
  ⨆ z : K × K × K, |c z.1 z.2.1 z.2.2| / (G z.1 * G z.2.1 * G z.2.2)

local notation "Γₛ" => solenoidalConvectionConstant Ω traceD E

set_option maxHeartbeats 1400000 in
-- The three Sobolev coercions and the nested convection form require additional elaboration.
private theorem solenoidalConvectionConstant_isLeast {α : ℝ} (hα : 0 < α)
    (hA : ∀ v : X, α * ‖v‖ ^ 2 ≤ a v v) :
    IsLeast {Γ : ℝ | 0 ≤ Γ ∧ ∀ z u v : K, |c z u v| ≤ Γ * G z * G u * G v} Γₛ := by
  let inc (v : K) : X := ⟨v, v.property.1⟩
  obtain ⟨hΓ, hconv⟩ := (optimalConvectionConstant_isLeast Ω traceD E hα hA).1
  have he : {Γ : ℝ | 0 ≤ Γ ∧ ∀ z u v : K, |c z u v| ≤ Γ * G z * G u * G v} =
      {Γ : ℝ | 0 ≤ Γ ∧ ∀ z : K × K × K,
        |c z.1 z.2.1 z.2.2| ≤ Γ * (G z.1 * G z.2.1 * G z.2.2)} := by
    ext Γ
    simp only [Set.mem_ofPred_eq, Prod.forall, mul_assoc]
  rw [he]
  apply isLeast_iSup_ratio (fun z : K × K × K => |c z.1 z.2.1 z.2.2|)
    (fun z => G z.1 * G z.2.1 * G z.2.2) (fun _ => abs_nonneg _)
    (fun z => mul_nonneg (mul_nonneg (grad_nonneg Ω _) (grad_nonneg Ω _)) (grad_nonneg Ω _))
  refine ⟨Γ*, hΓ, fun z => ?_⟩
  simpa only [mul_assoc] using hconv (inc z.1) (inc z.2.1) (inc z.2.2)

/-- Restriction of the trilinear estimate to the solenoidal space can
only decrease the optimal constant in (8.16). -/
theorem navierStokesOptimalSolenoidalConvectionConstant {α : ℝ} (hα : 0 < α)
    (hA : ∀ v : X, α * ‖v‖ ^ 2 ≤ a v v) :
    IsLeast {Γ : ℝ | 0 ≤ Γ ∧ ∀ z u v : K, |c z u v| ≤ Γ * G z * G u * G v} Γₛ ∧ Γₛ ≤ Γ* := by
  have hs := solenoidalConvectionConstant_isLeast Ω traceD E hα hA
  obtain ⟨hΓ, hconv⟩ := (optimalConvectionConstant_isLeast Ω traceD E hα hA).1
  exact ⟨hs, hs.2 ⟨hΓ, fun z u v =>
    hconv ⟨z, z.property.1⟩ ⟨u, u.property.1⟩ ⟨v, v.property.1⟩⟩⟩

private theorem energy_riesz_norm_le (ℓ : U →L[ℝ] ℝ) {F : ℝ} (hF : 0 ≤ F)
    {r : K} (hr : ∀ v : K, a r v = ℓ v) (hload : ∀ v : K, |ℓ v| ≤ F * G v) :
    G r ≤ F := by
  by_cases hz : G r = 0
  · simpa only [hz] using hF
  have hp := lt_of_le_of_ne (grad_nonneg Ω r) (Ne.symm hz)
  apply le_of_mul_le_mul_right _ hp
  rw [← pow_two, grad_sq Ω, hr r]
  exact (le_abs_self _).trans (hload r)

/-- The solenoidal force norm equals the gradient norm of its Riesz representative
in the Dirichlet energy inner product. -/
theorem solenoidalForceNorm_eq_energyRieszNorm (ℓ : U →L[ℝ] ℝ)
    {α : ℝ} (hα : 0 < α) (hA : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v)
    {r : K} (hr : ∀ v : K, a r v = ℓ v) :
    solenoidalForceNorm Ω traceD ℓ = G r := by
  have hmin := solenoidalForceNorm_isLeast Ω traceD ℓ hα hA
  refine le_antisymm (hmin.2 ⟨grad_nonneg Ω r, ?_⟩)
    (energy_riesz_norm_le Ω traceD ℓ hmin.1.1 hr hmin.1.2)
  intro v
  rw [← hr v]
  change |a r v| ≤ Real.sqrt (a r r) * Real.sqrt (a v v)
  simp only [stokesVelocityForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, SobolevMultiIndex.gradNorm ((r : U) i) * SobolevMultiIndex.gradNorm ((v : U) i) :=
      Finset.sum_le_sum fun i _ => Elliptic.abs_dirichletForm_le Ω ((r : U) i) ((v : U) i)
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

set_option maxHeartbeats 1400000 in
-- The equality case uses the Riesz vector of the force in the Dirichlet energy.
private theorem energy_saturation_identifies_velocity (ℓ : U →L[ℝ] ℝ)
    {α ν F : ℝ} (hα : 0 < α) (hν : 0 < ν) (hF : 0 ≤ F)
    (hA : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v) {r u : K}
    (hr : ∀ v : K, a r v = ℓ v)
    (hload : ∀ v : K, |ℓ v| ≤ F * G v)
    (hu : ν * a u u = ℓ u) (hsat : G u = F / ν) :
    r = ν • u := by
  have hR := energy_riesz_norm_le Ω traceD ℓ hF hr hload
  have hνu : ν * G u = F := by
    rw [hsat, mul_div_cancel₀ _ hν.ne']
  let d : K := r - ν • u
  have hdiff : a d d = a r r - 2 * ν * a r u + ν ^ 2 * a u u := by
    change a ((r : U) - ν • (u : U)) ((r : U) - ν • (u : U)) = _
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
      stokesVelocityForm_symmetric Ω (u : U) (r : U)]
    ring
  have hzero : G d ^ 2 ≤ 0 := by
    rw [grad_sq Ω, hdiff, hr u, ← hu, ← grad_sq Ω r, ← grad_sq Ω u]
    calc
      _ = G r ^ 2 - (ν * G u) ^ 2 := by ring
      _ ≤ 0 := by
        rw [hνu, sub_nonpos]
        exact pow_le_pow_left₀ (grad_nonneg Ω _) hR 2
  by_contra hne
  exact (not_lt_of_ge hzero)
    (sq_pos_of_pos (grad_pos_of_coercive Ω hα hA (sub_ne_zero.mpr hne)))

set_option maxHeartbeats 800000 in
-- The energy identities use the coercions from the solenoidal Sobolev subspace.
private theorem solenoidal_energy_saturates_of_ne (ℓ : U →L[ℝ] ℝ)
    {α ν F Γ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hF : 0 ≤ F) (hΓ : 0 ≤ Γ)
    (hsmall : Γ * F ≤ ν ^ 2) (hA : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v)
    (hload : ∀ v : K, |ℓ v| ≤ F * G v)
    (hconv : ∀ z v w : K, |c z v w| ≤ Γ * G z * G v * G w)
    (hcancel : ∀ z v : K, c z v v = 0) {u w : K}
    (hu : ∀ v : K, ν * a u v + c u u v = ℓ v)
    (hw : ∀ v : K, ν * a w v + c w w v = ℓ v) (hne : u ≠ w) :
    G u = F / ν := by
  have hu_energy := hu u
  rw [hcancel u u, add_zero, ← grad_sq Ω u] at hu_energy
  have hupper : G u ≤ F / ν := by
    by_cases hz : G u = 0
    · simpa only [hz] using div_nonneg hF hν.le
    have hp := lt_of_le_of_ne (grad_nonneg Ω u) (Ne.symm hz)
    apply (le_div_iff₀' hν).2
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, ← pow_two, hu_energy]
    exact (le_abs_self _).trans (hload u)
  let e : K := u - w
  have hepos : 0 < G e := grad_pos_of_coercive Ω hα hA (sub_ne_zero.mpr hne)
  have htril : c u u e - c w w e = c e u e := by
    have hz := hcancel w e
    change c w ((u : U) - w) e = 0 at hz
    change c u u e - c w w e = c ((u : U) - w) u e
    simp only [map_sub, sub_apply] at hz ⊢
    linarith only [hz]
  have hvisc : a e e = a u e - a w e := by
    change a ((u : U) - w) e = _
    rw [map_sub, sub_apply]
  have hdiff : ν * G e ^ 2 + c e u e = 0 := by
    rw [grad_sq Ω, hvisc, ← htril]
    linarith only [hu e, hw e]
  have hlow : ν ≤ Γ * G u := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hepos)
    have hb := (neg_le_abs (c e u e)).trans (hconv e u e)
    nlinarith only [hdiff, hb]
  have hΓpos : 0 < Γ := by
    rcases hΓ.eq_or_lt with hz | hp
    · rw [← hz, zero_mul] at hlow
      exact (not_le_of_gt hν hlow).elim
    · exact hp
  have hsmall' : Γ * (F / ν) ≤ ν := by
    rw [← mul_div_assoc, div_le_iff₀ hν, ← pow_two]
    exact hsmall
  exact le_antisymm hupper (le_of_mul_le_mul_left (hsmall'.trans hlow) hΓpos)

set_option maxHeartbeats 1400000 in
-- The Riesz energy argument uses the Sobolev product norms and subspace coercions.
private theorem solenoidalNavierStokes_unique_of_gradient_bound (ℓ : U →L[ℝ] ℝ)
    {α ν Γ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hΓ : 0 ≤ Γ)
    (hAK : ∀ v : K, α * ‖v‖ ^ 2 ≤ a v v)
    (hconv : ∀ z v y : K, |c z v y| ≤ Γ * G z * G v * G y)
    (hcancel : ∀ z v : K, c z v v = 0)
    (hsmall : Γ * solenoidalForceNorm Ω traceD ℓ ≤ ν ^ 2)
    {u w : K} (hu : ∀ v : K, ν * a u v + c u u v = ℓ v)
    (hw : ∀ v : K, ν * a w v + c w w v = ℓ v) : u = w := by
  obtain ⟨hF, hload⟩ := (solenoidalForceNorm_isLeast Ω traceD ℓ hα hAK).1
  by_contra hne
  have hu_sat := solenoidal_energy_saturates_of_ne Ω traceD E ℓ hα hν hF hΓ hsmall hAK
    hload hconv hcancel hu hw hne
  have hw_sat := solenoidal_energy_saturates_of_ne Ω traceD E ℓ hα hν hF hΓ hsmall hAK
    hload hconv hcancel hw hu (Ne.symm hne)
  let _ : CompleteSpace K :=
    (traceD.isClosed_ker.inter (stokesDivergence Ω).isClosed_ker).completeSpace_coe
  let A : SesqForm ℝ K := (a).bilinearComp (K).subtypeL (K).subtypeL
  let L := ℓ.comp (K).subtypeL
  obtain ⟨r, hr, -⟩ := A.laxMilgram L hα ((A.isCoerciveWith_real_iff α).2 hAK)
  have hu_energy : ν * a u u = ℓ u := by simpa only [hcancel u u, add_zero] using hu u
  have hw_energy : ν * a w w = ℓ w := by simpa only [hcancel w w, add_zero] using hw w
  have hur := energy_saturation_identifies_velocity Ω traceD ℓ hα hν hF hAK hr hload
    hu_energy hu_sat
  have hwr := energy_saturation_identifies_velocity Ω traceD ℓ hα hν hF hAK hr hload
    hw_energy hw_sat
  have heq : ν • u = ν • w := hur.symm.trans hwr
  apply hne
  simpa only [smul_smul, inv_mul_cancel₀ hν.ne', one_smul] using
    congrArg (fun v : K => ν⁻¹ • v) heq

set_option maxHeartbeats 1400000 in
-- The full-space gradient bound is restricted to the solenoidal Sobolev subspace.
/-- The solenoidal steady velocity is unique through the non-strict threshold.
If two velocities were distinct, both would attain the energy bound and align
with the same energy Riesz vector of the force. -/
theorem solenoidalNavierStokes_unique_of_optimalConstants (ℓ : U →L[ℝ] ℝ)
    {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hA : ∀ v : X, α * ‖v‖ ^ 2 ≤ a v v)
    (hcancel : ∀ z v : K, c z v v = 0)
    (hsmall : Γ* * solenoidalForceNorm Ω traceD ℓ ≤ ν ^ 2)
    {u w : K} (hu : ∀ v : K, ν * a u v + c u u v = ℓ v)
    (hw : ∀ v : K, ν * a w v + c w w v = ℓ v) :
    u = w := by
  let i (v : K) : X := ⟨v, v.property.1⟩
  have hAK (v : K) : α * ‖v‖ ^ 2 ≤ a v v := hA (i v)
  obtain ⟨hΓ, hconv⟩ := (optimalConvectionConstant_isLeast Ω traceD E hα hA).1
  exact solenoidalNavierStokes_unique_of_gradient_bound Ω traceD E ℓ hα hν hΓ hAK
    (fun z v y => hconv (i z) (i v) (i y)) hcancel hsmall hu hw

/-- The non-strict uniqueness threshold in (8.17) holds with the
restricted optimal convection constant. -/
theorem solenoidalNavierStokes_unique_of_solenoidalConstant (ℓ : U →L[ℝ] ℝ)
    {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hA : ∀ v : X, α * ‖v‖ ^ 2 ≤ a v v)
    (hcancel : ∀ z v : K, c z v v = 0)
    (hsmall : Γₛ * solenoidalForceNorm Ω traceD ℓ ≤ ν ^ 2)
    {u w : K} (hu : ∀ v : K, ν * a u v + c u u v = ℓ v)
    (hw : ∀ v : K, ν * a w v + c w w v = ℓ v) : u = w := by
  have hAK (v : K) : α * ‖v‖ ^ 2 ≤ a v v := hA ⟨v, v.property.1⟩
  obtain ⟨hΓ, hconv⟩ := (solenoidalConvectionConstant_isLeast Ω traceD E hα hA).1
  exact solenoidalNavierStokes_unique_of_gradient_bound Ω traceD E ℓ hα hν hΓ hAK
    hconv hcancel hsmall hu hw

/-- **Equation (8.17)** of [elman2014finite]. On the full homogeneous physical
trace space, the non-strict smallness threshold gives uniqueness of velocity
and uniqueness of pressure modulo constants. Coercivity, weak convection
cancellation and the mean-zero pressure inf–sup are the domain hypotheses.
The product form of the threshold includes the case of vanishing convection. -/
theorem equation_8_17
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] {B : BoundaryData Ω}
    (T : B.TraceFamily) (ℓ : U →L[ℝ] ℝ) {α γ ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hA : ∀ v : (stokesBoundaryTrace Ω T Set.univ).ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hcancel : ∀ z v : solenoidalVelocitySpace Ω (stokesBoundaryTrace Ω T Set.univ),
      c z v v = 0)
    (hinf : continuousStokesInfSup Ω (stokesBoundaryTrace Ω T Set.univ)
      (stokesMeanZeroPressure Ω) γ)
    (hsmall : optimalConvectionConstant Ω (stokesBoundaryTrace Ω T Set.univ) E *
      solenoidalForceNorm Ω (stokesBoundaryTrace Ω T Set.univ) ℓ ≤ ν ^ 2)
    {u w : U} {p q : StokesPressure Ω}
    (hu : IsWeakNavierStokesForLoad Ω E (stokesBoundaryTrace Ω T Set.univ) 0 ν ℓ u p)
    (hw : IsWeakNavierStokesForLoad Ω E (stokesBoundaryTrace Ω T Set.univ) 0 ν ℓ w q) :
    u = w ∧ ∃ t : ℝ, p - q = t • stokesConstantPressure Ω := by
  let trace := stokesBoundaryTrace Ω T Set.univ
  let K₀ := solenoidalVelocitySpace Ω trace
  have hpzero (s : StokesPressure Ω) (v : K₀) : b s v = 0 := by
    change ⟪s, stokesDivergence Ω (v : U)⟫_ℝ = 0
    rw [show stokesDivergence Ω (v : U) = 0 from v.property.2, inner_zero_right]
  have hsol {y : U} {s : StokesPressure Ω}
      (hy : IsWeakNavierStokesForLoad Ω E trace 0 ν ℓ y s) :
      ∀ v : K₀, ν * a y v + c y y v = ℓ v := by
    intro v
    simpa only [hpzero s v, sub_zero] using hy.2.1 ⟨v, v.property.1⟩
  let u₀ : K₀ := ⟨u, hu.1, (navierStokes_continuity_iff Ω u).mp hu.2.2⟩
  let w₀ : K₀ := ⟨w, hw.1, (navierStokes_continuity_iff Ω w).mp hw.2.2⟩
  have hvel := solenoidalNavierStokes_unique_of_optimalConstants Ω trace E ℓ hα hν hA hcancel
    hsmall (u := u₀) (w := w₀) (hsol hu) (hsol hw)
  have he : u = w := congrArg Subtype.val hvel
  refine ⟨he, (stokesFullDirichlet_pressureAnnihilator_iff Ω T hinf (p - q)).mp ?_⟩
  intro v
  rw [map_sub, sub_apply]
  have h₁ := hu.2.1 v
  have h₂ := hw.2.1 v
  rw [he] at h₁
  linarith only [h₁, h₂]

set_option maxHeartbeats 400000 in
-- The full-trace kernel and its solenoidal subspace are compared for each hypothesis.
/-- On a bounded $C^1$ domain with its physical full trace, the strict optimal
smallness bound gives the continuous weak solution with normalized pressure.
The continuous inf–sup and Sobolev convection cancellation are assumed. -/
theorem exists_weakNavierStokes_C1FullTrace_of_optimalConstants
    {d : ℕ} {O : Opens (FlowSpace (d + 1))}
    [IsFiniteMeasure (volume.restrict (O : Set (FlowSpace (d + 1))))]
    (hO : IsContDiffDomain 1 (O : Set (FlowSpace (d + 1))))
    (hb : Bornology.IsBounded (O : Set (FlowSpace (d + 1))))
    (E₀ : NavierStokesL4Embedding O) (ℓ : StokesVelocity O →L[ℝ] ℝ)
    {γ ν : ℝ} (hν : 0 < ν)
    (hinf : continuousStokesInfSup O (stokesBoundaryTrace O (hO.traceFamily hb) Set.univ)
      (stokesMeanZeroPressure O) γ)
    (hcancel : ∀ z : solenoidalVelocitySpace O (stokesBoundaryTrace O (hO.traceFamily hb) Set.univ),
      ∀ v : (stokesBoundaryTrace O (hO.traceFamily hb) Set.univ).ker,
        navierStokesConvection O E₀ z v v = 0)
    (hsmall : optimalConvectionConstant O (stokesBoundaryTrace O (hO.traceFamily hb) Set.univ) E₀ *
      solenoidalForceNorm O (stokesBoundaryTrace O (hO.traceFamily hb) Set.univ) ℓ < ν ^ 2) :
    ∃ u : (stokesBoundaryTrace O (hO.traceFamily hb) Set.univ).ker,
      ∃ p : stokesMeanZeroPressure O,
        IsWeakNavierStokesForLoad O E₀ (stokesBoundaryTrace O (hO.traceFamily hb) Set.univ)
          0 ν ℓ u p ∧
        navierStokesGradientNorm O u ≤
          solenoidalForceNorm O (stokesBoundaryTrace O (hO.traceFamily hb) Set.univ) ℓ / ν := by
  let trace := stokesBoundaryTrace O (hO.traceFamily hb) Set.univ
  obtain ⟨α, hα, hA⟩ := stokesC1FullTrace_coercive hO hb
  have hAK (v : solenoidalVelocitySpace O trace) :
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm O v v := hA ⟨v, v.property.1⟩
  obtain ⟨hF, hload⟩ := (solenoidalForceNorm_isLeast O trace ℓ hα hAK).1
  obtain ⟨hΓ, hconv⟩ := (optimalConvectionConstant_isLeast O trace E₀ hα hA).1
  have hQ : IsClosed ((stokesMeanZeroPressure O : Submodule ℝ (StokesPressure O)) :
      Set (StokesPressure O)) := ContinuousLinearMap.isClosed_ker _
  have hdiv (v : trace.ker) : stokesDivergence O v ∈ stokesMeanZeroPressure O :=
    (mem_stokesMeanZeroPressure O _).2
      (stokesDivergence_integral_eq_zero_of_fullTrace O (hO.traceFamily hb) v.property)
  obtain ⟨u, p, hu, hg, _⟩ := exists_weakNavierStokes_enclosed_of_smallData O trace E₀
    hQ hdiv hinf hν hF hΓ hα hsmall ℓ hA hcancel hload hconv
  exact ⟨u, p, hu, hg⟩

end

end ElmanSilvesterWathen.Chapter08
