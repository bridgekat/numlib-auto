/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section05
import Numlib.MeasureTheory.Function.LpSpace.KolmogorovRiesz
import Mathlib.MeasureTheory.Function.Holder

/-!
# Elman, Silvester and Wathen, Section 6.2: Weak formulation and the convection term

Section 6.2 of [elman2014finite] studies the weak formulation of
$-\epsilon\Delta u+w\cdot\nabla u=f$ with Dirichlet and Neumann boundary data.
The forms are defined on $H^1(\Omega)$ using the weak gradient and the $L^2$ pairing.
The convection Green identity is obtained from Gauss–Green on smooth products and
extended by density in $H^1$. A divergence-free wind and Dirichlet conditions on
inflow give coercivity and mixed weak solvability by the Lax–Milgram lemma.

## Main definitions

* Definition 6.1, `ElmanSilvesterWathen.Chapter06.IsCoercive`: a bilinear form is coercive
  if it bounds a positive multiple of the squared norm on the diagonal.
* Definition 6.2, `ElmanSilvesterWathen.Chapter06.IsContinuousBilinear`: a bilinear form is
  continuous if it is bounded by a positive multiple of the product of the norms.
* Equation (6.14) identifies symmetric convection with the normal wind weighted
  by the two Sobolev traces. Zero Dirichlet trace of the test leaves just the Neumann part.
* Equation (6.17) gives coercivity on the homogeneous trace space. The mixed
  well-posedness theorem uses the same trace for the essential data and the tests.
  Bounded connected $C^1$ domains and convex triangulated planar domains have
  the required trace, smooth density and compact embedding.

## Deviations from the source

* **Definitions 6.1 and 6.2 and continuity of the load** (generalization). The
  bounds are stated on real normed spaces.
* **Weak solvability** (generalization). The bounded Dirichlet trace has an admissible
  lift, and coercivity is posed in the full Sobolev norm on its kernel.
* **Equation (6.14)** (reading). The wind is continuous up to the boundary and
  its interior derivative extends continuously there. The full-boundary formula
  retains the divergence term. The outflow contribution is nonnegative, and
  may vanish even when the normal wind is positive on part of the boundary.
* **Equation (6.17)** (reading). For the full $H^1$ norm the coercivity constant
  is $\epsilon/C^2$, where $C$ is the mixed Poincaré–Friedrichs constant of
  Proposition 1.6 for the domain and the essential boundary part.

## Not formalized

* The geometric hypotheses for general bounded Lipschitz domains.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace ElmanSilvesterWathen.Chapter06

section Bilinear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Definition 6.1** of [elman2014finite]. A real bilinear form $a$ on a normed space is
**coercive** if there is a $\gamma>0$ such that $\gamma\|u\|^2\le a(u,u)$ for all $u$.

**Generalization.** The definition uses a normed space. The source takes a Hilbert space. -/
def IsCoercive (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  ∃ γ > 0, ∀ u, γ * ‖u‖ ^ 2 ≤ a u u

/-- **Definition 6.2** of [elman2014finite]. A real bilinear form $a$ on a normed space is
**continuous** if some $\Gamma>0$ satisfies $a(u,v)\le\Gamma\|u\|\|v\|$ for all $u,v$.

**Generalization.** The definition uses a normed space. The source takes a Hilbert space. -/
def IsContinuousBilinear (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  ∃ Γ > 0, ∀ u v, a u v ≤ Γ * ‖u‖ * ‖v‖

/-- **Section 6.2** of [elman2014finite], continuity of the load. A real linear functional
$\ell$ is **continuous** if some $\Lambda$ satisfies $\ell(v)\le\Lambda\|v\|$ for all $v$.

**Generalization.** The definition uses a normed space. The source takes a Hilbert space. -/
def IsContinuousLoad (ℓ : V →ₗ[ℝ] ℝ) : Prop :=
  ∃ Λ : ℝ, ∀ v, ℓ v ≤ Λ * ‖v‖

/-- The one-sided bilinear bound is equivalent to the absolute-value bound. -/
theorem isContinuousBilinear_iff_abs_le (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    IsContinuousBilinear a ↔ ∃ Γ > 0, ∀ u v, |a u v| ≤ Γ * ‖u‖ * ‖v‖ := by
  constructor
  · rintro ⟨Γ, hΓ, ha⟩
    refine ⟨Γ, hΓ, fun u v => abs_le.mpr ⟨?_, ha u v⟩⟩
    exact neg_le.mp (by simpa using ha u (-v))
  · rintro ⟨Γ, hΓ, ha⟩
    exact ⟨Γ, hΓ, fun u v => (le_abs_self _).trans (ha u v)⟩

/-- The one-sided load bound is equivalent to an absolute-value bound with a nonnegative
constant. -/
theorem isContinuousLoad_iff_abs_le (ℓ : V →ₗ[ℝ] ℝ) :
    IsContinuousLoad ℓ ↔ ∃ Λ ≥ 0, ∀ v, |ℓ v| ≤ Λ * ‖v‖ := by
  constructor
  · rintro ⟨Λ, hℓ⟩
    refine ⟨max Λ 0, le_max_right _ _, fun v => abs_le.mpr ⟨?_, ?_⟩⟩
    · have hneg : -ℓ v ≤ Λ * ‖v‖ := by simpa using hℓ (-v)
      exact neg_le.mp (hneg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    · exact (hℓ v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rintro ⟨Λ, -, hℓ⟩
    exact ⟨Λ, fun v => (le_abs_self _).trans (hℓ v)⟩

/-- Continuity of a bilinear form in Definition 6.2 gives a continuous bilinear map. -/
noncomputable def IsContinuousBilinear.toContinuousLinearMap {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (ha : IsContinuousBilinear a) : V →L[ℝ] V →L[ℝ] ℝ :=
  a.mkContinuous₂ (isContinuousBilinear_iff_abs_le a |>.mp ha).choose
    (fun u v => by
      simpa only [Real.norm_eq_abs] using
        (isContinuousBilinear_iff_abs_le a |>.mp ha).choose_spec.2 u v)

/-- Bundling a continuous bilinear form preserves its values. -/
@[simp] theorem IsContinuousBilinear.toContinuousLinearMap_apply
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (ha : IsContinuousBilinear a) (u v : V) :
    ha.toContinuousLinearMap u v = a u v := rfl

/-- The load bound in Section 6.2 gives a continuous linear functional. -/
noncomputable def IsContinuousLoad.toContinuousLinearMap {ℓ : V →ₗ[ℝ] ℝ}
    (hℓ : IsContinuousLoad ℓ) : V →L[ℝ] ℝ :=
  ℓ.mkContinuous (isContinuousLoad_iff_abs_le ℓ |>.mp hℓ).choose
    (fun v => by
      simpa only [Real.norm_eq_abs] using
        (isContinuousLoad_iff_abs_le ℓ |>.mp hℓ).choose_spec.2 v)

/-- Bundling a continuous load preserves its values. -/
@[simp] theorem IsContinuousLoad.toContinuousLinearMap_apply
    {ℓ : V →ₗ[ℝ] ℝ} (hℓ : IsContinuousLoad ℓ) (v : V) :
    hℓ.toContinuousLinearMap v = ℓ v := rfl

/-- Continuity in the sense of the load bound is equivalent to topological continuity. -/
theorem isContinuousLoad_iff_continuous (ℓ : V →ₗ[ℝ] ℝ) :
    IsContinuousLoad ℓ ↔ Continuous ℓ := by
  constructor
  · intro hℓ
    exact hℓ.toContinuousLinearMap.continuous
  · intro hℓ
    let L : V →L[ℝ] ℝ := ⟨ℓ, hℓ⟩
    refine (isContinuousLoad_iff_abs_le ℓ).mpr ⟨‖L‖, norm_nonneg _, fun v => ?_⟩
    change |L v| ≤ ‖L‖ * ‖v‖
    simpa only [Real.norm_eq_abs] using L.le_opNorm v

end Bilinear

/-- For a bounded real bilinear form on an inner product space, Definition 6.1 agrees
with the coercivity predicate on bounded sesquilinear forms. -/
theorem isCoercive_iff_sesqForm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : SesqForm ℝ V) :
    IsCoercive (ContinuousLinearMap.toLinearMap₁₂ a) ↔ a.IsCoercive :=
  Iff.rfl

/-- **Section 6.2** of [elman2014finite], the Lax–Milgram lemma. On a real Hilbert space,
a continuous coercive bilinear form $a$ and a continuous linear load $\ell$ determine a unique
$u$ with $a(u,v)=\ell(v)$ for every $v$. -/
theorem existsUnique_of_isCoercive {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ℓ : V →ₗ[ℝ] ℝ}
    (ha : IsCoercive a) (hcont : IsContinuousBilinear a) (hℓ : IsContinuousLoad ℓ) :
    ∃! u, ∀ v, a u v = ℓ v := by
  obtain ⟨γ, hγ, ha⟩ := ha
  let A : SesqForm ℝ V := hcont.toContinuousLinearMap
  exact A.laxMilgram hℓ.toContinuousLinearMap hγ ((A.isCoerciveWith_real_iff γ).mpr ha)

section ConformingGalerkin

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The conforming Galerkin problem (6.21) of [elman2014finite] on the affine space
obtained by adding a prescribed lift to the homogeneous discrete test space. -/
def IsConvectionDiffusionGalerkin (a : SesqForm ℝ V) (ℓ : V →L[ℝ] ℝ)
    (S : Submodule ℝ V) (lift u : V) : Prop :=
  u - lift ∈ S ∧ ∀ v ∈ S, a u v = ℓ v

end ConformingGalerkin

section Sobolev

open SobolevMultiIndex

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "H¹[" n "]" => SobolevEuclidean n 1 2
local notation "I₂[" n "]" =>
  fnL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin n) ℝ)) 1 2

variable {n : ℕ}

set_option autoImplicit false

variable (Ω : Opens E[n])

/-- The directional weak derivative $w\cdot\nabla u$ is an element of $L^2(\Omega)$ for
$w\in L^\infty(\Omega;\mathbb R^n)$ and $u\in H^1(\Omega)$. -/
noncomputable def windDerivative (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n]))) :
    H¹[n] Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E[n])) :=
  ((innerSL ℝ : E[n] →L[ℝ] E[n] →L[ℝ] ℝ).holderL (volume.restrict (Ω : Set E[n])) ⊤ 2 2 w).comp
    (SobolevEuclidean.gradFnL 2 Ω (Set.Subset.rfl : (Ω : Set E[n]) ⊆ (Ω : Set E[n])))

/-- The directional weak derivative agrees almost everywhere with the scalar product of the
wind and the weak gradient. -/
theorem coeFn_windDerivative (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n]))) (u : H¹[n] Ω) :
    ⇑(windDerivative Ω w u) =ᵐ[volume.restrict (Ω : Set E[n])] fun x => ⟪w x, gradFn u x⟫_ℝ := by
  exact ((innerSL ℝ : E[n] →L[ℝ] E[n] →L[ℝ] ℝ).coeFn_holder w
    (SobolevEuclidean.gradFnL 2 Ω (Set.Subset.rfl : (Ω : Set E[n]) ⊆ (Ω : Set E[n])) u)).trans
      ((SobolevEuclidean.coeFn_gradFnL (p := 2) (Ω := Ω)
        (Set.Subset.rfl : (Ω : Set E[n]) ⊆ (Ω : Set E[n])) u).mono
          fun x hx => congrArg (fun y => ⟪w x, y⟫_ℝ) hx)

/-- **Equation (6.12)** of [elman2014finite]. The **convection form** on $H^1(\Omega)$ for
$w\in L^\infty(\Omega;\mathbb R^n)$ is $c(u,v)=\int_\Omega(w\cdot\nabla u)v$. -/
noncomputable def convectionForm (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n]))) :
    SesqForm ℝ (H¹[n] Ω) :=
  (((innerSL ℝ).comp (windDerivative Ω w)).flip.comp (I₂[n] Ω volume)).flip

/-- The convection form is the $L^2$ pairing of $w\cdot\nabla u$ with $v$. -/
theorem convectionForm_apply_inner
    (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n]))) (u v : H¹[n] Ω) :
    convectionForm Ω w u v = ⟪windDerivative Ω w u, I₂[n] Ω volume v⟫_ℝ := rfl

/-- The convection form is the integral of $(w\cdot\nabla u)v$ over $\Omega$. -/
theorem convectionForm_apply (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n]))) (u v : H¹[n] Ω) :
    convectionForm Ω w u v = ∫ x in (Ω : Set E[n]), ⟪w x, gradFn u x⟫_ℝ * fn v x := by
  rw [convectionForm_apply_inner, L2.inner_eq_integral_mul]
  exact integral_congr_ae ((coeFn_windDerivative Ω w u).mono fun x hx => by
    simp only [hx, fnL_apply])

section BoundaryFlux

variable {Ω} {B : BoundaryData Ω}

private theorem memLp_top_of_continuousOn_closure {F : Type*} [NormedAddCommGroup F]
    (B : BoundaryData Ω) {f : E[n] → F}
    (hf : ContinuousOn f (closure (Ω : Set E[n]))) :
    MemLp f ⊤ (volume.restrict (Ω : Set E[n])) := by
  let := B.isFiniteMeasure_volume_restrict
  obtain ⟨C, hC⟩ := B.isBounded.isCompact_closure.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) C
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx))

/-- The essentially bounded volume wind represented by a field continuous up to the boundary. -/
noncomputable def closureWindLp (B : BoundaryData Ω) {W : E[n] → E[n]}
    (hW : ContinuousOn W (closure (Ω : Set E[n]))) :
    Lp E[n] ⊤ (volume.restrict (Ω : Set E[n])) :=
  (memLp_top_of_continuousOn_closure B hW).toLp W

/-- The volume representative of the wind agrees almost everywhere with the original field. -/
theorem coeFn_closureWindLp (B : BoundaryData Ω) {W : E[n] → E[n]}
    (hW : ContinuousOn W (closure (Ω : Set E[n]))) :
    ⇑(closureWindLp B hW) =ᵐ[volume.restrict (Ω : Set E[n])] W :=
  MemLp.coeFn_toLp (memLp_top_of_continuousOn_closure B hW)

/-- The outward normal component of a closure-continuous wind is essentially bounded on
the surface, even when the unit normal is only almost everywhere defined. -/
theorem memLp_normalWind (B : BoundaryData Ω) {W : E[n] → E[n]}
    (hW : ContinuousOn W (closure (Ω : Set E[n]))) :
    MemLp (fun x => ⟪W x, B.ν x⟫_ℝ) ⊤ B.σ := by
  have hWB := B.memLp_of_continuousOn hW ⊤
  refine hWB.of_le (hWB.aestronglyMeasurable.inner B.aestronglyMeasurable_ν) ?_
  filter_upwards [B.ae_norm_ν] with x hx
  rw [Real.norm_eq_abs]
  simpa only [hx, mul_one] using abs_real_inner_le_norm (W x) (B.ν x)

/-- The normal flux is determined by the volume wind among continuous
representatives on the closure. -/
theorem normalWind_ae_eq_of_volume_ae_eq (B : BoundaryData Ω) {W Z : E[n] → E[n]}
    (hW : ContinuousOn W (closure (Ω : Set E[n])))
    (hZ : ContinuousOn Z (closure (Ω : Set E[n])))
    (h : W =ᵐ[volume.restrict (Ω : Set E[n])] Z) :
    (fun x => ⟪W x, B.ν x⟫_ℝ) =ᵐ[B.σ] fun x => ⟪Z x, B.ν x⟫_ℝ :=
  B.ae_mem_frontier.mono fun x hx =>
    congrArg (fun w => ⟪w, B.ν x⟫_ℝ)
      (hW.eqOn_closure_of_ae_eq Ω.isOpen hZ h (frontier_subset_closure hx))

private theorem memLp_divWind (B : BoundaryData Ω) {W : E[n] → E[n]}
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set E[n])) :
    MemLp (EuclideanSpace.div W) ⊤ (volume.restrict (Ω : Set E[n])) := by
  obtain ⟨_, _, G, hG, hEq⟩ := contDiffOnClosure_one_iff.mp hW
  let D (x : E[n]) := ∑ i : Fin n, G x (EuclideanSpace.single i 1) i
  have hD : ContinuousOn D (closure (Ω : Set E[n])) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (hG.clm_apply continuousOn_const)
  refine (memLp_top_of_continuousOn_closure B hD).ae_eq ?_
  exact (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => by
    simp only [D, EuclideanSpace.div, hEq hx]

private theorem continuous_weightedL2_integral {σ : Measure E[n]} {q : E[n] → ℝ}
    (hq : MemLp q ⊤ σ) :
    Continuous (fun z : Lp ℝ 2 σ × Lp ℝ 2 σ => ∫ x, q x * z.1 x * z.2 x ∂σ) := by
  let M := (ContinuousLinearMap.mul ℝ ℝ).holderL σ ⊤ 2 2 (hq.toLp q)
  have hc := (continuous_integral_mul_prod (μ := σ) 2 2).comp
    ((M.continuous.comp continuous_fst).prodMk continuous_snd)
  refine hc.congr fun z => integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hq.toLp q) z.1,
    MemLp.coeFn_toLp hq] with x hx hxq
  simp [M, hx, hxq]

private theorem gradFn_ae_eq_gradient {u : H¹[n] Ω} {U : E[n] → ℝ}
    (hU : ContDiffOn ℝ 1 U (Ω : Set E[n])) (hu : fn u =ᵐ[volume.restrict (Ω : Set E[n])] U) :
    gradFn u =ᵐ[volume.restrict (Ω : Set E[n])] gradient U := by
  filter_upwards [ae_all_iff.2 (fun i : Fin n =>
    Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω hU hu i)] with x hx
  ext i
  rw [gradFn_apply, hx i]
  calc
    _ = ⟪gradient U x, EuclideanSpace.single i 1⟫_ℝ := inner_gradient_left.symm
    _ = _ := by rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]

private theorem integral_div_smul_product (B : BoundaryData Ω) {W : E[n] → E[n]}
    (hW₀ : ContinuousOn W (closure (Ω : Set E[n])))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set E[n])) {U V : E[n] → ℝ}
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) :
    (∫ x in (Ω : Set E[n]), ⟪W x, gradient U x⟫_ℝ * V x) +
      (∫ x in (Ω : Set E[n]), ⟪W x, gradient V x⟫_ℝ * U x) +
      (∫ x in (Ω : Set E[n]), EuclideanSpace.div W x * U x * V x) =
        ∫ x, U x * V x * ⟪W x, B.ν x⟫_ℝ ∂B.σ := by
  let F (x : E[n]) := (U x * V x) • W x
  have hF : ContDiffOnClosure ℝ 1 F (Ω : Set E[n]) :=
    ((hU.mul hV).contDiffOn.contDiffOnClosure Ω.isOpen).smul Ω.isOpen hW
  have hFc : ContinuousOn F (closure (Ω : Set E[n])) :=
    (hU.continuous.mul hV.continuous).continuousOn.smul hW₀
  have hGauss := B.integral_div_eq F hFc hF
  have hc (f : E[n] → ℝ) (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
    (InnerProductSpace.toDualReal E[n]).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hI₁ : IntegrableOn (fun x => ⟪W x, gradient U x⟫_ℝ * V x) (Ω : Set E[n]) :=
    B.integrableOn_of_continuousOn
    ((hW₀.inner (hc U hU).continuousOn).mul hV.continuous.continuousOn)
  have hI₂ : IntegrableOn (fun x => ⟪W x, gradient V x⟫_ℝ * U x) (Ω : Set E[n]) :=
    B.integrableOn_of_continuousOn
    ((hW₀.inner (hc V hV).continuousOn).mul hU.continuous.continuousOn)
  have hUV := memLp_top_of_continuousOn_closure B (hU.continuous.mul hV.continuous).continuousOn
  let := B.isFiniteMeasure_volume_restrict
  have hI₃ : IntegrableOn (fun x => EuclideanSpace.div W x * U x * V x) (Ω : Set E[n]) :=
    ((memLp_divWind B hW).integrable_mul
      ((hUV.mono_exponent (by simp : (1 : ℝ≥0∞) ≤ ⊤)))).congr
        (.of_forall fun x => (mul_assoc _ _ _).symm)
  calc
    _ = ∫ x in (Ω : Set E[n]), ⟪W x, gradient U x⟫_ℝ * V x +
        ⟪W x, gradient V x⟫_ℝ * U x + EuclideanSpace.div W x * U x * V x := by
      symm
      simpa only [Pi.add_apply] using (integral_add (hI₁.add hI₂) hI₃).trans
        (congrArg (· + ∫ x in (Ω : Set E[n]), EuclideanSpace.div W x * U x * V x)
          (integral_add hI₁ hI₂))
    _ = ∫ x in (Ω : Set E[n]), EuclideanSpace.div F x := by
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx => ?_
      have hu := hU.differentiable one_ne_zero x
      have hv := hV.differentiable one_ne_zero x
      have hw := (hW.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (Ω.isOpen.mem_nhds hx)
      change _ = EuclideanSpace.div (fun y => (U y * V y) • W y) x
      have hUVx : DifferentiableAt ℝ (fun y => U y * V y) x := hu.mul hv
      rw [EuclideanSpace.div_smul_fun hUVx hw, inner_gradient_left, fderiv_fun_mul hu hv]
      simp only [inner_gradient_right, conj_trivial, add_apply, smul_apply, smul_eq_mul]
      ring
    _ = _ := by
      rw [hGauss]
      exact integral_congr_ae (.of_forall fun x => by simp [F, real_inner_smul_left])

/-- Convection Green identity for $H^1$ functions and a wind of class $C^1$ up to the
boundary. The volume divergence term is retained, and the normal flux uses the actual
Sobolev traces. Density is required for the two $H^1$ factors, without any homogeneous
boundary condition on the approximants. -/
theorem convectionForm_green (B : BoundaryData Ω) (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    {W : E[n] → E[n]} (hW₀ : ContinuousOn W (closure (Ω : Set E[n])))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set E[n])) (u v : H¹[n] Ω) :
    convectionForm Ω (closureWindLp B hW₀) u v +
      convectionForm Ω (closureWindLp B hW₀) v u +
      (∫ x in (Ω : Set E[n]), EuclideanSpace.div W x * fn u x * fn v x) =
        ∫ x, (T.traceL 2 ENNReal.ofNat_ne_top u : E[n] → ℝ) x *
          (T.traceL 2 ENNReal.ofNat_ne_top v : E[n] → ℝ) x * ⟪W x, B.ν x⟫_ℝ ∂B.σ := by
  let w := closureWindLp B hW₀
  let t := T.traceL 2 ENNReal.ofNat_ne_top
  let divTerm (a b : H¹[n] Ω) :=
    ∫ x in (Ω : Set E[n]), EuclideanSpace.div W x * fn a x * fn b x
  let flux (a b : H¹[n] Ω) :=
    ∫ x, (t a : E[n] → ℝ) x * (t b : E[n] → ℝ) x * ⟪W x, B.ν x⟫_ℝ ∂B.σ
  change convectionForm Ω w u v + convectionForm Ω w v u + divTerm u v = flux u v
  refine (hd.dense_smoothRestrictions.prod hd.dense_smoothRestrictions).induction
    (P := fun z : H¹[n] Ω × H¹[n] Ω =>
      convectionForm Ω w z.1 z.2 + convectionForm Ω w z.2 z.1 + divTerm z.1 z.2 =
        flux z.1 z.2) ?_ ?_ (u, v)
  · rintro ⟨a, b⟩ ⟨⟨U, hU, _, ha⟩, ⟨V, hV, _, hb⟩⟩
    have hU₁ : ContDiff ℝ 1 U := hU.of_le (by simp)
    have hV₁ : ContDiff ℝ 1 V := hV.of_le (by simp)
    have hw := coeFn_closureWindLp B hW₀
    have hConv {a b : H¹[n] Ω} {U V : E[n] → ℝ} (hU : ContDiff ℝ 1 U)
        (ha : fn a =ᵐ[volume.restrict (Ω : Set E[n])] U)
        (hb : fn b =ᵐ[volume.restrict (Ω : Set E[n])] V) :
        convectionForm Ω w a b =
          ∫ x in (Ω : Set E[n]), ⟪W x, gradient U x⟫_ℝ * V x := by
      rw [convectionForm_apply]
      exact integral_congr_ae (by
        filter_upwards [hw, gradFn_ae_eq_gradient hU.contDiffOn ha, hb] with x hwx hg hx
        rw [show w x = W x from hwx, hg, hx])
    change convectionForm Ω w a b + convectionForm Ω w b a + divTerm a b = flux a b
    rw [hConv hU₁ ha hb, hConv hV₁ hb ha]
    have hdiv : divTerm a b = ∫ x in (Ω : Set E[n]), EuclideanSpace.div W x * U x * V x :=
      integral_congr_ae (by filter_upwards [ha, hb] with x ha hb; rw [ha, hb])
    have hflux : flux a b = ∫ x, U x * V x * ⟪W x, B.ν x⟫_ℝ ∂B.σ :=
      integral_congr_ae (by
        filter_upwards [T.traceL_ae_eq 2 ENNReal.ofNat_ne_top a U ha hU₁.continuous.continuousOn,
          T.traceL_ae_eq 2 ENNReal.ofNat_ne_top b V hb hV₁.continuous.continuousOn] with x hax hbx
        rw [show t a x = U x from hax, show t b x = V x from hbx])
    rw [hdiv, hflux]
    exact integral_div_smul_product B hW₀ hW hU₁ hV₁
  · apply isClosed_eq
    · apply Continuous.add
      · exact (((convectionForm Ω w).continuous.comp continuous_fst).clm_apply
          continuous_snd).add (((convectionForm Ω w).continuous.comp continuous_snd).clm_apply
          continuous_fst)
      · exact (continuous_weightedL2_integral (memLp_divWind B hW)).comp
          (((I₂[n] Ω volume).continuous.comp continuous_fst).prodMk
            ((I₂[n] Ω volume).continuous.comp continuous_snd))
    · refine ((continuous_weightedL2_integral (memLp_normalWind B hW₀)).comp
        ((t.continuous.comp continuous_fst).prodMk (t.continuous.comp continuous_snd))).congr ?_
      intro z
      exact integral_congr_ae (.of_forall fun x => by dsimp [flux]; ring)

/-- An essentially bounded volume wind has weak divergence $d$ and weak normal
trace $g$ if its Green identity holds against smooth scalar restrictions.
The volume and boundary data are both essentially bounded. -/
def HasWeakWindNormalTrace (B : BoundaryData Ω)
    (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n])))
    (d : Lp ℝ ⊤ (volume.restrict (Ω : Set E[n]))) (g : Lp ℝ ⊤ B.σ) : Prop :=
  ∀ φ : E[n] → ℝ, ContDiff ℝ 1 φ →
    (∫ x in (Ω : Set E[n]), ⟪w x, gradient φ x⟫_ℝ) +
      (∫ x in (Ω : Set E[n]), d x * φ x) = ∫ x, g x * φ x ∂B.σ

private theorem integrable_windDerivative_mul (Ω : Opens E[n])
    (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n]))) (u v : H¹[n] Ω) :
    Integrable (fun x => ⟪w x, gradFn u x⟫_ℝ * fn v x)
      (volume.restrict (Ω : Set E[n])) := by
  have hinner : MemLp (fun x => ⟪w x, gradFn u x⟫_ℝ) 2 (volume.restrict (Ω : Set E[n])) :=
    (Lp.memLp (windDerivative Ω w u)).ae_eq (coeFn_windDerivative Ω w u)
  exact hinner.integrable_mul (Lp.memLp (I₂[n] Ω volume v))

private theorem integrable_weightedL2_product {σ : Measure E[n]}
    (q : Lp ℝ ⊤ σ) (u v : Lp ℝ 2 σ) :
    Integrable (fun x => q x * u x * v x) σ := by
  have huv : MemLp (fun x => u x * v x) 1 σ := (Lp.memLp u).fun_mul (Lp.memLp v)
  exact ((Lp.memLp q).integrable_mul huv).congr (.of_forall fun x => (mul_assoc _ _ _).symm)

/-- All four convection Green terms with bounded wind, divergence and
normal trace are absolutely integrable on their respective measures. -/
theorem convectionForm_green_weakWind_integrable (B : BoundaryData Ω) (T : B.TraceFamily)
    (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n])))
    (d : Lp ℝ ⊤ (volume.restrict (Ω : Set E[n]))) (g : Lp ℝ ⊤ B.σ)
    (u v : H¹[n] Ω) :
    let μ := volume.restrict (Ω : Set E[n])
    let t := T.traceL 2 ENNReal.ofNat_ne_top
    Integrable (fun x => ⟪w x, gradFn u x⟫_ℝ * fn v x) μ ∧
      Integrable (fun x => ⟪w x, gradFn v x⟫_ℝ * fn u x) μ ∧
      Integrable (fun x => d x * fn u x * fn v x) μ ∧
      Integrable (fun x => g x * t u x * t v x) B.σ :=
  ⟨integrable_windDerivative_mul Ω w u v, integrable_windDerivative_mul Ω w v u,
    integrable_weightedL2_product d (I₂[n] Ω volume u) (I₂[n] Ω volume v),
    integrable_weightedL2_product g _ _⟩

/-- Green's identity (6.14) for an essentially bounded wind specified by
its weak divergence and normal trace. The products on both measures are
integrable, and the trace factors are those of the H¹ trial functions. -/
theorem convectionForm_green_weakWind (B : BoundaryData Ω) (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    {w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n]))}
    {d : Lp ℝ ⊤ (volume.restrict (Ω : Set E[n]))} {g : Lp ℝ ⊤ B.σ}
    (hw : HasWeakWindNormalTrace B w d g) (u v : H¹[n] Ω) :
    convectionForm Ω w u v + convectionForm Ω w v u +
      (∫ x in (Ω : Set E[n]), d x * fn u x * fn v x) =
        ∫ x, g x * T.traceL 2 ENNReal.ofNat_ne_top u x *
          T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ := by
  let μ := volume.restrict (Ω : Set E[n])
  let t := T.traceL 2 ENNReal.ofNat_ne_top
  let dt (a b : H¹[n] Ω) := ∫ x, d x * fn a x * fn b x ∂μ
  let ft (a b : H¹[n] Ω) := ∫ x, g x * t a x * t b x ∂B.σ
  change convectionForm Ω w u v + convectionForm Ω w v u + dt u v = ft u v
  refine (hd.dense_smoothRestrictions.prod hd.dense_smoothRestrictions).induction
    (P := fun z : H¹[n] Ω × H¹[n] Ω =>
      convectionForm Ω w z.1 z.2 + convectionForm Ω w z.2 z.1 + dt z.1 z.2 = ft z.1 z.2)
    ?_ ?_ (u,v)
  · rintro ⟨a,b⟩ ⟨⟨f, hf, _, ha⟩, ⟨h, hh, _, hb⟩⟩
    have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
    have hh₁ : ContDiff ℝ 1 h := hh.of_le (by simp)
    have hφ : ContDiff ℝ 1 (fun x => f x * h x) := hf₁.mul hh₁
    have hGreen := hw (fun x => f x * h x) hφ
    let A (x : E[n]) := ⟪w x, gradFn a x⟫_ℝ * fn b x
    let C (x : E[n]) := ⟪w x, gradFn b x⟫_ℝ * fn a x
    have hv : (∫ x, ⟪w x, gradient (fun y => f y * h y) x⟫_ℝ ∂μ) =
        (∫ x, A x ∂μ) + ∫ x, C x ∂μ := by
      rw [← integral_add (integrable_windDerivative_mul Ω w a b)
        (integrable_windDerivative_mul Ω w b a)]
      apply integral_congr_ae
      filter_upwards [ha, hb, gradFn_ae_eq_gradient hf₁.contDiffOn ha,
        gradFn_ae_eq_gradient hh₁.contDiffOn hb] with x hax hbx hfa hhb
      change ⟪w x, gradient (fun y => f y * h y) x⟫_ℝ = A x + C x
      rw [inner_gradient_right, fderiv_fun_mul (hf₁.differentiable one_ne_zero x)
        (hh₁.differentiable one_ne_zero x)]
      simp only [A, C, hax, hbx, hfa, hhb, inner_gradient_right, conj_trivial, add_apply,
        smul_apply, smul_eq_mul]
      ring
    have hdt : (∫ x, d x * (f x * h x) ∂μ) = dt a b := by
      apply integral_congr_ae
      filter_upwards [ha, hb] with x ha' hb'
      rw [ha', hb', mul_assoc]
    have hft : (∫ x, g x * (f x * h x) ∂B.σ) = ft a b := by
      apply integral_congr_ae
      filter_upwards [T.traceL_ae_eq 2 ENNReal.ofNat_ne_top a f ha hf₁.continuous.continuousOn,
        T.traceL_ae_eq 2 ENNReal.ofNat_ne_top b h hb hh₁.continuous.continuousOn]
        with x ha' hb'
      rw [show t a x = f x from ha', show t b x = h x from hb', mul_assoc]
    rw [hv, hdt, hft] at hGreen
    change convectionForm Ω w a b + convectionForm Ω w b a + dt a b = ft a b
    rw [convectionForm_apply, convectionForm_apply]
    exact hGreen
  · apply isClosed_eq
    · apply Continuous.add
      · exact (((convectionForm Ω w).continuous.comp continuous_fst).clm_apply
          continuous_snd).add (((convectionForm Ω w).continuous.comp continuous_snd).clm_apply
          continuous_fst)
      · exact (continuous_weightedL2_integral (Lp.memLp d)).comp
          (((I₂[n] Ω volume).continuous.comp continuous_fst).prodMk
            ((I₂[n] Ω volume).continuous.comp continuous_snd))
    · exact (continuous_weightedL2_integral (Lp.memLp g)).comp
        ((t.continuous.comp continuous_fst).prodMk (t.continuous.comp continuous_snd))

end BoundaryFlux

/-- **Equation (6.13)** of [elman2014finite]. The **convection–diffusion form** is
$a(u,v)=\epsilon\int_\Omega\nabla u\cdot\nabla v+c(u,v)$ on $H^1(\Omega)$. -/
noncomputable def convectionDiffusionForm (ε : ℝ)
    (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n]))) :
    SesqForm ℝ (H¹[n] Ω) :=
  ε • Elliptic.dirichletForm Ω + convectionForm Ω w

/-- The combined form evaluates to the sum of the diffusion and convection terms. -/
@[simp] theorem convectionDiffusionForm_apply (ε : ℝ)
    (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n]))) (u v : H¹[n] Ω) :
    convectionDiffusionForm Ω ε w u v = ε * Elliptic.dirichletForm Ω u v
      + convectionForm Ω w u v := rfl

private theorem norm_gradFnL_self (u : H¹[n] Ω) :
    ‖SobolevEuclidean.gradFnL 2 Ω (Set.Subset.rfl : (Ω : Set E[n]) ⊆ (Ω : Set E[n])) u‖ =
      gradNorm u := by
  apply (sq_eq_sq₀ (norm_nonneg _) (gradNorm_nonneg _)).mp
  have h := SobolevEuclidean.integral_norm_gradFn_rpow_eq (p := 2) (by norm_num)
    (Set.Subset.rfl : (Ω : Set E[n]) ⊆ (Ω : Set E[n])) u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [← h, ← Elliptic.dirichletForm_self_eq_gradNorm_sq, Elliptic.dirichletForm_apply]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [gradFn, pow_two]

/-- **Equation (6.18)** of [elman2014finite]. For $u,v\in H^1(\Omega)$ and essentially
bounded wind $w$, the convection term satisfies $|c(u,v)|\le\|w\|_\infty\|\nabla u\|_2\|v\|_2$. -/
theorem abs_convectionForm_le (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n]))) (u v : H¹[n] Ω) :
    |convectionForm Ω w u v| ≤ ‖w‖ * gradNorm u * ‖I₂[n] Ω volume v‖ := by
  rw [convectionForm_apply_inner]
  apply (abs_real_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold windDerivative
  rw [ContinuousLinearMap.comp_apply]
  calc
    _ ≤ ‖(innerSL ℝ : E[n] →L[ℝ] E[n] →L[ℝ] ℝ)‖ * ‖w‖ *
        ‖SobolevEuclidean.gradFnL 2 Ω (Set.Subset.rfl : (Ω : Set E[n]) ⊆ (Ω : Set E[n])) u‖ :=
      (innerSL ℝ).norm_holder_apply_apply_le _ _
    _ ≤ ‖w‖ * gradNorm u := by
      rw [norm_gradFnL_self]
      have h : ‖(innerSL ℝ : E[n] →L[ℝ]
          E[n] →L[ℝ] ℝ)‖ ≤ 1 := norm_innerSL_le ℝ
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (norm_nonneg w)) (gradNorm_nonneg u)

/-- **Equation (6.19)** of [elman2014finite]. Let $u,v\in H^1(\Omega)$, let the wind be
essentially bounded, and let $\epsilon\ge0$. If $\|v\|_2\le L\|\nabla v\|_2$, then
$|a(u,v)|\le(\epsilon+L\|w\|_\infty)\|\nabla u\|_2\|\nabla v\|_2$. -/
theorem convectionDiffusion_continuous {ε L : ℝ} (hε : 0 ≤ ε)
    (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n])))
    (u v : H¹[n] Ω) (hP : ‖I₂[n] Ω volume v‖ ≤ L * gradNorm v) :
    |convectionDiffusionForm Ω ε w u v| ≤ (ε + L * ‖w‖) * gradNorm u * gradNorm v := by
  rw [convectionDiffusionForm_apply]
  calc
    _ ≤ |ε * Elliptic.dirichletForm Ω u v| + |convectionForm Ω w u v| := abs_add_le _ _
    _ ≤ ε * (gradNorm u * gradNorm v) + ‖w‖ * gradNorm u * (L * gradNorm v) := by
      rw [abs_mul, abs_of_nonneg hε]
      exact add_le_add (mul_le_mul_of_nonneg_left (Elliptic.abs_dirichletForm_le Ω u v) hε)
        ((abs_convectionForm_le Ω w u v).trans
          (mul_le_mul_of_nonneg_left hP (mul_nonneg (norm_nonneg _) (gradNorm_nonneg _))))
    _ = _ := by ring

/-- **Equation (6.17)** of [elman2014finite], conditional on the boundary identity.
For $v\in H^1(\Omega)$ and essentially bounded wind $w$, if the symmetric convection
term $c(v,v)+c(v,v)$ equals a nonnegative flux $b$, then
$a(v,v)=\epsilon\|\nabla v\|_2^2+b/2\ge\epsilon\|\nabla v\|_2^2$.

**Reading.** The diagonal instance of (6.14) is an explicit hypothesis. In the
source, divergence-free wind and the normal trace identify $b$ as the boundary integral. -/
theorem convectionDiffusion_coercive_of_nonnegFlux (ε : ℝ)
    (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n])))
    (v : H¹[n] Ω) {b : ℝ} (hb : 0 ≤ b)
    (hflux : convectionForm Ω w v v + convectionForm Ω w v v = b) :
    convectionDiffusionForm Ω ε w v v = ε * gradNorm v ^ 2 + b / 2 ∧
      ε * gradNorm v ^ 2 ≤ convectionDiffusionForm Ω ε w v v := by
  rw [convectionDiffusionForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq]
  constructor <;> linarith

/-- **Equation (6.15)** of [elman2014finite]. For a bounded Neumann trace map $T_N$ into
$L^2(\Gamma_N)$, volume forcing $f\in L^2(\Omega)$ and normal derivative data
$g_N\in L^2(\Gamma_N)$, the **load** is
$\ell(v)=(f,v)_{L^2(\Omega)}+\epsilon(g_N,T_Nv)_{L^2(\Gamma_N)}$. -/
noncomputable def convectionDiffusionLoad {σN : Measure E[n]} (ε : ℝ)
    (traceN : H¹[n] Ω →L[ℝ] Lp ℝ 2 σN)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E[n]))) (gN : Lp ℝ 2 σN) :
    H¹[n] Ω →L[ℝ] ℝ :=
  Elliptic.load Ω f + ε • (innerSL ℝ gN).comp traceN

/-- The volume and Neumann contributions to the load are the two $L^2$ pairings. -/
@[simp] theorem convectionDiffusionLoad_apply {σN : Measure E[n]} (ε : ℝ)
    (traceN : H¹[n] Ω →L[ℝ] Lp ℝ 2 σN)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E[n]))) (gN : Lp ℝ 2 σN) (v : H¹[n] Ω) :
    convectionDiffusionLoad Ω ε traceN f gN v =
      ⟪f, I₂[n] Ω volume v⟫_ℝ + ε * ⟪gN, traceN v⟫_ℝ := rfl

/-- **Equation (6.20)** of [elman2014finite]. Let $v\in H^1(\Omega)$ satisfy
$\|v\|_{H^1}\le C_\Omega\|\nabla v\|_2$. If the Neumann trace $T_N$ has norm at most $C_T$ and
$\epsilon\ge0$, then $|\ell(v)|\le C_\Omega(\|f\|_2+\epsilon C_T\|g_N\|_2)\|\nabla v\|_2$. -/
theorem convectionDiffusionLoad_continuous {σN : Measure E[n]} {ε CΩ CT : ℝ} (hε : 0 ≤ ε)
    (traceN : H¹[n] Ω →L[ℝ] Lp ℝ 2 σN)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E[n]))) (gN : Lp ℝ 2 σN)
    (v : H¹[n] Ω) (hT : ‖traceN‖ ≤ CT) (hP : ‖v‖ ≤ CΩ * gradNorm v) :
    |convectionDiffusionLoad Ω ε traceN f gN v| ≤
      CΩ * (‖f‖ + ε * CT * ‖gN‖) * gradNorm v := by
  have hf : ‖I₂[n] Ω volume v‖ ≤ ‖v‖ := by
    exact norm_weakDeriv_le v 0
  have hg : ‖traceN v‖ ≤ CT * ‖v‖ :=
    (traceN.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have hCT : 0 ≤ CT := (norm_nonneg traceN).trans hT
  rw [convectionDiffusionLoad_apply]
  calc
    _ ≤ |⟪f, I₂[n] Ω volume v⟫_ℝ| + |ε * ⟪gN, traceN v⟫_ℝ| := abs_add_le _ _
    _ ≤ (‖f‖ + ε * CT * ‖gN‖) * ‖v‖ := by
      rw [abs_mul, abs_of_nonneg hε]
      have hle := add_le_add ((abs_real_inner_le_norm f _).trans
        (mul_le_mul_of_nonneg_left hf (norm_nonneg f)))
        (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm gN _).trans
          (mul_le_mul_of_nonneg_left hg (norm_nonneg gN))) hε)
      exact hle.trans_eq (by ring)
    _ ≤ (‖f‖ + ε * CT * ‖gN‖) * (CΩ * gradNorm v) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ = _ := by ring

/-- **Equations (6.11) and (6.16)** of [elman2014finite]. A **weak solution** has prescribed
Dirichlet trace $T_Du=g_D$ and satisfies $a(u,v)=\ell(v)$ for every $v$ with $T_Dv=0$.
Here $T_D$ is a bounded Dirichlet trace map on $H^1(\Omega)$, and $a$ and $\ell$ are a
bounded form and load on that space. -/
def IsWeakConvectionDiffusionSolutionForForm {σD : Measure E[n]}
    (traceD : H¹[n] Ω →L[ℝ] Lp ℝ 2 σD) (gD : Lp ℝ 2 σD)
    (a : SesqForm ℝ (H¹[n] Ω)) (ℓ : H¹[n] Ω →L[ℝ] ℝ) (u : H¹[n] Ω) : Prop :=
  traceD u = gD ∧ ∀ v, traceD v = 0 → a u v = ℓ v

/-- The weak formulation consists of the trace equality and the equation on the trace kernel. -/
theorem isWeakConvectionDiffusionSolutionForForm_iff {σD : Measure E[n]}
    (traceD : H¹[n] Ω →L[ℝ] Lp ℝ 2 σD) (gD : Lp ℝ 2 σD)
    (a : SesqForm ℝ (H¹[n] Ω)) (ℓ : H¹[n] Ω →L[ℝ] ℝ) (u : H¹[n] Ω) :
    IsWeakConvectionDiffusionSolutionForForm Ω traceD gD a ℓ u ↔
      traceD u = gD ∧ ∀ v : traceD.ker, a u v = ℓ v := by
  constructor
  · rintro ⟨hu, heq⟩
    exact ⟨hu, fun v => heq v v.property⟩
  · rintro ⟨hu, heq⟩
    exact ⟨hu, fun v hv => heq ⟨v, hv⟩⟩

/-- **Section 6.2** of [elman2014finite], weak solvability. A bounded form coercive on the
kernel of the bounded Dirichlet trace and a bounded load on $H^1(\Omega)$ give a unique weak
solution for any Dirichlet data with an $H^1$ lift.

**Generalization.** The source proves the homogeneous case with the gradient norm.
The statement allows nonzero data via an admissible lift and uses coercivity in the
equivalent $H^1$ norm on the trace kernel. -/
theorem existsUnique_weakConvectionDiffusionSolution_of_coercive {σD : Measure E[n]}
    (traceD : H¹[n] Ω →L[ℝ] Lp ℝ 2 σD) (gD : Lp ℝ 2 σD)
    (a : SesqForm ℝ (H¹[n] Ω)) (ℓ : H¹[n] Ω →L[ℝ] ℝ)
    {γ : ℝ} (hγ : 0 < γ) (ha : (a.restrict traceD.ker).IsCoerciveWith γ)
    (lift : H¹[n] Ω) (hlift : traceD lift = gD) :
    ∃! u : H¹[n] Ω, IsWeakConvectionDiffusionSolutionForForm Ω traceD gD a ℓ u := by
  let K := traceD.ker
  have : CompleteSpace K := traceD.isClosed_ker.completeSpace_coe
  let shifted := (ℓ - a lift).comp K.subtypeL
  obtain ⟨x, hx, huniq⟩ := (a.restrict K).laxMilgram shifted hγ ha
  have hx' (v : K) : a x v = ℓ v - a lift v := hx v
  refine ⟨lift + x, ⟨?_, ?_⟩, ?_⟩
  · rw [map_add, hlift, show traceD x = 0 from x.property, add_zero]
  · intro v hv
    have hv' := hx' ⟨v, hv⟩
    change a x v = _ at hv'
    simp only [map_add, add_apply]
    linarith
  · rintro y ⟨hy, heq⟩
    let z : K := ⟨y - lift, by change traceD (y - lift) = 0; rw [map_sub, hy, hlift, sub_self]⟩
    have hz : ∀ v : K, a.restrict K z v = shifted v := by
      intro v
      change a (y - lift) v = ℓ v - a lift v
      simp only [map_sub, sub_apply, heq v v.property]
    have he := congrArg Subtype.val (huniq z hz)
    change y - lift = (x : H¹[n] Ω) at he
    rw [← he]
    abel

/-- **Equations (6.11) and (6.16)** of [elman2014finite]. On a domain with a boundary
trace family, use the trace restricted to the Dirichlet part for the trial and test spaces.
The load uses the trace restricted to the complementary Neumann part. -/
def IsWeakConvectionDiffusionSolution {B : BoundaryData Ω} (T : B.TraceFamily)
    (ΓD : Set E[n]) (ε : ℝ) (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n])))
    (gD : Lp ℝ 2 (B.σ.restrict ΓD))
    (gN : Lp ℝ 2 (B.σ.restrict (frontier (Ω : Set E[n]) \ ΓD)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E[n]))) (u : H¹[n] Ω) : Prop :=
  let traceD := (Lp.restrictCLM ℝ ℝ 2 B.σ ΓD).comp (T.traceL 2 ENNReal.ofNat_ne_top)
  let traceN := (Lp.restrictCLM ℝ ℝ 2 B.σ (frontier (Ω : Set E[n]) \ ΓD)).comp
    (T.traceL 2 ENNReal.ofNat_ne_top)
  IsWeakConvectionDiffusionSolutionForForm Ω traceD gD
    (convectionDiffusionForm Ω ε w) (convectionDiffusionLoad Ω ε traceN f gN) u

section MixedBoundary

open ElmanSilvesterWathen.Chapter01

variable {Ω} {B : BoundaryData Ω}

private theorem integral_eq_neumann {ΓD : Set E[n]} (hΓD : MeasurableSet ΓD)
    {F : E[n] → ℝ} (hint : Integrable F B.σ) (hz : F =ᵐ[B.σ.restrict ΓD] 0) :
    (∫ x, F x ∂B.σ) = ∫ x in frontier (Ω : Set E[n]) \ ΓD, F x ∂B.σ := by
  have hD : (∫ x in ΓD, F x ∂B.σ) = 0 := by
    rw [← integral_zero (μ := B.σ.restrict ΓD) (α := E[n]) (G := ℝ)]
    exact integral_congr_ae hz
  have hN : B.σ.restrict ΓDᶜ = B.σ.restrict (frontier (Ω : Set E[n]) \ ΓD) := by
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem B.ae_mem_frontier]
    rw [Measure.restrict_restrict hΓD.compl, Set.inter_comm, Set.sdiff_eq]
  rw [← hN, ← integral_add_compl hΓD hint, hD, zero_add]

/-- **Equation (6.14)** of [elman2014finite]. For divergence-free wind and a test
function with zero Dirichlet trace, the symmetric convection form is the Neumann
boundary flux. Only one factor needs zero Dirichlet trace. -/
theorem convectionForm_symm (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    {W : E[n] → E[n]} (hW₀ : ContinuousOn W (closure (Ω : Set E[n])))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set E[n]))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (Ω : Set E[n])] 0)
    {ΓD : Set E[n]} (hΓD : MeasurableSet ΓD) (u v : H¹[n] Ω)
    (hv : poissonBoundaryTrace T ΓD v = 0) :
    convectionForm Ω (closureWindLp B hW₀) u v +
      convectionForm Ω (closureWindLp B hW₀) v u =
        ∫ x in frontier (Ω : Set E[n]) \ ΓD, (T.traceL 2 ENNReal.ofNat_ne_top u : E[n] → ℝ) x *
          (T.traceL 2 ENNReal.ofNat_ne_top v : E[n] → ℝ) x * ⟪W x, B.ν x⟫_ℝ ∂B.σ := by
  let tu := T.traceL 2 ENNReal.ofNat_ne_top u
  let tv := T.traceL 2 ENNReal.ofNat_ne_top v
  let q (x : E[n]) := ⟪W x, B.ν x⟫_ℝ
  let F (x : E[n]) := tu x * tv x * q x
  have h := convectionForm_green B T hd hW₀ hW u v
  have hvol : (∫ x in (Ω : Set E[n]), EuclideanSpace.div W x * fn u x * fn v x) = 0 := by
    rw [← integral_zero (μ := volume.restrict (Ω : Set E[n])) (α := E[n]) (G := ℝ)]
    exact integral_congr_ae (hdiv.mono fun x hx => by simp [hx])
  rw [hvol, add_zero] at h
  have hint : Integrable F B.σ :=
    ((memLp_normalWind B hW₀).integrable_mul
      (show MemLp (fun x => tu x * tv x) 1 B.σ from (Lp.memLp tu).mul (Lp.memLp tv))).congr
      (.of_forall fun x => by dsimp [F, q]; ring)
  have hzero := (poissonBoundaryTrace_ae_eq T ΓD v).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hv)
  have hz : F =ᵐ[B.σ.restrict ΓD] 0 :=
    hzero.mono fun x hx => by simp [F, show tv x = 0 from hx]
  exact h.trans (integral_eq_neumann hΓD hint hz)

/-- In the full Dirichlet problem the symmetric convection form vanishes. -/
theorem convectionForm_skew (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    {W : E[n] → E[n]} (hW₀ : ContinuousOn W (closure (Ω : Set E[n])))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set E[n]))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (Ω : Set E[n])] 0)
    (u v : H¹[n] Ω) (hv : poissonBoundaryTrace T (frontier (Ω : Set E[n])) v = 0) :
    convectionForm Ω (closureWindLp B hW₀) u v =
      -convectionForm Ω (closureWindLp B hW₀) v u := by
  apply eq_neg_of_add_eq_zero_left
  simpa using convectionForm_symm T hd hW₀ hW hdiv isClosed_frontier.measurableSet u v hv

/-- Homogeneous essential data force the Sobolev trace to vanish almost everywhere
on inflow when the essential part contains inflow almost everywhere. -/
theorem traceL_eq_zero_on_inflow (T : B.TraceFamily) {W : E[n] → E[n]} {ΓD : Set E[n]}
    (hΓD : MeasurableSet ΓD)
    (hin : ∀ᵐ x ∂B.σ, ⟪W x, B.ν x⟫_ℝ < 0 → x ∈ ΓD)
    (v : H¹[n] Ω) (hv : poissonBoundaryTrace T ΓD v = 0) :
    ∀ᵐ x ∂B.σ, ⟪W x, B.ν x⟫_ℝ < 0 → T.traceL 2 ENNReal.ofNat_ne_top v x = 0 := by
  have hzero := (poissonBoundaryTrace_ae_eq T ΓD v).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hv)
  filter_upwards [hin, (ae_restrict_iff' hΓD).mp hzero] with x hx hzx hxwind
  exact hzx (hx hxwind)

/-- If the Dirichlet boundary contains inflow almost everywhere, the outward
wind is nonnegative almost everywhere on the complementary Neumann part. -/
theorem normalWind_nonneg_neumann_of_inflow {W : E[n] → E[n]} {ΓD : Set E[n]}
    (hΓD : MeasurableSet ΓD)
    (hin : ∀ᵐ x ∂B.σ, ⟪W x, B.ν x⟫_ℝ < 0 → x ∈ ΓD) :
    ∀ᵐ x ∂B.σ.restrict (frontier (Ω : Set E[n]) \ ΓD), 0 ≤ ⟪W x, B.ν x⟫_ℝ := by
  let ΓN := frontier (Ω : Set E[n]) \ ΓD
  filter_upwards [ae_restrict_of_ae (s := ΓN) hin,
    ae_restrict_mem (isClosed_frontier.measurableSet.diff hΓD)] with x hx hxN
  exact le_of_not_gt fun h => (show x ∉ ΓD from hxN.2) (hx h)

/-- The convection–diffusion energy is the diffusive energy plus half of the
Neumann convection flux. The identity applies to tests with homogeneous
Dirichlet trace and places no sign restriction on the normal wind. -/
theorem convectionDiffusion_self_eq_gradNorm_sq_add_flux (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    {W : E[n] → E[n]} (hW₀ : ContinuousOn W (closure (Ω : Set E[n])))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set E[n]))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (Ω : Set E[n])] 0)
    {ΓD : Set E[n]} (hΓD : MeasurableSet ΓD)
    (ε : ℝ) (v : H¹[n] Ω) (hv : poissonBoundaryTrace T ΓD v = 0) :
    convectionDiffusionForm Ω ε (closureWindLp B hW₀) v v =
      ε * gradNorm v ^ 2 + (∫ x in frontier (Ω : Set E[n]) \ ΓD,
        (T.traceL 2 ENNReal.ofNat_ne_top v : E[n] → ℝ) x ^ 2 *
          ⟪W x, B.ν x⟫_ℝ ∂B.σ) / 2 := by
  rw [convectionDiffusionForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq]
  have h := convectionForm_symm T hd hW₀ hW hdiv hΓD v v hv
  simp only [pow_two]
  linarith only [h]

/-- **Equation (6.17)** of [elman2014finite]. With divergence-free wind, nonnegative
normal wind on the Neumann boundary, and zero Dirichlet trace, the convection–diffusion
form controls the gradient seminorm with constant $\epsilon$. -/
theorem convectionDiffusion_coercive (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    {W : E[n] → E[n]} (hW₀ : ContinuousOn W (closure (Ω : Set E[n])))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set E[n]))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (Ω : Set E[n])] 0)
    {ΓD : Set E[n]} (hΓD : MeasurableSet ΓD)
    (hN : ∀ᵐ x ∂B.σ.restrict (frontier (Ω : Set E[n]) \ ΓD), 0 ≤ ⟪W x, B.ν x⟫_ℝ)
    (ε : ℝ) (v : H¹[n] Ω) (hv : poissonBoundaryTrace T ΓD v = 0) :
    ε * gradNorm v ^ 2 ≤ convectionDiffusionForm Ω ε (closureWindLp B hW₀) v v := by
  rw [convectionDiffusion_self_eq_gradNorm_sq_add_flux T hd hW₀ hW hdiv hΓD ε v hv]
  apply le_add_of_nonneg_right
  exact div_nonneg
    (integral_nonneg_of_ae (hN.mono fun x hx => mul_nonneg (sq_nonneg _) hx)) (by norm_num)

/-- In the full Dirichlet case the convection–diffusion energy is exactly the
diffusion energy. -/
theorem convectionDiffusion_self_eq_of_fullDirichlet (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    {W : E[n] → E[n]} (hW₀ : ContinuousOn W (closure (Ω : Set E[n])))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set E[n]))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (Ω : Set E[n])] 0)
    (ε : ℝ) (v : H¹[n] Ω) (hv : poissonBoundaryTrace T (frontier (Ω : Set E[n])) v = 0) :
    convectionDiffusionForm Ω ε (closureWindLp B hW₀) v v = ε * gradNorm v ^ 2 := by
  rw [convectionDiffusionForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq]
  have h := convectionForm_skew T hd hW₀ hW hdiv v v hv
  linarith

/-- The $H^1$ coercivity constant is $\epsilon/C^2$ when the mixed
Poincaré–Friedrichs inequality has constant $C$. -/
theorem convectionDiffusion_isCoerciveWith (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    {W : E[n] → E[n]} (hW₀ : ContinuousOn W (closure (Ω : Set E[n])))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set E[n]))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (Ω : Set E[n])] 0)
    {ΓD : Set E[n]} (hΓD : MeasurableSet ΓD)
    (hN : ∀ᵐ x ∂B.σ.restrict (frontier (Ω : Set E[n]) \ ΓD), 0 ≤ ⟪W x, B.ν x⟫_ℝ)
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 < C)
    (hP : ∀ v : (poissonBoundaryTrace T ΓD).ker, ‖(v : H¹[n] Ω)‖ ≤ C * gradNorm (v : H¹[n] Ω)) :
    ((convectionDiffusionForm Ω ε (closureWindLp B hW₀)).restrict
      (poissonBoundaryTrace T ΓD).ker).IsCoerciveWith (ε / C ^ 2) := by
  intro v
  change ε / C ^ 2 * ‖(v : H¹[n] Ω)‖ ^ 2 ≤
    convectionDiffusionForm Ω ε (closureWindLp B hW₀) v v
  have hs := pow_le_pow_left₀ (norm_nonneg (v : H¹[n] Ω)) (hP v) 2
  have hm := mul_le_mul_of_nonneg_left hs (div_nonneg hε (sq_nonneg C))
  have he : ε / C ^ 2 * (C * gradNorm (v : H¹[n] Ω)) ^ 2 =
      ε * gradNorm (v : H¹[n] Ω) ^ 2 := by
    field_simp [hC.ne']
  rw [he] at hm
  exact hm.trans (convectionDiffusion_coercive T hd hW₀ hW hdiv hΓD hN ε v v.property)

/-- **Section 6.2** of [elman2014finite]. On a connected domain with smooth density,
boundary traces and compact $H^1$ inclusion into $L^2$, positive diffusivity and
Dirichlet conditions on inflow give a unique weak solution for data with a Dirichlet
lift. The Dirichlet part must have positive surface measure. -/
theorem existsUnique_weakConvectionDiffusionSolution (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    (hΩ : IsPreconnected (Ω : Set E[n]))
    (hcompact : IsCompactEmbedding (I₂[n] Ω volume).toLinearMap)
    {W : E[n] → E[n]} (hW₀ : ContinuousOn W (closure (Ω : Set E[n])))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set E[n]))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (Ω : Set E[n])] 0)
    {ΓD : Set E[n]} (hΓD : MeasurableSet ΓD) (hσ : B.σ ΓD ≠ 0)
    (hin : ∀ᵐ x ∂B.σ, ⟪W x, B.ν x⟫_ℝ < 0 → x ∈ ΓD)
    {ε : ℝ} (hε : 0 < ε)
    (gD : Lp ℝ 2 (B.σ.restrict ΓD))
    (gN : Lp ℝ 2 (B.σ.restrict (frontier (Ω : Set E[n]) \ ΓD)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E[n])))
    (lift : H¹[n] Ω) (hlift : poissonBoundaryTrace T ΓD lift = gD) :
    ∃! u : H¹[n] Ω,
      IsWeakConvectionDiffusionSolution Ω T ΓD ε (closureWindLp B hW₀) gD gN f u := by
  obtain ⟨C, hC, hP⟩ := proposition_1_6 T hσ hΩ hcompact
  have hN := normalWind_nonneg_neumann_of_inflow (B := B) hΓD hin
  have hc := convectionDiffusion_isCoerciveWith T hd hW₀ hW hdiv hΓD hN hε.le hC
    fun v => (hP v v.property).2
  exact existsUnique_weakConvectionDiffusionSolution_of_coercive Ω (poissonBoundaryTrace T ΓD) gD _
    (convectionDiffusionLoad Ω ε (poissonBoundaryTrace T (frontier (Ω : Set E[n]) \ ΓD)) f gN)
    (div_pos hε (sq_pos_of_pos hC)) hc lift hlift

local notation "H₁[" Ω "]" =>
  SobolevMultiIndex.toLowerOrderL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin _) ℝ))
    2 Ω volume (by decide : (1 : ℕ) ≤ 2)

set_option maxHeartbeats 800000 in
-- Identifying the Sobolev-order reduction with the Chapter 1 pairing requires unfolding.
/-- **Equation (6.11)** of [elman2014finite] follows from the strong equation in
$L^2$ for an $H^2$ trial with the prescribed Dirichlet and normal derivative
traces. This direction needs no sign condition on the wind. -/
theorem weakConvectionDiffusionOfH2 (T : B.TraceFamily) {ΓD : Set E[n]} (hΓD : MeasurableSet ΓD)
    (ε : ℝ) (w : Lp E[n] ⊤ (volume.restrict (Ω : Set E[n]))) (u : SobolevEuclidean n 2 2 Ω)
    {gD : Lp ℝ 2 (B.σ.restrict ΓD)}
    {gN : Lp ℝ 2 (B.σ.restrict (frontier (Ω : Set E[n]) \ ΓD))}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E[n]))}
    (hgD : poissonBoundaryTrace T ΓD (H₁[Ω] u) = gD)
    (hgN : T.normalTrace u =ᵐ[B.σ.restrict (frontier (Ω : Set E[n]) \ ΓD)] gN)
    (hf : f = ε • (-sobolevLaplacianL Ω u) + windDerivative Ω w (H₁[Ω] u)) :
    IsWeakConvectionDiffusionSolution Ω T ΓD ε w gD gN f (H₁[Ω] u) := by
  let ΓN := frontier (Ω : Set E[n]) \ ΓD
  change IsWeakConvectionDiffusionSolutionForForm Ω (poissonBoundaryTrace T ΓD) gD
    (convectionDiffusionForm Ω ε w) (convectionDiffusionLoad Ω ε (poissonBoundaryTrace T ΓN) f gN) _
  refine ⟨hgD, fun v hv => ?_⟩
  let q := (T.memLp_normalTrace u).toLp (T.normalTrace u)
  let t := T.traceL 2 ENNReal.ofNat_ne_top v
  have h := greenPoisson_h2 T u v
  rw [poissonWeakLoad_apply] at h
  have hboundary : ⟪q, t⟫_ℝ = ⟪gN, poissonBoundaryTrace T ΓN v⟫_ℝ := by
    rw [L2.inner_eq_integral_mul, L2.inner_eq_integral_mul]
    have hint : Integrable (fun x => q x * t x) B.σ :=
      (Lp.memLp q).integrable_mul (Lp.memLp t)
    have hz := (poissonBoundaryTrace_ae_eq T ΓD v).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hv)
    have heq := integral_eq_neumann hΓD hint (hz.mono fun x hx => by
      simp [show t x = 0 from hx])
    rw [heq]
    refine integral_congr_ae ?_
    have hq : (q : E[n] → ℝ) =ᵐ[B.σ.restrict ΓN] T.normalTrace u :=
      ae_restrict_of_ae (MemLp.coeFn_toLp (T.memLp_normalTrace u))
    filter_upwards [hq.trans hgN, poissonBoundaryTrace_ae_eq T ΓN v] with x hqx hvx
    rw [show q x = gN x from hqx, hvx]
  rw [convectionDiffusionForm_apply, convectionForm_apply_inner,
    convectionDiffusionLoad_apply, h, show ⟪q, t⟫_ℝ = _ from hboundary,
    hf, inner_add_left, real_inner_smul_left, Elliptic.load_apply_inner, ← fnL_eq_weakDeriv_zero]
  ring

open scoped Laplacian in
/-- The classical mixed problem implies the weak equation when the trial
representative and its first two derivatives extend continuously to the closure.
The Neumann datum is the extended differential applied to the outward normal. -/
theorem weakConvectionDiffusionOfClassical (T : B.TraceFamily)
    {ΓD : Set E[n]} (hΓD : MeasurableSet ΓD)
    (ε : ℝ) {W : E[n] → E[n]} (hW₀ : ContinuousOn W (closure (Ω : Set E[n])))
    {U : E[n] → ℝ} (hU₀ : ContinuousOn U (closure (Ω : Set E[n])))
    (hU : ContDiffOnClosure ℝ 2 U (Ω : Set E[n]))
    {D : E[n] → E[n] →L[ℝ] ℝ} (hD : ContinuousOn D (closure (Ω : Set E[n])))
    (hDU : Set.EqOn D (fderiv ℝ U) (Ω : Set E[n]))
    {gD : Lp ℝ 2 (B.σ.restrict ΓD)}
    {gN : Lp ℝ 2 (B.σ.restrict (frontier (Ω : Set E[n]) \ ΓD))}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E[n]))}
    (hgD : (gD : E[n] → ℝ) =ᵐ[B.σ.restrict ΓD] U)
    (hgN : (gN : E[n] → ℝ) =ᵐ[B.σ.restrict (frontier (Ω : Set E[n]) \ ΓD)]
      fun x => D x (B.ν x))
    (hf : (f : E[n] → ℝ) =ᵐ[volume.restrict (Ω : Set E[n])]
      fun x => -ε * Δ U x + ⟪W x, gradient U x⟫_ℝ) :
    ∃ u : H¹[n] Ω, fn u =ᵐ[volume.restrict (Ω : Set E[n])] U ∧
      IsWeakConvectionDiffusionSolution Ω T ΓD ε (closureWindLp B hW₀) gD gN f u := by
  obtain ⟨u, hu⟩ := (hU.memSobolevMultiIndex_of_isBounded_of_le Ω B.isBounded 2
    (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2)).exists_sobolevMultiIndex
  let v : H¹[n] Ω := H₁[Ω] u
  have hv : fn v =ᵐ[volume.restrict (Ω : Set E[n])] U := hu
  have hU₁ : ContDiffOn ℝ 1 U (Ω : Set E[n]) := hU.contDiffOn.of_le (by norm_num)
  refine ⟨v, hv, weakConvectionDiffusionOfH2 T hΓD ε (closureWindLp B hW₀) u ?_ ?_ ?_⟩
  · apply Lp.ext
    have ht : (T.traceL 2 ENNReal.ofNat_ne_top v : E[n] → ℝ) =ᵐ[B.σ.restrict ΓD] U :=
      ae_restrict_of_ae (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top v U hv hU₀)
    exact (poissonBoundaryTrace_ae_eq T ΓD v).trans (ht.trans hgD.symm)
  · have ht : T.normalTrace u =ᵐ[B.σ.restrict (frontier (Ω : Set E[n]) \ ΓD)]
        fun x => D x (B.ν x) :=
      ae_restrict_of_ae (poissonNormalTrace_ae_eq T hU₁ hu hD hDU)
    exact ht.trans hgN.symm
  · apply Lp.ext
    filter_upwards [hf, Lp.coeFn_add (ε • (-sobolevLaplacianL Ω u))
        (windDerivative Ω (closureWindLp B hW₀) v),
      Lp.coeFn_smul ε (-sobolevLaplacianL Ω u), Lp.coeFn_neg (sobolevLaplacianL Ω u),
      poissonLaplacian_ae_eq hU.contDiffOn hu,
      coeFn_windDerivative Ω (closureWindLp B hW₀) v,
      coeFn_closureWindLp B hW₀, gradFn_ae_eq_gradient hU₁ hv]
      with x hfx hadd hsmul hneg hΔ hw hwx hg
    rw [hfx, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hneg, Pi.neg_apply, hΔ, hw, hwx, hg]
    simp only [smul_eq_mul, neg_mul, mul_neg]

/-- Well-posedness on bounded connected $C^1$ domains. The classical divergence
theorem, Sobolev traces, smooth density and compact inclusion are supplied by the
domain results. -/
theorem existsUnique_weakConvectionDiffusionSolution_contDiffDomain {d : ℕ}
    {U : Opens E[d + 1]} (hU : IsContDiffDomain 1 (U : Set E[d + 1]))
    (hb : Bornology.IsBounded (U : Set E[d + 1]))
    (hc : IsPreconnected (U : Set E[d + 1]))
    {W : E[d + 1] → E[d + 1]} (hW₀ : ContinuousOn W (closure (U : Set E[d + 1])))
    (hW : ContDiffOnClosure ℝ 1 W (U : Set E[d + 1]))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (U : Set E[d + 1])] 0)
    {ΓD : Set E[d + 1]} (hΓD : MeasurableSet ΓD) (hσ : (hU.boundaryData hb).σ ΓD ≠ 0)
    (hin : ∀ᵐ x ∂(hU.boundaryData hb).σ, ⟪W x, (hU.boundaryData hb).ν x⟫_ℝ < 0 → x ∈ ΓD)
    {ε : ℝ} (hε : 0 < ε) (gD : Lp ℝ 2 ((hU.boundaryData hb).σ.restrict ΓD))
    (gN : Lp ℝ 2 ((hU.boundaryData hb).σ.restrict (frontier (U : Set E[d + 1]) \ ΓD)))
    (f : Lp ℝ 2 (volume.restrict (U : Set E[d + 1])))
    (lift : H¹[d + 1] U) (hlift : poissonBoundaryTrace (hU.traceFamily hb) ΓD lift = gD) :
    ∃! u : H¹[d + 1] U, IsWeakConvectionDiffusionSolution U (hU.traceFamily hb) ΓD ε
      (closureWindLp (hU.boundaryData hb) hW₀) gD gN f u :=
  existsUnique_weakConvectionDiffusionSolution (hU.traceFamily hb)
    (hU.hasSmoothDensity ENNReal.ofNat_ne_top) hc
    (SobolevEuclidean.isCompactEmbedding_fnL_of_ne_one (p := 2)
      hU.isContDiffChartDomain hb (Or.inl (by norm_num)))
    hW₀ hW hdiv hΓD hσ hin hε gD gN f lift hlift

/-- Well-posedness on a nonempty convex planar domain with a triangulation.
Convexity supplies smooth density and excludes slit edges, and the triangulation
supplies the trace, Gauss–Green formula and compact inclusion. -/
theorem existsUnique_weakConvectionDiffusionSolution_convexPolygon {U : Opens E[2]}
    (mesh : Triangulation U) (hc : Convex ℝ (U : Set E[2]))
    (hne : (U : Set E[2]).Nonempty)
    {W : E[2] → E[2]} (hW₀ : ContinuousOn W (closure (U : Set E[2])))
    (hW : ContDiffOnClosure ℝ 1 W (U : Set E[2]))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (U : Set E[2])] 0)
    {ΓD : Set E[2]} (hΓD : MeasurableSet ΓD) (hσ : mesh.boundaryData.σ ΓD ≠ 0)
    (hin : ∀ᵐ x ∂mesh.boundaryData.σ, ⟪W x, mesh.boundaryData.ν x⟫_ℝ < 0 → x ∈ ΓD)
    {ε : ℝ} (hε : 0 < ε) (gD : Lp ℝ 2 (mesh.boundaryData.σ.restrict ΓD))
    (gN : Lp ℝ 2 (mesh.boundaryData.σ.restrict (frontier (U : Set E[2]) \ ΓD)))
    (f : Lp ℝ 2 (volume.restrict (U : Set E[2])))
    (lift : H¹[2] U)
    (hlift :
      poissonBoundaryTrace (mesh.traceFamily (mesh.interiorEdgesSubset_of_convex hc))
        ΓD lift = gD) :
    ∃! u : H¹[2] U, IsWeakConvectionDiffusionSolution U
      (mesh.traceFamily (mesh.interiorEdgesSubset_of_convex hc)) ΓD ε
      (closureWindLp mesh.boundaryData hW₀) gD gN f u :=
  existsUnique_weakConvectionDiffusionSolution
    (mesh.traceFamily (mesh.interiorEdgesSubset_of_convex hc))
    (hc.hasSmoothDensity mesh.isBounded hne ENNReal.ofNat_ne_top)
    hc.isPreconnected mesh.isCompactEmbedding_fnL hW₀ hW hdiv hΓD hσ hin hε gD gN f lift hlift

end MixedBoundary

end Sobolev

end ElmanSilvesterWathen.Chapter06
