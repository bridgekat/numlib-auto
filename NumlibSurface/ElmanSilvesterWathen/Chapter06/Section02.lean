/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Data
import Numlib.MeasureTheory.Function.LpSpace.KolmogorovRiesz
import Mathlib.MeasureTheory.Function.Holder

/-!
# Elman, Silvester and Wathen, Section 6.2: Weak formulation and the convection term

Section 6.2 of [elman2014finite] studies the weak formulation of
$-\epsilon\Delta u+w\cdot\nabla u=f$ with Dirichlet and Neumann boundary data.
The forms are defined on $H^1(\Omega)$ using the weak gradient and the $L^2$ pairing.
The variational existence argument uses the Lax–Milgram lemma.

## Main definitions

* Definition 6.1, `ElmanSilvesterWathen.Chapter06.IsCoercive`: a bilinear form is coercive
  if it bounds a positive multiple of the squared norm on the diagonal.
* Definition 6.2, `ElmanSilvesterWathen.Chapter06.IsContinuousBilinear`: a bilinear form is
  continuous if it is bounded by a positive multiple of the product of the norms.

## Deviations from the source

* **Definitions 6.1 and 6.2 and continuity of the load** (generalization). The
  bounds are stated on real normed spaces.
* **Weak solvability** (generalization). The bounded Dirichlet trace has an admissible
  lift, and coercivity is posed in the full Sobolev norm on its kernel.
* **Equation (6.17)** (reading). The diagonal flux identity is a hypothesis.

## Not formalized

* **Equation (6.14).** The boundary identity for the Sobolev wind form requires
  passing the divergence formula for products of smooth representatives to Sobolev traces.
* Derivation of the weak equation from the strong mixed-boundary equation, outflow coercivity,
  and the resulting well-posedness assertion for the concrete convection–diffusion form
  are pending.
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

end Sobolev

end ElmanSilvesterWathen.Chapter06
