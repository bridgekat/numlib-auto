/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Differential

/-!
# Ray-based Jacobians of the Fischer–Burmeister residual
-/

open Filter Numlib.Optimization Set Topology

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

variable {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}

/-- When every input pair is nonzero the FB residual is continuously differentiable. -/
theorem contDiffAt_fischerBurmeisterResidual_of_nondegenerate (hF : ContDiffAt ℝ 1 F x)
    (h : ∀ i, (x i, F x i) ≠ (0 : ℝ × ℝ)) :
    ContDiffAt ℝ 1 (fischerBurmeisterResidual F) x := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have hp : ContDiffAt ℝ 1 (fun y : E ↦ (y i, F y i)) x :=
    L.contDiff.contDiffAt.prodMk (L.contDiff.contDiffAt.comp x hF)
  exact (contDiffAt_fischerBurmeister (h i)).comp (f := fun y : E ↦ (y i, F y i)) x hp

private noncomputable def assembleRows : (ι → E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] E) where
  toFun A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi A)
  map_add' A B := by ext v i; rfl
  map_smul' t A := by ext v i; rfl

private noncomputable def fbJacobianOfWeights (A : E →L[ℝ] E) (c : ι → ℝ × ℝ) : E →L[ℝ] E :=
  assembleRows fun i ↦ (c i).1 • EuclideanSpace.proj i +
    (c i).2 • (EuclideanSpace.proj i).comp A

private theorem fbJacobianOfWeights_apply (A : E →L[ℝ] E) (c : ι → ℝ × ℝ) (v : E) (i : ι) :
    fbJacobianOfWeights A c v i = (c i).1 * v i + (c i).2 * A v i := rfl

private theorem continuous_fbJacobianOfWeights :
    Continuous (fun q : (E →L[ℝ] E) × (ι → ℝ × ℝ) ↦ fbJacobianOfWeights q.1 q.2) := by
  have hc (i : ι) : Continuous (fun q : (E →L[ℝ] E) × (ι → ℝ × ℝ) ↦ q.2 i) :=
    (continuous_apply i).comp continuous_snd
  unfold fbJacobianOfWeights
  refine (assembleRows (ι := ι)).continuous_of_finiteDimensional.comp (g := fun q ↦ _) ?_
  apply continuous_pi
  intro i
  exact ((continuous_fst.comp (hc i)).smul continuous_const).add
    ((continuous_snd.comp (hc i)).smul
      (((ContinuousLinearMap.compL ℝ E E ℝ) (EuclideanSpace.proj i)).continuous.comp
        continuous_fst))

/-- The ray formula uses the normalized input pair except at a vanishing
pair, where it uses the normalized directional pair. -/
noncomputable def fischerBurmeisterRayJacobian (F : E → E) (x z : E) : E →L[ℝ] E :=
  fbJacobianOfWeights (fderiv ℝ F x) fun i ↦
    if (x i, F x i) = (0 : ℝ × ℝ)
    then fischerBurmeisterWeights (z i, fderiv ℝ F x z i)
    else fischerBurmeisterWeights (x i, F x i)

/-- The coordinate formula for the ray Jacobian applied to a vector. -/
theorem fischerBurmeisterRayJacobian_apply (F : E → E) (x z v : E) (i : ι) :
    fischerBurmeisterRayJacobian F x z v i =
      let c := if (x i, F x i) = (0 : ℝ × ℝ)
        then fischerBurmeisterWeights (z i, fderiv ℝ F x z i)
        else fischerBurmeisterWeights (x i, F x i)
      c.1 * v i + c.2 * fderiv ℝ F x v i :=
  fbJacobianOfWeights_apply _ _ _ _

private theorem fischerBurmeisterWeights_smul {p : ℝ × ℝ} {t : ℝ} (ht : 0 < t) :
    fischerBurmeisterWeights (t • p) = fischerBurmeisterWeights p := by
  have h : (t * p.1) ^ 2 + (t * p.2) ^ 2 = t ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by ring
  simp only [fischerBurmeisterWeights, fischerBurmeisterRadius, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le, mul_div_mul_left _ _ ht.ne']

private theorem fderiv_fischerBurmeisterResidual_of_nondegenerate
    (hF : ContDiffAt ℝ 1 F x) (hp : ∀ i, (x i, F x i) ≠ (0 : ℝ × ℝ)) :
    fderiv ℝ (fischerBurmeisterResidual F) x =
      fbJacobianOfWeights (fderiv ℝ F x) (fun i ↦ fischerBurmeisterWeights (x i, F x i)) := by
  have hd :=
    (contDiffAt_fischerBurmeisterResidual_of_nondegenerate hF hp).differentiableAt one_ne_zero
  apply ContinuousLinearMap.ext
  intro v
  ext i
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have h₁ := (L.hasFDerivAt (x := fischerBurmeisterResidual F x)).comp x hd.hasFDerivAt
  have h₂ := (hasFDerivAt_fischerBurmeister (hp i)).comp x
    (L.hasFDerivAt.prodMk (L.hasFDerivAt.comp x (hF.differentiableAt one_ne_zero).hasFDerivAt))
  exact congrArg (fun G : E →L[ℝ] ℝ ↦ G v) (h₁.fderiv.symm.trans h₂.fderiv)

/-- A ray nonzero in each vanishing coordinate produces a member of the
limiting Jacobian. -/
theorem fischerBurmeisterRayJacobian_mem_limitingJacobianWithin {U : Set E} (hU : IsOpen U)
    (hx : x ∈ U) (hF : ContDiffOn ℝ 1 F U) (z : E)
    (hz : ∀ i, (x i, F x i) = (0 : ℝ × ℝ) → z i ≠ 0) :
    fischerBurmeisterRayJacobian F x z ∈
      limitingJacobianWithin (fischerBurmeisterResidual F) U x := by
  classical
  let t (k : ℕ) := (1 / 2 : ℝ) ^ k
  let y (k : ℕ) := x + t k • z
  let p (v : E) (i : ι) := (v i, F v i)
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htpos (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have htr : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall htpos⟩
  have hy : Tendsto y atTop (𝓝 x) := by
    simpa [y] using (ht.smul_const z).const_add x
  have hyU := hy.eventually (hU.mem_nhds hx)
  have hFa (v : E) (hv : v ∈ U) : ContDiffAt ℝ 1 F v :=
    (hF v hv).contDiffAt (hU.mem_nhds hv)
  have hYF := (hFa x hx).continuousAt.tendsto.comp hy
  have hY (i : ι) : Tendsto (fun k ↦ p (y k) i) atTop (𝓝 (p x i)) := by
    let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (L.continuous.continuousAt.tendsto.comp hy).prodMk_nhds
      (L.continuous.continuousAt.tendsto.comp hYF)
  have hNonzero : ∀ᶠ k in atTop, ∀ i, p (y k) i ≠ (0 : ℝ × ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : p x i = 0
    · apply Eventually.of_forall
      intro k hk
      have hxi := congrArg Prod.fst hi
      have hyi := congrArg Prod.fst hk
      change x i = 0 at hxi
      change x i + t k * z i = 0 at hyi
      rw [hxi, zero_add] at hyi
      exact (mul_ne_zero (htpos k).ne' (hz i hi)) hyi
    · exact (hY i).eventually (isOpen_ne.mem_nhds hi)
  let c (i : ι) :=
    if p x i = 0 then fischerBurmeisterWeights (z i, fderiv ℝ F x z i)
    else fischerBurmeisterWeights (p x i)
  have hw : Tendsto (fun k i ↦ fischerBurmeisterWeights (p (y k) i)) atTop (𝓝 c) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : p x i = 0
    · have hxi := congrArg Prod.fst hi
      have hFi := congrArg Prod.snd hi
      change x i = 0 at hxi
      change F x i = 0 at hFi
      have hzero : (z i, fderiv ℝ F x z i) ≠ (0 : ℝ × ℝ) :=
        fun h ↦ hz i hi (congrArg Prod.fst h)
      let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
      have hLine := ((L.hasFDerivAt (x := F x)).comp x
        ((hFa x hx).differentiableAt one_ne_zero).hasFDerivAt).hasLineDerivAt z
      have hSlope : Tendsto (fun k ↦ (t k)⁻¹ * F (y k) i) atTop (𝓝 (fderiv ℝ F x z i)) := by
        simpa [y, hFi, L, smul_eq_mul, Function.comp_def] using
          hLine.tendsto_slope_zero_right.comp htr
      have hPair : Tendsto (fun k ↦ (z i, (t k)⁻¹ * F (y k) i)) atTop
          (𝓝 (z i, fderiv ℝ F x z i)) := tendsto_const_nhds.prodMk_nhds hSlope
      have hw' := (continuousAt_fischerBurmeisterWeights hzero).tendsto.comp hPair
      rw [show c i = fischerBurmeisterWeights (z i, fderiv ℝ F x z i) by simp [c, hi]]
      refine hw'.congr fun k ↦ ?_
      have heq : p (y k) i = t k • (z i, (t k)⁻¹ * F (y k) i) := by
        apply Prod.ext
        · change x i + t k * z i = t k * z i
          rw [hxi, zero_add]
        · change F (y k) i = t k * ((t k)⁻¹ * F (y k) i)
          rw [← mul_assoc, mul_inv_cancel₀ (htpos k).ne', one_mul]
      rw [heq, fischerBurmeisterWeights_smul (htpos k)]
      rfl
    · rw [show c i = fischerBurmeisterWeights (p x i) by simp [c, hi]]
      exact (continuousAt_fischerBurmeisterWeights hi).tendsto.comp (hY i)
  have hA : Tendsto (fun k ↦ fderiv ℝ F (y k)) atTop (𝓝 (fderiv ℝ F x)) :=
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
      (hU.mem_nhds hx)).tendsto.comp hy
  have hL := continuous_fbJacobianOfWeights.continuousAt.tendsto.comp (hA.prodMk_nhds hw)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hyU.and hNonzero)
  have hshift := tendsto_add_atTop_nat N
  refine ⟨fun k ↦ y (k + N), fun k ↦ ?_, hy.comp hshift, ?_⟩
  · have hk := hN (k + N) (Nat.le_add_left N k)
    exact ⟨hk.1, (contDiffAt_fischerBurmeisterResidual_of_nondegenerate
      (hFa _ hk.1) hk.2).differentiableAt one_ne_zero⟩
  · apply (hL.comp hshift).congr
    intro k
    have hk := hN (k + N) (Nat.le_add_left N k)
    exact (fderiv_fischerBurmeisterResidual_of_nondegenerate (hFa _ hk.1) hk.2).symm

end Complementarity
