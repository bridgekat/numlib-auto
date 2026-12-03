/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Bouligand differentiability

A map is Bouligand differentiable at a point when it is Lipschitz on a neighborhood of the
point and its right directional derivatives exist in all directions. The derivative is strong
when the error after subtracting the directional derivative has strict Fréchet derivative zero.
Right directional difference quotients of a Bouligand differentiable map converge uniformly
on compact direction sets.
-/

open Filter Set Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **right directional derivative** of $f$ at $x$ along $d$ is $v$ if
$t\mapsto f(x+td)$ has derivative $v$ at zero within the nonnegative half-line. -/
def HasRightLineDerivAt (f : E → F) (v : F) (x d : E) : Prop :=
  HasDerivWithinAt (fun t : ℝ ↦ f (x + t • d)) v (Ici 0) 0

/-- A map $D:E\to F$ is the **Bouligand derivative** of $f:E\to F$ at $x$ when $f$ is
Lipschitz on a neighborhood of $x$ and $D(d)$ is the right directional derivative along
every $d\in E$. -/
def HasBouligandDerivativeAt (f : E → F) (D : E → F) (x : E) : Prop :=
  (∃ K : NNReal, ∃ s ∈ 𝓝 x, LipschitzOnWith K f s) ∧ ∀ d, HasRightLineDerivAt f (D d) x d

/-- A function is **Bouligand differentiable** at $x$ if it has a Bouligand derivative there. -/
def BouligandDifferentiableAt (f : E → F) (x : E) : Prop :=
  ∃ D, HasBouligandDerivativeAt f D x

/-- The **Bouligand derivative** of $f$ at $x$ evaluated at the direction $d$, given by the
right derivative of the restriction to the line with base point $x$ and direction $d$. -/
noncomputable def bouligandDerivative (f : E → F) (x d : E) : F :=
  derivWithin (fun t : ℝ ↦ f (x + t • d)) (Ici 0) 0

/-- The Bouligand derivative $D$ of $f$ at $x$ is **strong** if the error
$y\mapsto f(y)-f(x)-D(y-x)$ has strict Fréchet derivative zero at $x$. -/
def HasStrongBouligandDerivativeAt (f : E → F) (D : E → F) (x : E) : Prop :=
  HasBouligandDerivativeAt f D x ∧
    HasStrictFDerivAt (fun y ↦ f y - f x - D (y - x)) (0 : E →L[ℝ] F) x

/-- A function is **strongly Bouligand differentiable** at $x$ if it has a strong Bouligand
derivative there. -/
def StronglyBouligandDifferentiableAt (f : E → F) (x : E) : Prop :=
  ∃ D, HasStrongBouligandDerivativeAt f D x

variable {f : E → F} {D : E → F} {x d : E} {v : F}

/-- The strict Fréchet condition on the Bouligand error is equivalent to the limit of the
error difference divided by the distance between the two evaluation points. The points are
distinct and both tend to the base point. -/
theorem hasStrongBouligandDerivativeAt_iff_tendsto :
    HasStrongBouligandDerivativeAt f D x ↔ HasBouligandDerivativeAt f D x ∧
      Tendsto (fun p : E × E ↦ ‖p.1 - p.2‖⁻¹ •
        ((f p.1 - f x - D (p.1 - x)) - (f p.2 - f x - D (p.2 - x))))
        (𝓝[{p : E × E | p.1 ≠ p.2}] (x, x)) (𝓝 0) := by
  rw [HasStrongBouligandDerivativeAt, HasStrictFDerivAt, hasFDerivAtFilter_iff_tendsto]
  refine and_congr_right fun _ ↦ ?_
  conv_rhs => rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [zero_apply, sub_zero, norm_smul, norm_inv,
    Real.norm_of_nonneg (norm_nonneg _), nhdsWithin]
  refine (tendsto_inf_principal_nhds_iff_of_forall_eq
    (s := {p : E × E | p.1 ≠ p.2}) ?_).symm
  intro p hp
  have hp' : p.1 = p.2 := by simpa using hp
  simp [hp']

/-- The right directional derivative is unique and agrees with the directional value of the
Bouligand derivative function. -/
theorem HasRightLineDerivAt.bouligandDerivative_eq (h : HasRightLineDerivAt f v x d) :
    bouligandDerivative f x d = v :=
  HasDerivWithinAt.derivWithin h (uniqueDiffWithinAt_Ici 0)

/-- A specified Bouligand derivative equals the canonical directional derivative function. -/
theorem HasBouligandDerivativeAt.bouligandDerivative_eq (h : HasBouligandDerivativeAt f D x) :
    bouligandDerivative f x = D :=
  funext fun d ↦ (h.2 d).bouligandDerivative_eq

/-- A Bouligand differentiable function has its canonical directional map as derivative. -/
theorem BouligandDifferentiableAt.hasBouligandDerivativeAt
    (h : BouligandDifferentiableAt f x) :
    HasBouligandDerivativeAt f (bouligandDerivative f x) x := by
  obtain ⟨D, hD⟩ := h
  rwa [hD.bouligandDerivative_eq]

/-- The directional difference quotient of $f$ at $x$ with step $t$ in direction $d$. -/
noncomputable def rightLineSlope (f : E → F) (x : E) (t : ℝ) (d : E) : F :=
  t⁻¹ • (f (x + t • d) - f x)

/-- The right directional derivative is the limit of the directional difference quotient
as the step tends to zero from above. -/
theorem hasRightLineDerivAt_iff_tendsto :
    HasRightLineDerivAt f v x d ↔ Tendsto (fun t ↦ rightLineSlope f x t d) (𝓝[>] 0) (𝓝 v) := by
  rw [HasRightLineDerivAt, ← hasDerivWithinAt_Ioi_iff_Ici,
    hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)]
  have hslope : slope (fun t : ℝ ↦ f (x + t • d)) 0 =
      fun t ↦ rightLineSlope f x t d := by
    funext t
    simp only [slope_def_module, sub_zero, zero_smul, add_zero, rightLineSlope]
  rw [hslope]

/-- A Fréchet differentiable function that is Lipschitz on a neighborhood has a Bouligand
derivative given by its Fréchet derivative. -/
theorem HasFDerivAt.hasBouligandDerivativeAt_of_lipschitzOnWith {L : E →L[ℝ] F} {K : NNReal}
    {s : Set E} (h : HasFDerivAt f L x) (hs : s ∈ 𝓝 x) (hL : LipschitzOnWith K f s) :
    HasBouligandDerivativeAt f L x := by
  refine ⟨⟨K, s, hs, hL⟩, fun d ↦ ?_⟩
  exact HasDerivAt.hasDerivWithinAt (h.hasLineDerivAt d)

/-- A strict Fréchet derivative is a strong Bouligand derivative. -/
theorem HasStrictFDerivAt.hasStrongBouligandDerivativeAt {L : E →L[ℝ] F}
    (h : HasStrictFDerivAt f L x) : HasStrongBouligandDerivativeAt f L x := by
  obtain ⟨K, s, hs, hL⟩ := h.exists_lipschitzOnWith
  refine ⟨h.hasFDerivAt.hasBouligandDerivativeAt_of_lipschitzOnWith hs hL, ?_⟩
  have hShift : HasStrictFDerivAt (fun y ↦ L (y - x)) L x := by
    simpa only [map_sub] using L.hasStrictFDerivAt.sub_const (L x)
  have he : (fun y ↦ f y - f x - L (y - x)) =
      (fun y ↦ f y - f x) - (fun y ↦ L (y - x)) := rfl
  rw [he]
  simpa only [sub_self] using (h.sub_const (f x)).sub hShift

/-- The difference between two quotients with the same positive step is controlled
by the Lipschitz constant of the function and the distance between the directions. -/
theorem norm_rightLineSlope_sub_le {K : NNReal} {s : Set E}
    (hL : LipschitzOnWith K f s) {t : ℝ} (ht : 0 < t) {e : E}
    (hd : x + t • d ∈ s) (he : x + t • e ∈ s) :
    ‖rightLineSlope f x t d - rightLineSlope f x t e‖ ≤ K * ‖d - e‖ := by
  simp only [rightLineSlope, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos ht]
  calc
    _ ≤ t⁻¹ * (K * ‖(x + t • d) - (x + t • e)‖) :=
      mul_le_mul_of_nonneg_left (hL.norm_sub_le hd he) (inv_nonneg.mpr ht.le)
    _ = _ := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      field_simp

private theorem tendsto_ray (x d : E) :
    Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc : Tendsto (fun _ : ℝ ↦ d) (𝓝[>] (0 : ℝ)) (𝓝 d) := tendsto_const_nhds
  simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := x)).add (ht.smul hc)

/-- The Lipschitz constant of $f$ on a neighborhood of $x$ is also a global Lipschitz constant
for the Bouligand derivative as a function of direction. -/
theorem HasBouligandDerivativeAt.lipschitzWith {K : NNReal} {s : Set E}
    (h : HasBouligandDerivativeAt f D x) (hs : s ∈ 𝓝 x) (hL : LipschitzOnWith K f s) :
    LipschitzWith K D := by
  apply LipschitzWith.of_dist_le_mul
  intro d e
  rw [dist_eq_norm, dist_eq_norm]
  have hd := hasRightLineDerivAt_iff_tendsto.mp (h.2 d)
  have he := hasRightLineDerivAt_iff_tendsto.mp (h.2 e)
  refine le_of_tendsto (hd.sub he).norm ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    tendsto_ray x d hs, tendsto_ray x e hs] with t ht hds hes
  exact norm_rightLineSlope_sub_le hL ht hds hes

/-- The Bouligand derivative is positively homogeneous in its direction. -/
theorem HasBouligandDerivativeAt.map_nonneg_smul (h : HasBouligandDerivativeAt f D x)
    {a : ℝ} (ha : 0 ≤ a) (d : E) : D (a • d) = a • D d := by
  have hz : D 0 = 0 := by
    have h0 := hasRightLineDerivAt_iff_tendsto.mp (h.2 0)
    simp only [rightLineSlope, smul_zero, add_zero, sub_self] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  obtain rfl | ha := ha.eq_or_lt
  · rw [zero_smul, zero_smul, hz]
  have hscale : Tendsto (fun t : ℝ ↦ a * t) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [comap_mulLeft_nhdsGT_zero ha] using
      (tendsto_comap (f := fun t : ℝ ↦ a * t) (x := 𝓝[>] (0 : ℝ)))
  have hd := ((hasRightLineDerivAt_iff_tendsto.mp (h.2 d)).comp hscale).const_smul a
  apply tendsto_nhds_unique (hasRightLineDerivAt_iff_tendsto.mp (h.2 (a • d)))
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  have ht' : 0 < t := ht
  change a • rightLineSlope f x (a * t) d = rightLineSlope f x t (a • d)
  simp only [rightLineSlope, smul_smul, mul_comm t a]
  congr 1
  field_simp

/-- The directional difference quotient converges to $D(d)$ as the positive step tends to zero
and the direction tends to $d$ simultaneously. -/
theorem HasBouligandDerivativeAt.tendsto_rightLineSlope_prod
    (h : HasBouligandDerivativeAt f D x) (d : E) :
    Tendsto (fun p : ℝ × E ↦ rightLineSlope f x p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 d) (𝓝 (D d)) := by
  obtain ⟨K, s, hs, hL⟩ := h.1
  have ht : Tendsto (Prod.fst : ℝ × E → ℝ) ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 d) (𝓝[>] 0) := tendsto_fst
  have hd : Tendsto (Prod.snd : ℝ × E → E) ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 d) (𝓝 d) := tendsto_snd
  have hx : Tendsto (fun p : ℝ × E ↦ x + p.1 • p.2) ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 d) (𝓝 x) := by
    have ht0 := tendsto_nhds_of_tendsto_nhdsWithin ht
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht0.smul hd)
  have hfixed := (hasRightLineDerivAt_iff_tendsto.mp (h.2 d)).comp ht
  have herror : Tendsto
      (fun p : ℝ × E ↦ rightLineSlope f x p.1 p.2 - rightLineSlope f x p.1 d)
      ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 d) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun p : ℝ × E ↦ (K : ℝ) * ‖p.2 - d‖)
        ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 d) (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using
        (tendsto_const_nhds (x := (K : ℝ))).mul (hd.sub_const d).norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [ht self_mem_nhdsWithin, hx hs, ((tendsto_ray x d).comp ht) hs] with p hp h₁ h₂
    exact norm_rightLineSlope_sub_le hL hp h₁ h₂
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using herror.add hfixed

/-- For a Bouligand differentiable map, its right directional difference quotients converge
uniformly on every compact set of directions. -/
theorem HasBouligandDerivativeAt.tendstoUniformlyOn (h : HasBouligandDerivativeAt f D x)
    {s : Set E} (hs : IsCompact s) :
    TendstoUniformlyOn (rightLineSlope f x) D (𝓝[>] (0 : ℝ)) s := by
  obtain ⟨K, U, hU, hL⟩ := h.1
  have hD := (h.lipschitzWith hU hL).continuous
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hpair (d : E) : ∀ᶠ p : ℝ × E in ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 d),
      dist (D p.2) (rightLineSlope f x p.1 p.2) < ε := by
    have ht : Tendsto (fun p : ℝ × E ↦ D p.2) ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 d) (𝓝 (D d)) :=
      (hD.continuousAt (x := d)).tendsto.comp tendsto_snd
    have hd := ht.dist (h.tendsto_rightLineSlope_prod d)
    have hDε : dist (D d) (D d) < ε := by rwa [dist_self]
    exact hd.eventually (gt_mem_nhds hDε)
  have hprod : ∀ᶠ p : ℝ × E in ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝ˢ s),
      dist (D p.2) (rightLineSlope f x p.1 p.2) < ε :=
    hs.mem_prod_nhdsSet_of_forall fun d _ ↦ hpair d
  exact hprod.curry.mono fun t ht d hd ↦ ht.self_of_nhdsSet d hd

/-- In a finite-dimensional domain, a Bouligand differentiable map admits a first-order
approximation with its directional derivative. Its error divided by the distance to the base
point tends to zero as the evaluation point tends to the base point through distinct points. -/
theorem HasBouligandDerivativeAt.tendsto_normalized_error [FiniteDimensional ℝ E]
    (h : HasBouligandDerivativeAt f D x) :
    Tendsto (fun y ↦ ‖y - x‖⁻¹ • (f y - f x - D (y - x))) (𝓝[≠] x) (𝓝 0) := by
  have hnorm : Tendsto (fun y : E ↦ ‖y - x‖) (𝓝[≠] x) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsub : Tendsto (fun y : E ↦ y - x) (𝓝[≠] x) (𝓝 (x - x)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const x
      simpa only [sub_self, norm_zero] using hsub.norm
    · filter_upwards [self_mem_nhdsWithin (a := x) (s := {x}ᶜ)] with y hy
      exact norm_pos_iff.2 (sub_ne_zero.2 hy)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hu := Metric.tendstoUniformlyOn_iff.mp
    (h.tendstoUniformlyOn (isCompact_sphere (0 : E) (1 : ℝ))) ε hε
  filter_upwards [hnorm hu, self_mem_nhdsWithin (a := x) (s := {x}ᶜ)] with y hyu hy
  let t : ℝ := ‖y - x‖
  let d : E := t⁻¹ • (y - x)
  have ht : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hd : d ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖t⁻¹ • (y - x)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, ← show t = ‖y - x‖ from rfl,
      inv_mul_cancel₀ ht.ne']
  have htd : t • d = y - x := smul_inv_smul₀ ht.ne' _
  have hre : t⁻¹ • (f y - f x - D (y - x)) = rightLineSlope f x t d - D d := by
    rw [← htd, h.map_nonneg_smul ht.le, smul_sub, inv_smul_smul₀ ht.ne', rightLineSlope]
    rw [htd, add_sub_cancel]
  change dist (t⁻¹ • (f y - f x - D (y - x))) 0 < ε
  rw [hre, dist_zero_right, ← dist_eq_norm, dist_comm]
  exact hyu d hd

/-- In finite dimensions a Bouligand derivative that is linear is a Fréchet derivative.
Its continuity as a linear map is automatic in finite dimensions. -/
theorem HasBouligandDerivativeAt.hasFDerivAt [FiniteDimensional ℝ E] {L : E →ₗ[ℝ] F}
    (h : HasBouligandDerivativeAt f L x) : HasFDerivAt f L.toContinuousLinearMap x := by
  rw [hasFDerivAt_iff_tendsto]
  have hn := h.tendsto_normalized_error.norm
  simp only [norm_zero, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _)] at hn
  apply (tendsto_inf_principal_nhds_iff_of_forall_eq ?_).mp hn
  intro y hy
  have hy' : y = x := by simpa using hy
  simp [hy']

/-- The minimum of two coordinates is smooth away from the diagonal. -/
theorem contDiffAt_min_of_ne {k : WithTop ℕ∞} {a b : ℝ} (hab : a ≠ b) :
    ContDiffAt ℝ k (fun p : ℝ × ℝ ↦ min p.1 p.2) (a, b) := by
  rcases lt_or_gt_of_ne hab with h | h
  · apply (contDiff_fst.contDiffAt (x := (a, b))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually_lt continuousAt_snd h] with p hp
    exact min_eq_left hp.le
  · apply (contDiff_snd.contDiffAt (x := (a, b))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually_lt continuousAt_fst h] with p hp
    exact min_eq_right hp.le

/-- At $(a,a)$ the minimum function has strong Bouligand derivative $(u,v)\mapsto\min(u,v)$.
Its Bouligand approximation error is identically zero. -/
theorem hasStrongBouligandDerivativeAt_min_diag (a : ℝ) :
    HasStrongBouligandDerivativeAt (fun p : ℝ × ℝ ↦ min p.1 p.2)
      (fun p : ℝ × ℝ ↦ min p.1 p.2) (a, a) := by
  refine ⟨⟨⟨1, univ, univ_mem, lipschitzWith_min.lipschitzOnWith⟩, fun d ↦ ?_⟩, ?_⟩
  · rw [hasRightLineDerivAt_iff_tendsto]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have heq : min (a + t * d.1) (a + t * d.2) - a = t * min d.1 d.2 := by
      rw [min_add_add_left, add_sub_cancel_left, mul_min_of_nonneg _ _ ht'.le]
    change min d.1 d.2 = t⁻¹ * (min (a + t * d.1) (a + t * d.2) - min a a)
    rw [min_self, heq, ← mul_assoc, inv_mul_cancel₀ ht'.ne', one_mul]
  · have herr : (fun p : ℝ × ℝ ↦
          min p.1 p.2 - min a a - min (p - (a, a)).1 (p - (a, a)).2) = fun _ ↦ 0 := by
      funext p
      change min p.1 p.2 - min a a - min (p.1 - a) (p.2 - a) = 0
      simp only [min_self, sub_eq_add_neg, min_add_add_right, add_neg_cancel]
    rw [herr]
    exact hasStrictFDerivAt_const _ _
