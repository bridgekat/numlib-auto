/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Mul
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Clarke
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Basic
import Numlib.Optimization.FischerBurmeister.Differential

/-!
# Differential formulas for the Fischer–Burmeister merit
-/

open Filter Metric Numlib.Optimization Set Topology
open scoped NNReal

namespace Complementarity

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {U : Set (EuclideanSpace ℝ ι)} {x : EuclideanSpace ℝ ι}

/-- The Jacobian row family obtained by the two coordinatewise coefficients
in the Fischer–Burmeister formula. -/
def IsFischerBurmeisterLinearModel (F : E → E) (x : E) (H : E →L[ℝ] E) : Prop :=
  ∃ c : ι → ℝ × ℝ, (∀ i, IsFischerBurmeisterWeights (x i, F x i) (c i)) ∧
    ∀ i v, H v i = (c i).1 * v i + (c i).2 * fderiv ℝ F x v i

/-- The derivative of the merit is the sum of the derivative rows weighted
by their scalar residuals. Every admissible coefficient selection gives the same sum. -/
theorem fischerBurmeisterMerit_fderiv_apply (hF : DifferentiableAt ℝ F x)
    {c : ι → ℝ × ℝ} (hc : ∀ i, IsFischerBurmeisterWeights (x i, F x i) (c i))
    (v : E) :
    fderiv ℝ (fischerBurmeisterMerit F) x v =
      ∑ i, fischerBurmeister (x i) (F x i) *
        ((c i).1 * v i + (c i).2 * fderiv ℝ F x v i) := by
  classical
  let L (i : ι) : E →L[ℝ] ℝ := EuclideanSpace.proj i
  let A (i : ι) := (L i).prod ((L i).comp (fderiv ℝ F x))
  let B (i : ι) :=
    ((fischerBurmeister (x i) (F x i)) • fischerBurmeisterLinear (c i)).comp (A i)
  have hp (i : ι) : HasFDerivAt (fun y ↦ (y i, F y i)) (A i) x :=
    (L i).hasFDerivAt.prodMk ((L i).hasFDerivAt.comp x hF.hasFDerivAt)
  have hs (i : ι) : HasFDerivAt (fun y ↦ fischerBurmeister (y i) (F y i) ^ 2 / 2) (B i) x :=
    (hc i).hasFDerivAt_halfSq.comp (f := fun y : E ↦ (y i, F y i))
      (g := fun q : ℝ × ℝ ↦ fischerBurmeister q.1 q.2 ^ 2 / 2) x (hp i)
  have hd := HasFDerivAt.sum (u := Finset.univ) (fun i _ ↦ hs i)
  have he : fischerBurmeisterMerit F =
      (∑ i, fun y : E ↦ fischerBurmeister (y i) (F y i) ^ 2 / 2) := by
    funext y
    rw [Finset.sum_apply]
    exact fischerBurmeisterMerit_eq_sum F y
  have hm : HasFDerivAt (fischerBurmeisterMerit F) (∑ i, B i) x := he.symm ▸ hd
  rw [hm.fderiv]
  simp [B, A, L, smul_eq_mul]

/-- A generalized derivative row model of the residual gives the merit
derivative by inner product with the residual. -/
theorem fischerBurmeisterMerit_fderiv_eq_inner_of_model
    (hF : DifferentiableAt ℝ F x) {H : E →L[ℝ] E}
    (hH : IsFischerBurmeisterLinearModel F x H) (v : E) :
    fderiv ℝ (fischerBurmeisterMerit F) x v = inner ℝ (fischerBurmeisterResidual F x) (H v) := by
  obtain ⟨c, hc, he⟩ := hH
  rw [fischerBurmeisterMerit_fderiv_apply hF hc, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [fischerBurmeisterResidual_apply, he, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem isFischerBurmeisterLinearModel_fderiv
    (hF : ContDiffAt ℝ 1 F x) (hR : DifferentiableAt ℝ (fischerBurmeisterResidual F) x) :
    IsFischerBurmeisterLinearModel F x (fderiv ℝ (fischerBurmeisterResidual F) x) := by
  classical
  let R := fischerBurmeisterResidual F
  let L (i : ι) : E →L[ℝ] ℝ := EuclideanSpace.proj i
  let A (i : ι) := (L i).prod ((L i).comp (fderiv ℝ F x))
  let c (i : ι) := fischerBurmeisterWeights (x i, F x i)
  refine ⟨c, fun i ↦ isFischerBurmeisterWeights_weights _, fun i v ↦ ?_⟩
  have hpair (i : ι) : HasFDerivAt (fun y ↦ (y i, F y i)) (A i) x :=
    (L i).hasFDerivAt.prodMk
      ((L i).hasFDerivAt.comp x (hF.differentiableAt one_ne_zero).hasFDerivAt)
  have hrow := (L i).hasFDerivAt.comp x hR.hasFDerivAt
  have hne : (x i, F x i) ≠ (0 : ℝ × ℝ) := by
    intro he
    obtain ⟨_, hLip⟩ := exists_lipschitzWith_fischerBurmeister
    have hBase :=
      hLip.hasBouligandDerivativeAt_zero_of_posHomogeneous fischerBurmeister_posHomogeneous
    have hCD : ContDiffAt ℝ 1 (fun y ↦ (y i, F y i)) x :=
      (L i).contDiff.contDiffAt.prodMk ((L i).contDiff.contDiffAt.comp x hF)
    have hComp := HasBouligandDerivativeAt.comp (f := fun y : E ↦ (y i, F y i))
      (show HasBouligandDerivativeAt
        (fun q : ℝ × ℝ ↦ fischerBurmeister q.1 q.2)
        (fun q : ℝ × ℝ ↦ fischerBurmeister q.1 q.2) (x i, F x i) from he.symm ▸ hBase)
      ((hCD.hasStrictFDerivAt_fderiv one_ne_zero).hasStrongBouligandDerivativeAt.1)
    have hEq : fderiv ℝ (fun y ↦ (y i, F y i)) x = A i := (hpair i).fderiv
    rw [hEq] at hComp
    let d : E := PiLp.single 2 i 1
    have hA : A i d ≠ 0 := fun hd ↦ by
      have h := congrArg Prod.fst hd
      change d i = 0 at h
      simp [d] at h
    have hRdir (w : E) : fischerBurmeister ((A i) w).1 ((A i) w).2 =
        (fderiv ℝ R x w) i := by
      have hd₁ := (hComp.2 w).bouligandDerivative_eq
      have hd₂ := (hrow.hasRightLineDerivAt w).bouligandDerivative_eq
      exact hd₁.symm.trans hd₂
    have hSum : fischerBurmeister ((A i) d).1 ((A i) d).2 +
        fischerBurmeister ((A i) (-d)).1 ((A i) (-d)).2 = 0 := by
      rw [hRdir, hRdir, map_neg]
      simp
    have hPos := fischerBurmeisterRadius_pos hA
    rw [map_neg] at hSum
    simp only [fischerBurmeister, Prod.fst_neg, Prod.snd_neg, neg_sq] at hSum
    change 0 < √(((A i) d).1 ^ 2 + ((A i) d).2 ^ 2) at hPos
    linarith only [hPos, hSum]
  have hd := (hasFDerivAt_fischerBurmeister hne).comp x (hpair i)
  have he := hrow.fderiv.symm.trans hd.fderiv
  exact congrArg (fun H : E →L[ℝ] ℝ ↦ H v) he

private theorem weights_tendsto {p c : ℝ × ℝ} {p' c' : ℕ → ℝ × ℝ}
    (hp : Tendsto p' atTop (𝓝 p)) (hc : Tendsto c' atTop (𝓝 c))
    (h : ∀ n, IsFischerBurmeisterWeights (p' n) (c' n)) :
    IsFischerBurmeisterWeights p c := by
  refine ⟨?_, fun hn ↦ ?_⟩
  · have hsum : Continuous (fun v : ℝ × ℝ ↦ (v.1 + 1) ^ 2 + (v.2 + 1) ^ 2) := by
      fun_prop
    exact le_of_tendsto (hsum.continuousAt.tendsto.comp hc)
      (Eventually.of_forall fun n ↦ (h n).1)
  · have hp' : ∀ᶠ n in atTop, p' n ≠ 0 :=
      hp.eventually (isOpen_ne.mem_nhds hn)
    have ht := (continuousAt_fischerBurmeisterWeights hn).tendsto.comp hp
    exact tendsto_nhds_unique hc (ht.congr' (hp'.mono fun n hn ↦ ((h n).2 hn).symm))

private theorem convex_isFischerBurmeisterWeights (p : ℝ × ℝ) :
    Convex ℝ {c | IsFischerBurmeisterWeights p c} := by
  intro c hc e he s t hs ht hsum
  have hr (a b : ℝ) : (s * a + t * b) ^ 2 ≤ s * a ^ 2 + t * b ^ 2 := by
    have hb := (Even.convexOn_pow (𝕜 := ℝ) (even_two : Even (2 : ℕ))).2
      (mem_univ a) (mem_univ b) hs ht hsum
    simpa only [smul_eq_mul] using hb
  have h₁ : (s • c + t • e).1 + 1 = s * (c.1 + 1) + t * (e.1 + 1) := by
    change s * c.1 + t * e.1 + 1 = _
    nlinarith only [hsum]
  have h₂ : (s • c + t • e).2 + 1 = s * (c.2 + 1) + t * (e.2 + 1) := by
    change s * c.2 + t * e.2 + 1 = _
    nlinarith only [hsum]
  change IsFischerBurmeisterWeights p c at hc
  change IsFischerBurmeisterWeights p e at he
  refine ⟨?_, fun hn ↦ ?_⟩
  · rw [h₁, h₂]
    have hcs := mul_le_mul_of_nonneg_left hc.1 hs
    have hes := mul_le_mul_of_nonneg_left he.1 ht
    linarith only [add_le_add (hr (c.1 + 1) (e.1 + 1)) (hr (c.2 + 1) (e.2 + 1)), hcs, hes, hsum]
  · rw [hc.2 hn, he.2 hn, ← add_smul, hsum, one_smul]

set_option linter.unusedFintypeInType false in
private theorem convex_isFischerBurmeisterLinearModel (F : E → E) (x : E) :
    Convex ℝ {H | IsFischerBurmeisterLinearModel F x H} := by
  intro A hA B hB s t hs ht hst
  obtain ⟨c, hc, hAc⟩ := hA
  obtain ⟨e, he, hBe⟩ := hB
  refine ⟨fun i ↦ s • c i + t • e i, fun i ↦ ?_, fun i v ↦ ?_⟩
  · exact convex_isFischerBurmeisterWeights (x i, F x i) (hc i) (he i) hs ht hst
  · change s * (A v i) + t * (B v i) =
      (s * (c i).1 + t * (e i).1) * v i +
        (s * (c i).2 + t * (e i).2) * fderiv ℝ F x v i
    rw [hAc, hBe]
    ring

/-- Every limiting Jacobian admits the coupled diagonal Fischer–Burmeister row model. -/
theorem limitingJacobianWithin_fischerBurmeisterResidual_subset (hU : IsOpen U)
    (hx : x ∈ U) (hF : ContDiffOn ℝ 1 F U) :
    limitingJacobianWithin (fischerBurmeisterResidual F) U x ⊆
      {H | IsFischerBurmeisterLinearModel F x H} := by
  classical
  rintro H ⟨z, hz, hzx, hH⟩
  let R := fischerBurmeisterResidual F
  have hFa (y : E) (hy : y ∈ U) : ContDiffAt ℝ 1 F y := (hF y hy).contDiffAt (hU.mem_nhds hy)
  choose c hc hr using fun n ↦
    isFischerBurmeisterLinearModel_fderiv (hFa (z n) (hz n).1) (hz n).2
  have hB (n : ℕ) : c n ∈ closedBall (0 : ι → ℝ × ℝ) 2 := by
    apply mem_closedBall_zero_iff.mpr
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
    intro i
    simpa only [Prod.norm_def, Real.norm_eq_abs] using (hc n i).bounds.2.2.1
  obtain ⟨b, _, σ, hσ, hb⟩ := (isCompact_closedBall _ _).tendsto_subseq hB
  have hZX := hzx.comp hσ.tendsto_atTop
  have hFD : Tendsto (fun n ↦ fderiv ℝ F (z (σ n))) atTop (𝓝 (fderiv ℝ F x)) :=
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
      (hU.mem_nhds hx)).tendsto.comp hZX
  have hFX : Tendsto (fun n ↦ F (z (σ n))) atTop (𝓝 (F x)) :=
    (hFa x hx).continuousAt.tendsto.comp hZX
  have hC (i : ι) : Tendsto (fun n ↦ c (σ n) i) atTop (𝓝 (b i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hb
  have hEval (i : ι) : Continuous (fun x : E ↦ x i) :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous
  refine ⟨b, fun i ↦ ?_, fun i v ↦ ?_⟩
  · have he₁ := (hEval i).continuousAt.tendsto.comp hZX
    have he₂ := (hEval i).continuousAt.tendsto.comp hFX
    have h := he₁.prodMk he₂
    rw [← nhds_prod_eq] at h
    exact weights_tendsto h (hC i) (fun n ↦ hc (σ n) i)
  · have h₁ : Tendsto (fun n ↦ ((fderiv ℝ R (z (σ n))) v) i) atTop (𝓝 (H v i)) :=
      (hEval i).continuousAt.tendsto.comp
        ((ContinuousLinearMap.apply ℝ E v).continuous.continuousAt.tendsto.comp
          (hH.comp hσ.tendsto_atTop))
    have h₂ : Tendsto (fun n ↦ ((fderiv ℝ F (z (σ n))) v) i)
        atTop (𝓝 (fderiv ℝ F x v i)) :=
      (hEval i).continuousAt.tendsto.comp
        ((ContinuousLinearMap.apply ℝ E v).continuous.continuousAt.tendsto.comp hFD)
    have h₃ := ((hC i).fst_nhds.mul_const (v i)).add ((hC i).snd_nhds.mul h₂)
    exact tendsto_nhds_unique h₁ (h₃.congr fun n ↦ (hr (σ n) i v).symm)

/-- Every Clarke Jacobian has a coupled diagonal representation, which in
particular lies in the sum of the two diagonal families from the source. -/
theorem clarkeJacobianWithin_fischerBurmeisterResidual_subset
    (hU : IsOpen U) (hx : x ∈ U) (hF : ContDiffOn ℝ 1 F U) :
    clarkeJacobianWithin (fischerBurmeisterResidual F) U x ⊆
      {H | IsFischerBurmeisterLinearModel F x H} :=
  convexHull_min (limitingJacobianWithin_fischerBurmeisterResidual_subset hU hx hF)
    (convex_isFischerBurmeisterLinearModel F x)

/-- The FB merit derivative agrees with multiplication by any Clarke Jacobian. -/
theorem fischerBurmeisterMerit_fderiv_eq_inner_clarke (hU : IsOpen U)
    (hx : x ∈ U) (hF : ContDiffOn ℝ 1 F U)
    {H : E →L[ℝ] E} (hH : H ∈ clarkeJacobianWithin (fischerBurmeisterResidual F) U x) (v : E) :
    fderiv ℝ (fischerBurmeisterMerit F) x v = inner ℝ (fischerBurmeisterResidual F x) (H v) :=
  fischerBurmeisterMerit_fderiv_eq_inner_of_model
    (((hF x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
      (clarkeJacobianWithin_fischerBurmeisterResidual_subset hU hx hF hH) v

end Complementarity
