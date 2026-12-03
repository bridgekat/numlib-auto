/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ClarkeChain
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Existence
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Clarke
import Numlib.Nonlinear.Newton.LinearApproximation
import Numlib.Nonlinear.Newton.LinearInverseBounds
import Numlib.Nonlinear.Newton.UniformModelRemainder

/-!
# Linear Newton models from generalized Jacobians

The Bouligand and Clarke Jacobian models yield the same first-order
and quadratic residual estimates near a semismooth point. Localizing
the Jacobian to a Lipschitz neighborhood records the local statement
while keeping the model family defined throughout the ambient space.
-/

open Asymptotics Filter Metric Set Topology
open scoped NNReal

namespace Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {G : E → F} {U W : Set E} {a : E}

/-- The Bouligand or Clarke Jacobian on a neighborhood and the singleton
zero model outside that neighborhood. -/
noncomputable def localizedJacobian (G : E → F) (U W : Set E) (convexify : Bool)
    (x : E) : Set (E →L[ℝ] F) := by
  classical
  exact if x ∈ W then
    if convexify then clarkeJacobianWithin G U x else limitingJacobianWithin G U x
  else {0}

/-- A local Lipschitz bound gives upper hemicontinuity of the Bouligand Jacobian. -/
theorem upperHemicontinuousAt_limitingJacobianWithin_of_lipschitzOnWith
    {K : NNReal} (hW : IsOpen W) (haW : a ∈ W) (hK : LipschitzOnWith K G W) :
    UpperHemicontinuousAt (limitingJacobianWithin G U) a := by
  rw [upperHemicontinuousAt_iff]
  intro S hS
  obtain ⟨O, hO, haO, hOS⟩ := mem_nhdsSet_iff_exists.mp hS
  have h := limitingJacobianWithin_eventually_subset_of_isOpen hW haW hK hO haO
  exact h.mono fun x hx => mem_of_superset (hO.mem_nhdsSet.mpr hx) hOS

/-- Both generalized Jacobian families give linear Newton approximations,
with a quadratic model when the residual is strongly semismooth. -/
theorem isLinearApproximationAt_localizedJacobian (hU : IsOpen U) (hW : IsOpen W)
    (hWU : W ⊆ U) (ha : a ∈ W) {K : NNReal} (hK : LipschitzOnWith K G W)
    (hG : IsSemismoothAt G a) (convexify : Bool) :
    let T := localizedJacobian G U W convexify
    IsLinearApproximationAt G T a ∧
      (IsStronglySemismoothAt G a →
        StrongApproximationAt G (fun x => (fun H : E →L[ℝ] F => (H : E → F)) '' T x) a) := by
  classical
  let J (x : E) := if convexify then clarkeJacobianWithin G U x else limitingJacobianWithin G U x
  let T := localizedJacobian G U W convexify
  let M (x : E) := (fun H : E →L[ℝ] F => (H : E → F)) '' T x
  have hTJ (x : E) (hx : x ∈ W) : T x = J x := by simp [T, J, localizedJacobian, hx]
  have hnonempty (x : E) : (T x).Nonempty := by
    by_cases hx : x ∈ W
    · rw [hTJ x hx]
      have hne := limitingJacobianWithin_nonempty_of_lipschitzOnWith hU (hWU hx)
        (hW.mem_nhds hx) hK
      by_cases h : convexify
      · simpa only [J, ite_eq_left h] using
          hne.mono (limitingJacobianWithin_subset_clarkeJacobianWithin (f := G) (U := U) (a := x))
      · simpa only [J, ite_eq_right h] using hne
    · simp [T, localizedJacobian, hx]
  have hcompact (x : E) : IsCompact (T x) := by
    by_cases hx : x ∈ W
    · rw [hTJ x hx]
      by_cases h : convexify
      · simpa only [J, ite_eq_left h] using
          isCompact_clarkeJacobianWithin_of_lipschitzOnWith (U := U) (hW.mem_nhds hx) hK
      · simpa only [J, ite_eq_right h] using
          isCompact_limitingJacobianWithin (U := U) hW hx hK
    · simp [T, localizedJacobian, hx]
  have hUHC : UpperHemicontinuousAt T a := by
    have hJ : UpperHemicontinuousAt J a := by
      by_cases h : convexify
      · simpa only [J, ite_eq_left h] using
          upperHemicontinuousAt_clarkeJacobianWithin_of_lipschitzOnWith (U := U) (hW.mem_nhds ha) hK
      · simpa only [J, ite_eq_right h] using
          upperHemicontinuousAt_limitingJacobianWithin_of_lipschitzOnWith (U := U) hW ha hK
    rw [upperHemicontinuousAt_iff] at hJ ⊢
    intro S hS
    rw [hTJ a ha] at hS
    filter_upwards [hJ S hS, hW.mem_nhds ha] with x hx hxW
    rwa [hTJ x hxW]
  have hsubset : ∀ᶠ x in 𝓝 a, T x ⊆ clarkeJacobianWithin G U x := by
    filter_upwards [hW.mem_nhds ha] with x hx
    rw [hTJ x hx]
    by_cases h : convexify
    · simp only [J, ite_eq_left h, subset_refl]
    · simp only [J, ite_eq_right h]
      exact limitingJacobianWithin_subset_clarkeJacobianWithin
  have hB := hG.1.self_of_nhds
  have hlinear : ApproximationAt G M a := by
    have hMne : ∀ᶠ x in 𝓝 a, (M x).Nonempty :=
      Eventually.of_forall fun x => (hnonempty x).image _
    have hMz : ∀ᶠ x in 𝓝 a, ∀ H ∈ M x, H 0 = 0 := by
      refine Eventually.of_forall fun x H hH => ?_
      obtain ⟨A, _, heq⟩ := hH
      rw [← heq]
      exact map_zero A
    apply approximationAt_of_eventually_norm_remainder_le hMne hMz
    intro ε hε
    have hs := (clarke_directional_iff_clarke_residual (U := U) hB).mp (fun δ hδ => by
      have hb : ∀ᶠ x in 𝓝 a, ‖radialDerivativeError G a x‖ ≤ δ * ‖x - a‖ ^ (0 + 1) := by
        simpa only [Nat.zero_add, pow_one] using hG.2.bound hδ
      simpa only [Nat.zero_add, pow_one] using eventually_norm_sub_clarke_apply_le (U := U) hB hb)
    filter_upwards [hs ε hε, hsubset] with x hx hxS
    rintro _ ⟨A, hA, rfl⟩
    change ‖G x + A (a - x) - G a‖ ≤ ε * ‖x - a‖
    rw [show a - x = -(x - a) by rw [neg_sub], map_neg]
    convert hx A (hxS hA) using 1
    congr 1
    abel
  refine ⟨⟨⟨K, W, hW.mem_nhds ha, hK⟩, hlinear, hnonempty, hcompact, hUHC⟩, fun hS => ?_⟩
  obtain ⟨C, hC, hrad⟩ := hS.2
  obtain ⟨D, hD, hf⟩ := hS.isBigO_radialFunctionError.exists_pos
  have hder := eventually_norm_sub_clarke_apply_le (k := 1) (U := U) hB hrad
  refine ⟨C + D, by positivity, ?_⟩
  filter_upwards [hder, hf.bound, hsubset] with x hd hF hxS
  refine ⟨(hnonempty x).image _, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨map_zero A, ?_⟩
  let e := x - a
  have hD' : ‖radialFunctionError G a x‖ ≤ D * ‖e‖ ^ 2 := by
    change ‖radialFunctionError G a x‖ ≤ D * ‖‖e‖ ^ 2‖ at hF
    rwa [Real.norm_of_nonneg (sq_nonneg ‖e‖)] at hF
  have heq : G x + A (a - x) - G a =
      radialFunctionError G a x - (A e - bouligandDerivative G a e) := by
    rw [show a - x = -e by simp [e], map_neg, radialFunctionError]
    dsimp only [e]
    abel
  rw [heq]
  exact (norm_sub_le _ _).trans
    ((add_le_add hD' (hd A (hxS hA))).trans_eq (by simp only [e, Nat.reduceAdd]; ring))

/-- At a semismooth point, the Clarke Jacobians give first-order and
strong remainder estimates and locally uniform inverse bounds. -/
theorem IsSemismoothAt.clarke_model_data {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] {U : Set Q} {G : Q → Q} {a : Q}
    (hU : IsOpen U) (ha : a ∈ U) (hG : IsSemismoothAt G a)
    (hreg : ∀ A ∈ clarkeJacobianWithin G U a, Function.Injective A) :
    let J := clarkeJacobianWithin G U
    let M x := (fun H : Q →L[ℝ] Q => (H : Q → Q)) '' J x
    ApproximationAt G M a ∧ (IsStronglySemismoothAt G a → StrongApproximationAt G M a) ∧
      ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ A ∈ J x, ∃ e : Q ≃L[ℝ] Q,
        (e : Q →L[ℝ] Q) = A ∧ ‖(e.symm : Q →L[ℝ] Q)‖ ≤ C := by
  classical
  obtain ⟨K, W, hW, hK⟩ := hG.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (hU.mem_nhds ha))
  have hV := hball.trans inter_subset_right
  let J := clarkeJacobianWithin G U
  let T := localizedJacobian G U (ball a r) true
  let M (S : Q → Set (Q →L[ℝ] Q)) (x : Q) := (fun H : Q →L[ℝ] Q => (H : Q → Q)) '' S x
  have hT : IsLinearApproximationAt G T a ∧
      (IsStronglySemismoothAt G a → StrongApproximationAt G (M T) a) :=
    isLinearApproximationAt_localizedJacobian hU isOpen_ball hV
      (mem_ball_self hr) (hK.mono (hball.trans inter_subset_left)) hG true
  have heq (x : Q) (hx : x ∈ ball a r) : T x = J x := by
    simp [T, J, localizedJacobian, hx]
  have hmodel : ApproximationAt G (M J) a := by
    obtain ⟨μ, hμ, hμ0, hμpos, hbound⟩ := hT.1.approximation
    refine ⟨μ, hμ, hμ0, hμpos, ?_⟩
    filter_upwards [hbound, ball_mem_nhds a hr] with x hx hxB
    simpa only [M, heq x hxB] using hx
  have hstrong (h : IsStronglySemismoothAt G a) : StrongApproximationAt G (M J) a := by
    obtain ⟨C, hC, hbound⟩ := hT.2 h
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound, ball_mem_nhds a hr] with x hx hxB
    simpa only [M, heq x hxB] using hx
  obtain ⟨C, hC, hreg'⟩ := exists_eventually_uniformly_invertible_linearModels
    (hT.1.compact a) hT.1.upperHemicontinuousAt
    (by rw [heq a (mem_ball_self hr)]; exact hreg)
  have hinv : ∀ᶠ x in 𝓝 a, ∀ A ∈ J x, ∃ e : Q ≃L[ℝ] Q,
      (e : Q →L[ℝ] Q) = A ∧ ‖(e.symm : Q →L[ℝ] Q)‖ ≤ C := by
    filter_upwards [hreg', ball_mem_nhds a hr] with x hx hxB
    intro A hA
    obtain ⟨e, he, _, hi⟩ := hx A ((heq x hxB).symm ▸ hA)
    exact ⟨e, he, hi⟩
  exact ⟨hmodel, hstrong, C, hC, hinv⟩

end Newton
