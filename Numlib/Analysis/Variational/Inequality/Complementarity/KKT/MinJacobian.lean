/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.ClarkeStability
import Numlib.Analysis.Variational.Inequality.Complementarity.MinSelection

/-!
# Limiting Jacobian of the minimum KKT residual
-/

open Filter Set Topology

namespace Complementarity.KKT

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

local notation "X" => EuclideanSpace ℝ (κ ⊕ ι)
local notation "U" => EuclideanSpace ℝ κ
local notation "V" => EuclideanSpace ℝ ι

omit [Fintype κ] [Fintype ι] in
/-- Assemble the free field and slack rows before taking the minimum. -/
def mixedMinSlackField (G : X → U) (H : X → V) (x : X) : X :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ G x i) (fun i ↦ H x i))

omit [Fintype κ] [Fintype ι] in
/-- Assemble the free field and multiplier rows before taking the minimum. -/
def mixedMinMultiplierField (G : X → U) (x : X) : X :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ G x i) (fun i ↦ x (Sum.inr i)))

omit [Fintype κ] [Fintype ι] in
/-- The free equations and the minimum of each slack-multiplier pair. -/
noncomputable def mixedMinResidual (G : X → U) (H : X → V) : X → X :=
  minResidual (mixedMinSlackField G H) (mixedMinMultiplierField G)

variable {G : EuclideanSpace ℝ (κ ⊕ ι) → EuclideanSpace ℝ κ}
  {H : EuclideanSpace ℝ (κ ⊕ ι) → EuclideanSpace ℝ ι}

private theorem contDiff_mixedMinSlackField (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) :
    ContDiff ℝ 1 (mixedMinSlackField G H) := by
  apply (contDiff_piLp 2).mpr
  rintro (i | i)
  · exact (EuclideanSpace.proj i).contDiff.comp hG
  · exact (EuclideanSpace.proj i).contDiff.comp hH

private theorem contDiff_mixedMinMultiplierField (hG : ContDiff ℝ 1 G) :
    ContDiff ℝ 1 (mixedMinMultiplierField G) := by
  apply (contDiff_piLp 2).mpr
  rintro (i | i)
  · exact (EuclideanSpace.proj i).contDiff.comp hG
  · exact (EuclideanSpace.proj (Sum.inr i) : X →L[ℝ] ℝ).contDiff

/-- Every coordinate mask selecting the minimum at the base point occurs
on open sets arbitrarily close to the point. Thus the limiting Jacobian
consists of exactly the derivatives of the active masks. -/
theorem limitingJacobianWithin_mixedMinResidual (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (hfree : ∀ z l, H (replaceMultipliers z l) = H z) (x : X) :
    let S := mixedMinSlackField G H
    let M := mixedMinMultiplierField G
    limitingJacobianWithin (mixedMinResidual G H) univ x =
      (fun b ↦ minJacobian (fderiv ℝ S) (fderiv ℝ M) b x) ''
        activePieces (mixedMinResidual G H) (minPiece S M) x := by
  let S := mixedMinSlackField G H
  let M := mixedMinMultiplierField G
  let P := minPiece S M
  let R := mixedMinResidual G H
  have hS := contDiff_mixedMinSlackField hG hH
  have hM := contDiff_mixedMinMultiplierField hG
  have hR : IsPiecewiseC1WithOn R P univ := by
    refine ⟨isFiniteSelectionOn_minResidual hS.continuous.continuousOn
      hM.continuous.continuousOn, fun b ↦ ?_⟩
    exact ((coordinateSelection b).contDiff.comp (hS.prodMk hM)).contDiffOn
  have hA : locallyEffectivePieces R P univ x = activePieces R P x := by
    refine subset_antisymm
      (hR.1.locallyEffectivePieces_subset_activePieces (fun b ↦ (hR.2 b).continuousOn) (mem_univ _))
      ?_
    intro b hb
    have hb' := activePieces_minResidual_iff.mp hb
    let W := ⋂ i : ι, {z : X | if b (Sum.inr i) then H z i < z (Sum.inr i)
      else z (Sum.inr i) < H z i}
    have hW : IsOpen W := by
      apply isOpen_iInter_of_finite
      intro i
      have hc : Continuous (fun z : X ↦ H z i) :=
        (EuclideanSpace.proj i).continuous.comp hH.continuous
      have hm : Continuous (fun z : X ↦ z (Sum.inr i)) :=
        (EuclideanSpace.proj (Sum.inr i)).continuous
      by_cases hbi : b (Sum.inr i) = true
      · simpa only [ite_eq_left hbi] using isOpen_lt hc hm
      · simpa only [ite_eq_right hbi] using isOpen_lt hm hc
    have hsub : W ⊆ {z | z ∈ (univ : Set X) ∧ b ∈ activePieces R P z} := by
      intro z hz
      refine ⟨mem_univ _, activePieces_minResidual_iff.mpr fun j ↦ ?_⟩
      cases j with
      | inl i =>
        change (if b (Sum.inl i) then G z i ≤ G z i else G z i ≤ G z i)
        split_ifs <;> rfl
      | inr i =>
        have hi := mem_iInter.mp hz i
        change (if b (Sum.inr i) then H z i < z (Sum.inr i) else z (Sum.inr i) < H z i) at hi
        change (if b (Sum.inr i) then H z i ≤ z (Sum.inr i) else z (Sum.inr i) ≤ H z i)
        split_ifs at hi ⊢ <;> exact hi.le
    let v : X := WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun i ↦ if b (Sum.inr i) then 1 else -1))
    let t (k : ℕ) := (1 / 2 : ℝ) ^ k
    let z (k : ℕ) := x + t k • v
    have ht k : 0 < t k := by dsimp [t]; positivity
    have hz : Tendsto z atTop (𝓝 x) := by
      have hlim : Tendsto t atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hv : Tendsto (fun _ : ℕ ↦ v) atTop (𝓝 v) := tendsto_const_nhds
      have hx : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
      simpa only [zero_smul, add_zero] using hx.add (hlim.smul hv)
    have hzW (k : ℕ) : z k ∈ W := by
      have he : z k = replaceMultipliers x (fun i ↦ x (Sum.inr i) + t k * v (Sum.inr i)) := by
        ext j
        rcases j with j | j
        · change x (Sum.inl j) + t k * 0 = x (Sum.inl j)
          simp
        · rfl
      refine mem_iInter.mpr fun i ↦ ?_
      have hi := hb' (Sum.inr i)
      change (if b (Sum.inr i) then H x i ≤ x (Sum.inr i) else x (Sum.inr i) ≤ H x i) at hi
      change (if b (Sum.inr i) then H (z k) i < z k (Sum.inr i) else z k (Sum.inr i) < H (z k) i)
      rw [he, hfree]
      change (if b (Sum.inr i) then H x i < x (Sum.inr i) + t k *
        (if b (Sum.inr i) then 1 else -1) else x (Sum.inr i) + t k *
        (if b (Sum.inr i) then 1 else -1) < H x i)
      split_ifs at hi ⊢ <;> linarith only [hi, ht k]
    have hcl : x ∈ closure W := mem_closure_of_tendsto hz (Eventually.of_forall hzW)
    exact closure_mono (interior_maximal hsub hW) hcl
  rw [hR.limitingJacobianWithin_eq isOpen_univ (mem_univ _), hA]
  congr 1
  funext b
  exact (minPiece_hasFDerivAt (hS.differentiable one_ne_zero x).hasFDerivAt
    (hM.differentiable one_ne_zero x).hasFDerivAt b).fderiv

set_option linter.unusedFintypeInType false in
private theorem fderiv_apply_proj {J Y : Type*} [Fintype J]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Y → EuclideanSpace ℝ J} {x : Y}
    (hF : DifferentiableAt ℝ F x) (j : J) (v : Y) :
    fderiv ℝ F x v j = fderiv ℝ (fun y ↦ F y j) x v := by
  let p : EuclideanSpace ℝ J →L[ℝ] ℝ := EuclideanSpace.proj j
  change _ = fderiv ℝ (p ∘ F) x v
  rw [(p.hasFDerivAt.comp x hF.hasFDerivAt).fderiv]
  rfl

private theorem minJacobian_eq_weightedJacobian (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (b : κ ⊕ ι → Bool) (x : X) :
    minJacobian (fderiv ℝ (mixedMinSlackField G H)) (fderiv ℝ (mixedMinMultiplierField G)) b x =
      weightedJacobian G H x (fun i ↦ if b (Sum.inr i) then (0, 1) else (1, 0)) := by
  have hS := (contDiff_mixedMinSlackField hG hH).differentiable one_ne_zero x
  have hM := (contDiff_mixedMinMultiplierField hG).differentiable one_ne_zero x
  ext v j
  rw [minJacobian_apply, fderiv_apply_proj hS, fderiv_apply_proj hM]
  cases j with
  | inl i =>
    change (if b (Sum.inl i) then fderiv ℝ (fun y ↦ G y i) x v
      else fderiv ℝ (fun y ↦ G y i) x v) = _
    rw [ite_self, ← fderiv_apply_proj (hG.differentiable one_ne_zero x)]
    rfl
  | inr i =>
    change (if b (Sum.inr i) then fderiv ℝ (fun y ↦ H y i) x v
      else fderiv ℝ (fun y : X ↦ y (Sum.inr i)) x v) = _
    rw [← fderiv_apply_proj (hH.differentiable one_ne_zero x)]
    let p : X →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr i)
    have he : fderiv ℝ (fun y : X ↦ y (Sum.inr i)) x = p := p.hasFDerivAt.fderiv
    rw [he]
    by_cases hb : b (Sum.inr i) = true <;>
      simp [hb, p, weightedJacobian, Numlib.Optimization.fischerBurmeisterLinear_apply]

/-- The minimum Jacobian family chooses between the slack and multiplier rows.
A mask must choose the smaller argument and can choose either at a tie. -/
noncomputable def mixedMinJacobianModels (G : X → U) (H : X → V) (x : X) :
    Set (X →L[ℝ] X) :=
  {A | ∃ b : ι → Bool, (∀ i, if b i then H x i ≤ x (Sum.inr i) else x (Sum.inr i) ≤ H x i) ∧
    A = weightedJacobian G H x (fun i ↦ if b i then (0, 1) else (1, 0))}

/-- The limiting minimum Jacobian is exactly the family of admissible KKT row
selections. -/
theorem limitingJacobianWithin_mixedMinResidual_eq_models (hG : ContDiff ℝ 1 G)
    (hH : ContDiff ℝ 1 H) (hfree : ∀ z l, H (replaceMultipliers z l) = H z) (x : X) :
    limitingJacobianWithin (mixedMinResidual G H) univ x = mixedMinJacobianModels G H x := by
  rw [limitingJacobianWithin_mixedMinResidual hG hH hfree x]
  ext A
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨fun i ↦ b (Sum.inr i), fun i ↦ activePieces_minResidual_iff.mp hb (Sum.inr i),
      minJacobian_eq_weightedJacobian hG hH b x⟩
  · rintro ⟨b, hb, rfl⟩
    let b' : κ ⊕ ι → Bool := Sum.elim (fun _ ↦ true) b
    refine ⟨b', activePieces_minResidual_iff.mpr ?_, minJacobian_eq_weightedJacobian hG hH b' x⟩
    rintro (i | i)
    · exact le_rfl
    · exact hb i

end Complementarity.KKT
