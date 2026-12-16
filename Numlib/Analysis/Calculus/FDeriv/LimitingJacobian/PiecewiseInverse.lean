/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.LowerBound
import Numlib.Topology.LocalHomeomorphism

/-!
# Piecewise smooth inverses of locally bi-Lipschitz maps
-/

open Filter Set Topology
open scoped NNReal

namespace IsPiecewiseC1WithOn

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]

/-- A locally bi-Lipschitz piecewise `C¹` map has a piecewise `C¹` local inverse.
Each effective piece is inverted by the ordinary inverse function theorem. -/
theorem exists_piecewiseC1_local_inverse
    {f : E → E} {P : ι → E → E} {U : Set E} {a : E}
    (hf : IsPiecewiseC1WithOn f P U) (hU : IsOpen U) (ha : a ∈ U)
    (hInv : IsLocallyLipschitzHomeomorphAtOn U f a)
    (hopen : ∀ {D : Set E} {K L : ℝ≥0}, IsOpen D → LipschitzOnWith K f D →
      AntilipschitzWith L (fun x : D => f x) → IsOpen (f '' D)) :
    ∃ W ⊆ U, IsOpen W ∧ a ∈ W ∧ ∃ V, IsOpen V ∧ f a ∈ V ∧
      ∃ (g : E → E) (Q : locallyEffectivePieces f P U a → E → E) (L : ℝ≥0),
        MapsTo f W V ∧ MapsTo g V W ∧ InvOn g f W V ∧ LipschitzOnWith L g V ∧
        IsPiecewiseC1WithOn g Q V := by
  classical
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨N, hNU, hN, haN, K, L, hLip, hAnti⟩ := hInv
  obtain ⟨S, hSU, hS, haS, hSsel⟩ := hf.exists_effective_selection hU ha
  let I := locallyEffectivePieces f P U a
  have hJ (i : I) : fderiv ℝ (P i) a ∈ limitingJacobianWithin f U a := by
    rw [hf.limitingJacobianWithin_eq hU ha]
    exact mem_image_of_mem _ i.2
  have hLinInj (i : I) : Function.Injective (fderiv ℝ (P i) a) :=
    (limitingJacobianWithin_antilipschitzWith hN haN hLip hAnti (hJ i)).injective
  let A (i : I) : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (fderiv ℝ (P i) a)
    (LinearMap.ker_eq_bot.mpr (hLinInj i)) (LinearMap.range_eq_top.mpr
      ((fderiv ℝ (P i) a).toLinearMap.injective_iff_surjective.mp (hLinInj i)))
  have hC (i : I) : ContDiffAt ℝ 1 (P i) a := (hf.2 i a ha).contDiffAt (hU.mem_nhds ha)
  have hD (i : I) : HasFDerivAt (P i) (A i : E →L[ℝ] E) a := by
    simpa only [A, ContinuousLinearEquiv.coe_ofBijective] using
      (hC i).differentiableAt_one.hasFDerivAt
  let e (i : I) := (hC i).toOpenPartialHomeomorph (P i) (hD i) (by norm_num)
  have haE (i : I) : a ∈ (e i).source :=
    (hC i).mem_toOpenPartialHomeomorph_source (hD i) (by norm_num)
  have hEf (i : I) : f a = P i a :=
    hf.1.locallyEffectivePieces_subset_activePieces (fun i => (hf.2 i).continuousOn) ha i.2
  have hCi (i : I) : ContDiffAt ℝ 1 (fun y => (e i).symm y) (f a) := by
    rw [hEf i]
    exact (hC i).to_localInverse (hD i) (by norm_num)
  choose B hB hCB using fun i => (hCi i).contDiffOn (m := 1) le_rfl (by norm_num)
  let T := (N ∩ S) ∩ ⋂ i : I, (e i).source
  have hTN : T ⊆ N := inter_subset_left.trans inter_subset_left
  have hT : IsOpen T := (hN.inter hS).inter (isOpen_iInter_of_finite fun i => (e i).open_source)
  have haT : a ∈ T := ⟨⟨haN, haS⟩, mem_iInter.mpr haE⟩
  have hTAnti : AntilipschitzWith L (fun x : T => f x) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    exact hAnti.le_mul_dist ⟨x, hTN x.2⟩ ⟨y, hTN y.2⟩
  let V := (f '' T) ∩ ⋂ i : I, interior (B i)
  have hV : IsOpen V := (hopen hT (hLip.mono hTN) hTAnti).inter
    (isOpen_iInter_of_finite fun _ => isOpen_interior)
  have haV : f a ∈ V := ⟨mem_image_of_mem f haT,
    mem_iInter.mpr fun i => mem_interior_iff_mem_nhds.mpr (hB i)⟩
  let W := T ∩ f ⁻¹' V
  have hW : IsOpen W := (hLip.mono hTN).continuousOn.isOpen_inter_preimage hT hV
  have haW : a ∈ W := ⟨haT, haV⟩
  let g := Function.invFunOn f T
  have hSurj : SurjOn f T V := fun _ hy => hy.1
  have hRight : RightInvOn g f V := hSurj.rightInvOn_invFunOn
  have hMem : MapsTo g V T := hSurj.mapsTo_invFunOn
  have hInj : InjOn f T := fun x hx y hy h =>
    congrArg Subtype.val (hTAnti.injective (show f (⟨x, hx⟩ : T) = f (⟨y, hy⟩ : T) from h))
  have hLeft : LeftInvOn g f W := fun _ hx => hInj.leftInvOn_invFunOn hx.1
  have hgLip : LipschitzOnWith L g V := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hh := hTAnti.le_mul_dist (⟨g x, hMem hx⟩ : T) (⟨g y, hMem hy⟩ : T)
    change dist (g x) (g y) ≤ (L : ℝ) * dist (f (g x)) (f (g y)) at hh
    simpa only [hRight hx, hRight hy] using hh
  refine ⟨W, inter_subset_left.trans (hTN.trans hNU), hW, haW, V, hV, haV, g,
    fun i y => (e i).symm y, L, fun _ hx => hx.2, fun y hy => ⟨hMem hy, ?_⟩,
    ⟨hLeft, hRight⟩, hgLip, ⟨⟨hgLip.continuousOn, ?_⟩, ?_⟩⟩
  · change f (g y) ∈ V
    rwa [hRight hy]
  · intro y hy
    have hx := hMem hy
    obtain ⟨i, hi⟩ := hSsel.1.2 (g y) hx.1.2
    change f (g y) = P i (g y) at hi
    have he := (e i).left_inv (mem_iInter.mp hx.2 i)
    change (e i).symm (P i (g y)) = g y at he
    rw [← hi, hRight hy] at he
    exact ⟨i, he.symm⟩
  · intro i
    exact (hCB i).mono fun _ hy => interior_subset (mem_iInter.mp hy.2 i)

end IsPiecewiseC1WithOn
