/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Energy
import Numlib.Analysis.InnerProductSpace.Projection.ParametricConstraints
import Numlib.Analysis.Variational.Inequality.Gap.Linearized

/-!
# Continuity of the linearized gap and its maximizer
-/

open Set

namespace LinearizedGap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Finite ι] {U : Set E} {g : ι → E → ℝ} {A : E →ₗ[ℝ] E} {F : E → E}

/-- A Slater point gives continuity of the linearized gap and its maximizing point
on the parameter domain. -/
theorem continuous_maximizer_and_value_of_slater (hA : A.IsSymmetricCoercive) (hU : IsOpen U)
    (hg : ∀ i, ContDiffOn ℝ 1 (g i) U) (hconv : ∀ i, ConvexOn ℝ U (g i))
    (hF : ContinuousOn F U) {s : E} (hs : s ∈ U) (hstrict : ∀ i, g i s < 0) :
    ∃ hne : ∀ p : U, (linearizedFeasible g p).Nonempty,
      Continuous (fun p : U => RegularizedGap.maximizer (hne p)
        (isClosed_linearizedFeasible g p) (convex_linearizedFeasible g p) hA.isCoercive F p) ∧
      ContinuousOn (value g A F) U := by
  let W := WithEnergy A hA
  let e : E ≃ₗ[ℝ] W := WithEnergy.equiv A hA
  let B := RegularizedGap.linearEquivOfCoercive A hA.isCoercive
  let z (p : U) := (p : E) - B.symm (F p)
  let L := fun (i : ι) (zp : W × U) =>
    g i zp.2 + fderiv ℝ (g i) zp.2 (e.symm zp.1 - (zp.2 : E))
  let K (p : U) : Set W := {w | ∀ i, L i (w, p) ≤ 0}
  have hecont : Continuous e ∧ Continuous e.symm :=
    WithEnergy.continuous_equiv (A := A.toContinuousLinearMap) hA
  have hstrictL (p : U) (i : ι) : L i (e s, p) < 0 := by
    have hd := ((hg i).differentiableOn (by norm_num) p p.2).differentiableAt (hU.mem_nhds p.2)
    have hsup := affine_le_of_convexOn (hconv i) p.2 hs hd.hasFDerivAt
    simpa only [L, LinearEquiv.symm_apply_apply] using hsup.trans_lt (hstrict i)
  have hne (p : U) : (linearizedFeasible g p).Nonempty :=
    ⟨s, fun i => by simpa only [L, LinearEquiv.symm_apply_apply] using (hstrictL p i).le⟩
  have hLc (i : ι) : Continuous (L i) := by
    have hg₀ := (hg i).continuousOn.domRestrict
    have hgd := ((hg i).continuousOn_fderiv_of_isOpen hU (by norm_num)).domRestrict
    exact (hg₀.comp continuous_snd).add ((hgd.comp continuous_snd).clm_apply
      ((hecont.2.comp continuous_fst).sub (continuous_subtypeVal.comp continuous_snd)))
  have hLcv (p : U) (i : ι) : ConvexOn ℝ univ (fun w => L i (w, p)) := by
    let l := (fderiv ℝ (g i) p).toLinearMap.comp e.symm.toLinearMap
    have hl : ConvexOn ℝ univ (fun w : W => l w) := l.convexOn (convex_univ)
    have he : (fun w => L i (w, p)) = fun w => l w + (g i p - fderiv ℝ (g i) p p) := by
      funext w
      dsimp only [L, l, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        ContinuousLinearMap.coe_coe]
      rw [map_sub]
      ring
    rw [he]
    exact hl.add_const _
  have hz : Continuous z :=
    continuous_subtypeVal.sub
      (B.symm.toLinearMap.continuous_of_finiteDimensional.comp hF.domRestrict)
  let y (p : U) := RegularizedGap.maximizer (hne p) (isClosed_linearizedFeasible g p)
    (convex_linearizedFeasible g p) hA.isCoercive F p
  have hy (p : U) : bestApprox (K p) (e (z p)) = e (y p) := by
    have hm := RegularizedGap.maximizer_spec (hne p) (isClosed_linearizedFeasible g p)
      (convex_linearizedFeasible g p) hA.isCoercive F (p : E)
    have hK : K p = e '' linearizedFeasible g p := by
      ext w
      constructor
      · intro hw
        exact ⟨e.symm w, hw, e.apply_symm_apply w⟩
      · rintro ⟨v, hv, rfl⟩
        exact fun i => by simpa only [L, LinearEquiv.symm_apply_apply] using hv i
    have hcl : IsClosed (e '' linearizedFeasible g p) := by
      rw [show e '' linearizedFeasible g p = e.symm ⁻¹' linearizedFeasible g p from
        e.toEquiv.image_eq_preimage_symm _]
      exact (isClosed_linearizedFeasible g p).preimage hecont.2
    rw [hK]
    refine (bestApprox_eq_iff ((hne p).image e) hcl
      ((convex_linearizedFeasible g p).linear_image e.toLinearMap)).mpr ?_
    refine ⟨mem_image_of_mem _ hm.1, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [← map_sub, ← map_sub, WithEnergy.inner_equiv]
    change inner ℝ (A (z p - y p)) (w - y p) ≤ 0
    have hload : A (z p) = A p - F p := by
      change A ((p : E) - B.symm (F p)) = _
      rw [map_sub, show A (B.symm (F p)) = F p from B.apply_symm_apply _]
    have hv := hm.2 w hw
    change 0 ≤ inner ℝ (F p + A (y p - p)) (w - y p) at hv
    rw [map_sub, inner_add_left, inner_sub_left] at hv
    rw [map_sub, hload, inner_sub_left, inner_sub_left]
    linarith only [hv]
  have hproject : Continuous (fun p : U => bestApprox (K p) (e (z p))) := by
    rw [continuous_iff_continuousAt]
    intro p
    have hp := continuousAt_bestApprox_parametricFeasible_of_strict hLc hLcv (hstrictL p) (e (z p))
    exact hp.comp₂ continuousAt_id (hecont.1.comp hz).continuousAt
  have hyc : Continuous y := by
    have hh := hecont.2.comp hproject
    convert hh using 1
    ext p
    simp only [Function.comp_apply, hy, LinearEquiv.symm_apply_apply]
  refine ⟨hne, hyc, continuousOn_iff_continuous_domRestrict.mpr ?_⟩
  have hsub := continuous_subtypeVal.sub hyc
  have hquad : Continuous (fun p : U => inner ℝ (A ((p : E) - y p)) ((p : E) - y p)) :=
    (A.continuous_of_finiteDimensional.comp hsub).inner hsub
  have hoo : Continuous (fun p : U => RegularizedGap.objective A F p (y p)) :=
    (hF.domRestrict.inner hsub).sub (continuous_const.mul hquad)
  convert hoo using 1
  ext p
  exact RegularizedGap.value_eq_objective_maximizer (hne p) (isClosed_linearizedFeasible g p)
    (convex_linearizedFeasible g p) hA.isCoercive hA.isSymmetric F p

end LinearizedGap
