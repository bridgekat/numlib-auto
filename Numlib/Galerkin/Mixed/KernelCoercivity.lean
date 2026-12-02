/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Forms.LaxMilgram

/-!
# Inverse bounds for mixed operators coercive on the constraint kernel

A bounded right inverse of the constraint lifts the second equation. Lax–Milgram
solves the first equation on the constraint kernel, and Riesz representation
recovers the multiplier. The resulting inverse is estimated in the maximum
norms on the products of unknowns and of right-hand sides.
-/

open scoped InnerProductSpace

namespace ContinuousLinearMap

noncomputable section

variable {V Q : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- A lower bound on the adjoint gives a continuous linear right inverse
with the reciprocal norm bound. -/
theorem exists_rightInverse_norm_le_of_adjoint_lowerBound
    (D : V →L[ℝ] Q) {β : ℝ} (hβ : 0 < β)
    (hD : ∀ q, β * ‖q‖ ≤ ‖D.adjoint q‖) :
    ∃ R : Q →L[ℝ] V, Function.RightInverse R D ∧ ‖R‖ ≤ 1 / β := by
  let a : SesqForm ℝ Q := (innerSL ℝ).bilinearComp D.adjoint D.adjoint
  have ha : a.IsCoerciveWith (β ^ 2) := by
    apply (a.isCoerciveWith_real_iff _).2
    intro q
    change β ^ 2 * ‖q‖ ^ 2 ≤ ⟪D.adjoint q, D.adjoint q⟫_ℝ
    rw [real_inner_self_eq_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hβ.le (norm_nonneg _)) (hD q) 2
  obtain ⟨S, hS, _⟩ := a.exists_solutionEquiv (sq_pos_of_pos hβ) ha
  let R : Q →L[ℝ] V := D.adjoint.comp (S.toContinuousLinearMap.comp (innerSL ℝ))
  have hR : Function.RightInverse R D := by
    intro q
    apply ext_inner_right ℝ
    intro s
    have hs := hS (innerSL ℝ q) s
    change ⟪D.adjoint (S (innerSL ℝ q)), D.adjoint s⟫_ℝ = ⟪q, s⟫_ℝ at hs
    exact (D.adjoint_inner_right (R q) s).symm.trans hs
  refine ⟨R, hR, opNorm_le_bound _ (by positivity) fun q => ?_⟩
  let t := S (innerSL ℝ q)
  have ht : R q = D.adjoint t := rfl
  have henergy : ‖R q‖ ^ 2 = ⟪q, t⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ht, D.adjoint_inner_right, ← ht, hR q]
  rcases (norm_nonneg (R q)).eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  have htbound : ‖t‖ ≤ ‖R q‖ / β := by
    apply (le_div_iff₀ hβ).2
    simpa only [mul_comm, ht] using hD t
  have h := calc
    ‖R q‖ ^ 2 = ⟪q, t⟫_ℝ := henergy
    _ ≤ ‖q‖ * ‖t‖ := real_inner_le_norm _ _
    _ ≤ ‖q‖ * (‖R q‖ / β) := mul_le_mul_of_nonneg_left htbound (norm_nonneg _)
    _ = (1 / β * ‖q‖) * ‖R q‖ := by ring
  rw [pow_two] at h
  exact le_of_mul_le_mul_right h hp

/-- For a mixed operator with momentum row `Av - D* p` and constraint row
given by `Dv`, coercivity of `A` on the kernel of `D` yields an inverse on
both right-hand sides. Here `M` bounds the velocity form and `L` bounds
the divergence lift. -/
theorem exists_equiv_of_mixed_kernel_coercive
    (A : SesqForm ℝ V) (D : V →L[ℝ] Q) (R : Q →L[ℝ] V)
    (J : V × Q →L[ℝ] (V →L[ℝ] ℝ) × (Q →L[ℝ] ℝ))
    {c M L : ℝ} (hc : 0 < c) (hM : ‖A‖ ≤ M) (hL : ‖R‖ ≤ L)
    (hA : ∀ v : D.ker, c * ‖v‖ ^ 2 ≤ A v v) (hR : Function.RightInverse R D)
    (h₁ : ∀ x v, (J x).1 v = A x.1 v - ⟪x.2, D v⟫_ℝ)
    (h₂ : ∀ x q, (J x).2 q = ⟪D x.1, q⟫_ℝ) :
    let Cv := L + (1 + M * L) / c
    ∃ e : (V × Q) ≃L[ℝ] ((V →L[ℝ] ℝ) × (Q →L[ℝ] ℝ)),
      e.toContinuousLinearMap = J ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ max Cv (L * (M * Cv + 1)) := by
  let _ : CompleteSpace D.ker := D.isClosed_ker.completeSpace_coe
  let Cv := L + (1 + M * L) / c
  have hM₀ := (norm_nonneg A).trans hM
  have hL₀ := (norm_nonneg R).trans hL
  have hCv : 0 ≤ Cv := by dsimp [Cv]; positivity
  have hJ₀ : ∀ x, J x = 0 → x = 0 := by
    rintro ⟨v, p⟩ hx
    have hd : D v = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
      simpa only [hx, zero_apply, Prod.fst_zero, Prod.snd_zero] using
        (h₂ (v, p) (D v)).symm
    have hv0 : A v v = 0 := by
      simpa only [hx, zero_apply, Prod.fst_zero, Prod.snd_zero, hd, inner_zero_right,
        sub_zero] using (h₁ (v, p) v).symm
    have hv : v = 0 := by
      have h := hA ⟨v, hd⟩
      change c * ‖v‖ ^ 2 ≤ A v v at h
      rw [hv0] at h
      by_contra hne
      exact (not_lt_of_ge h) (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    have hp : p = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
      have h := h₁ (v, p) (R p)
      rw [hx] at h
      simpa only [zero_apply, Prod.fst_zero, hv, map_zero, hR p,
        zero_sub, zero_eq_neg] using h
    exact Prod.ext hv hp
  have hsolve (y : (V →L[ℝ] ℝ) × (Q →L[ℝ] ℝ)) :
      ∃ x, J x = y ∧ ‖x‖ ≤ max Cv (L * (M * Cv + 1)) * ‖y‖ := by
    let qg := SesqForm.rieszRep y.2
    let v₀ := R qg
    have hv₀ : ‖v₀‖ ≤ L * ‖y‖ := calc
      ‖R qg‖ ≤ ‖R‖ * ‖qg‖ := R.le_opNorm qg
      _ ≤ L * ‖y‖ := by
        rw [SesqForm.norm_rieszRep]
        exact mul_le_mul hL (norm_snd_le y) (norm_nonneg _) hL₀
    let K : SesqForm ℝ D.ker := A.bilinearComp D.ker.subtypeL D.ker.subtypeL
    let fK := (y.1 - A v₀).comp D.ker.subtypeL
    have hK : K.IsCoerciveWith c := (K.isCoerciveWith_real_iff _).mpr hA
    obtain ⟨w, hw, _⟩ := K.laxMilgram fK hc hK
    have hfK : ‖fK‖ ≤ (1 + M * L) * ‖y‖ := calc
      ‖fK‖ ≤ ‖y.1 - A v₀‖ := by
        apply opNorm_le_bound _ (norm_nonneg _)
        intro v
        exact (y.1 - A v₀).le_opNorm (v : V)
      _ ≤ ‖y.1‖ + ‖A v₀‖ := norm_sub_le _ _
      _ ≤ ‖y‖ + M * (L * ‖y‖) :=
        add_le_add (norm_fst_le y)
          ((A.le_opNorm v₀).trans (mul_le_mul hM hv₀ (norm_nonneg _) hM₀))
      _ = _ := by ring
    let v : V := v₀ + w
    have hv : ‖v‖ ≤ Cv * ‖y‖ := calc
      ‖v‖ ≤ ‖v₀‖ + ‖w‖ := norm_add_le _ _
      _ ≤ L * ‖y‖ + ((1 + M * L) * ‖y‖) / c := add_le_add hv₀
        ((K.norm_le_of_forall_apply_eq fK hc hK hw).trans
          (div_le_div_of_nonneg_right hfK hc.le))
      _ = _ := by dsimp [Cv]; ring
    let defect := A v - y.1
    have hdef (z : D.ker) : defect z = 0 := by
      have hz := hw z
      change A (w : V) z = y.1 z - A v₀ z at hz
      change A (v₀ + (w : V)) z - y.1 z = 0
      rw [map_add, add_apply, hz]
      ring
    let p := SesqForm.rieszRep (defect.comp R)
    have hp : ‖p‖ ≤ L * (M * Cv + 1) * ‖y‖ := calc
      ‖p‖ = ‖defect.comp R‖ := SesqForm.norm_rieszRep _
      _ ≤ ‖defect‖ * ‖R‖ := opNorm_comp_le _ _
      _ ≤ (M * (Cv * ‖y‖) + ‖y‖) * L := by
        refine mul_le_mul ?_ hL (norm_nonneg _) (by positivity)
        exact (norm_sub_le _ _).trans (add_le_add
          ((A.le_opNorm v).trans (mul_le_mul hM hv (norm_nonneg _) hM₀)) (norm_fst_le y))
      _ = _ := by ring
    refine ⟨(v, p), Prod.ext ?_ ?_, ?_⟩
    · ext z
      rw [h₁]
      have hzk : D (z - R (D z)) = 0 := by rw [map_sub, hR, sub_self]
      have hz := hdef ⟨z - R (D z), hzk⟩
      change defect (z - R (D z)) = 0 at hz
      rw [map_sub, sub_eq_zero] at hz
      have he : ⟪p, D z⟫_ℝ = defect z :=
        (SesqForm.inner_rieszRep (defect.comp R) (D z)).trans hz.symm
      change A v z - ⟪p, D z⟫_ℝ = y.1 z
      rw [he]
      change A v z - (A v z - y.1 z) = y.1 z
      ring
    · ext q
      rw [h₂]
      change ⟪D (R qg + (w : V)), q⟫_ℝ = y.2 q
      rw [map_add, hR, show D (w : V) = 0 from w.property, add_zero]
      exact SesqForm.inner_rieszRep y.2 q
    · rw [Prod.norm_def]
      exact max_le ((hv).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        ((hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hbij : Function.Bijective J := by
    refine ⟨?_, fun y => by obtain ⟨x, hx, _⟩ := hsolve y; exact ⟨x, hx⟩⟩
    intro x y hxy
    apply sub_eq_zero.mp
    apply hJ₀
    rw [map_sub, hxy, sub_self]
  let e := ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2)
  have he : e.toContinuousLinearMap = J := rfl
  refine ⟨e, he, opNorm_le_bound _ ((by positivity : 0 ≤ Cv).trans (le_max_left _ _))
    fun y => ?_⟩
  obtain ⟨x, hx, hnorm⟩ := hsolve y
  have hxy : e.symm y = x := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact hx.symm
  exact hxy.symm ▸ hnorm

end

end ContinuousLinearMap
