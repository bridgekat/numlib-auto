/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.ShiftModelNecessity
import Numlib.Analysis.Variational.Inequality.Sensitivity.NormalStability
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section01.ClarkeStrongStability

/-!
# Strong stability through the KKT generalized Jacobians and determinant signs
-/

open Complementarity Complementarity.KKT Numlib.Optimization Set

namespace FacchineiPang.Chapter10

variable {n e m : ℕ}
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : Fin e → EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

local notation "X" => EuclideanSpace ℝ ((Fin n ⊕ Fin e) ⊕ Fin m)

/-- **Corollary 10.1.6** of [facchinei2003finite]. A KKT triple is strongly
stable exactly when all Fischer–Burmeister Clarke Jacobians are nonsingular. -/
theorem corollary_10_1_6 (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) (z : X)
    (hz : fischerBurmeisterResidual F h g z = 0) :
    IsVIStronglyStableSolution mixedComplementarityOrthant
        (mixedComplementarityField (freeField F h g) (slackField g)) z ↔
      ∀ A ∈ clarkeJacobianWithin (fischerBurmeisterResidual F h g) univ z, IsUnit A := by
  refine ⟨?_, corollary_10_1_6_of_clarke_isUnit hF hh hg z hz⟩
  intro hs
  have hG := contDiff_freeField hF hh hg
  have hH := contDiff_slackField (e := Fin e) (fun i => (hg i).of_le (by norm_num))
  have hM := (contDiff_mixedComplementarityField hG hH).continuous
  exact (theorem_10_1_5 hF hh hg z hz).2.mp fun _ hA =>
    fischerBurmeisterModels_isUnit_of_isVIStronglyRegularSolution hG hH
      (hs.isVIStronglyRegularSolution hM) hA

/-- **Lemma 10.1.2** of [facchinei2003finite]. Strong stability of a KKT
triple is equivalent to the common nonzero determinant sign for the
selected KKT Jacobians containing the positive multipliers and any subset
of the biactive multipliers. -/
theorem lemma_10_1_2 (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) (z : X)
    (hz : fischerBurmeisterResidual F h g z = 0) :
    IsVIStronglyStableSolution mixedComplementarityOrthant
        (mixedComplementarityField (freeField F h g) (slackField g)) z ↔
      let M := mixedFieldJacobian (freeField F h g) (slackField g) z
      let G : Fin m → ℝ := fun i => -slackField (e := Fin e) g z i
      let l : Fin m → ℝ := fun i => z (Sum.inr i)
      ∀ J ⊆ biactive G l, 0 < selectedDet M (positive G l) * selectedDet M (positive G l ∪ J) := by
  let H := slackField (e := Fin e) g
  let G : Fin m → ℝ := fun i => -H z i
  let l : Fin m → ℝ := fun i => z (Sum.inr i)
  let M := mixedFieldJacobian (freeField F h g) H z
  have hESSC := (corollary_10_1_6 hF hh hg z hz).trans
    ((theorem_10_1_5 hF hh hg z hz).1.trans (theorem_10_1_5 hF hh hg z hz).2).symm
  change IsVIStronglyStableSolution mixedComplementarityOrthant
      (mixedComplementarityField (freeField F h g) H) z ↔
      ∀ J ⊆ biactive G l, 0 < selectedDet M (positive G l) * selectedDet M (positive G l ∪ J)
  rw [hESSC]
  change HasExtendedStrongStability M (positive G l) (biactive G l)
    (Complementarity.KKT.residual G l) ↔ _
  have hres : Complementarity.KKT.residual G l = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i
    have he : fischerBurmeister (l i) (-G i) = 0 := by
      rw [show -G i = H z i by exact neg_neg _]
      exact congrArg (fun x : X => x (Sum.inr i)) hz
    obtain ⟨hlo, hgo, hmul⟩ := fischerBurmeister_eq_zero_iff.mp he
    rcases lt_or_eq_of_le hlo with hp | hl
    · have hg0 := neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hp.ne')
      simp [Complementarity.KKT.residual, positive, hg0, hp]
    · have hl0 : l i = 0 := hl.symm
      rcases lt_or_eq_of_le hgo with hgn | hg0
      · have hneg : G i < 0 := neg_pos.mp hgn
        simp [Complementarity.KKT.residual, inactive, hneg, hl0]
      · have hg0 : G i = 0 := neg_eq_zero.mp hg0.symm
        simp [Complementarity.KKT.residual, biactive, hg0, hl0]
  rw [hres, HasExtendedStrongStability, Finset.union_empty]
  refine ⟨And.left, fun hSigns => ⟨hSigns, ?_⟩⟩
  intro J hJ J' hJ'
  have h := mul_pos_iff.mp (hSigns J hJ)
  have h' := mul_pos_iff.mp (hSigns J' hJ')
  rcases h with h | h <;> rcases h' with h' | h'
  · exact (mul_pos h.2 h'.2).le
  · exact (not_lt_of_ge h.1.le h'.1).elim
  · exact (not_lt_of_ge h'.1.le h.1).elim
  · exact (mul_pos_of_neg_of_neg h.2 h'.2).le

end FacchineiPang.Chapter10
