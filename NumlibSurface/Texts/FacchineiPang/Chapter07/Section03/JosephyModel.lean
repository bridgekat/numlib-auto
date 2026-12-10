/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.Composite
import Numlib.Nonlinear.Newton.VariationalModel
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.NormalEquationStability
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section02.Model

/-!
# The Josephy Newton model for a variational inequality
-/

open Filter Metric Set
open scoped NNReal Topology

namespace FacchineiPang.Chapter07

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Algorithm 7.3.1** of [facchinei2003finite]. Solve the affine VI
within the step radius, and keep the current point after termination. -/
def algorithm_7_3_1 (K : Set E) (F : E → E) (ε : ℝ) (x₀ : E) (x : ℕ → E) : Prop :=
  x 0 = x₀ ∧ ∀ k,
    (IsVariationalInequalitySolution F 0 0 K (x k) ∧ x (k + 1) = x k) ∨
    (¬ IsVariationalInequalitySolution F 0 0 K (x k) ∧
      x (k + 1) ∈ ball (x k) ε ∧
      IsVariationalInequalitySolution (DGap.linearizedField F (x k)) 0 0 K (x (k + 1)))

/-- **Algorithm 7.3.7** of [facchinei2003finite]. In an inexact step
the natural residual of the affine VI is controlled by the forcing term. -/
def algorithm_7_3_7 (K : Set E) (F : E → E) (ε : ℝ) (η : ℕ → ℝ)
    (x₀ : E) (x : ℕ → E) : Prop :=
  x 0 = x₀ ∧ (∀ k, 0 ≤ η k) ∧ ∀ k,
    (IsVariationalInequalitySolution F 0 0 K (x k) ∧ x (k + 1) = x k) ∨
    (¬ IsVariationalInequalitySolution F 0 0 K (x k) ∧
      x (k + 1) ∈ ball (x k) ε ∧
      ‖variationalInequalityNaturalMap K (DGap.linearizedField F (x k)) (x (k + 1))‖ ≤
        η k * ‖variationalInequalityNaturalMap K F (x k)‖)

private theorem stronglyStable_affineNormalMap {K : Set E} {F : E → E} {a : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hF : Continuous F)
    (hFD : ContDiffAt ℝ 1 F a) (ha : IsVIStronglyStableSolution K F a) :
    let M := variationalInequalityNormalMap K (DGap.linearizedField F a)
    IsEquationStronglyStableZero univ M (a - F a) ∧ ∃ L : NNReal, LipschitzWith L M := by
  let z := a - F a
  let P := bestApprox K
  let G := DGap.linearizedField F a
  let N := variationalInequalityNormalMap K F
  let M := variationalInequalityNormalMap K G
  have haVI := ha.1
  have hne : K.Nonempty := ⟨a, (isVariationalInequalitySolution_zero_zero_iff.mp haVI).1⟩
  have hP := lipschitzWith_bestApprox hne hK hconv
  have hz : P z = a := by
    have h := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv).mp haVI
    exact (sub_eq_zero.mp h).symm
  have hN : Continuous N := ((hF.comp hP.continuous).add continuous_id).sub hP.continuous
  obtain ⟨L, U, hU, hL⟩ := hFD.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  have hNstab := (FacchineiPang.Chapter05.proposition_5_3_6 hK hconv hF haVI hδ
    (hL.mono hδU)).mp ha
  have hD : LipschitzWith ‖fderiv ℝ F a‖₊ G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he : G x - G y = fderiv ℝ F a (x - y) := by
      simp only [G, DGap.linearizedField, add_sub_add_left_eq_sub, map_sub]
      abel
    rw [dist_eq_norm, dist_eq_norm, he]
    exact (fderiv ℝ F a).le_opNorm _
  have hM : LipschitzWith (‖fderiv ℝ F a‖₊ * 1 + 1 + 1) M :=
    ((hD.comp hP).add LipschitzWith.id).sub hP
  have hMz : M z = 0 := by
    change G (P z) + z - P z = 0
    rw [hz]
    simp only [G, DGap.linearizedField, sub_self, map_zero, add_zero, z]
    abel
  have hstrict := Newton.hasStrictFDerivAt_normalMap_linearizedField_sub_zero hK hconv hne hz hFD
  have hMstab : IsEquationStronglyStableZero univ M z :=
    hNstab.of_hasStrictFDerivAt_sub_zero hN.continuousOn hM.continuous.continuousOn hMz hstrict
  exact ⟨hMstab, _, hM⟩

/-- Strong stability passes from the nonlinear VI to its affine model at
the solution. -/
theorem stronglyStable_linearizedField {K : Set E} {F : E → E} {a : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hF : Continuous F)
    (hFD : ContDiffAt ℝ 1 F a) (ha : IsVIStronglyStableSolution K F a) :
    IsVIStronglyStableSolution K (DGap.linearizedField F a) a := by
  let G := DGap.linearizedField F a
  have hg : G a = F a := by simp [G, DGap.linearizedField]
  have haG : IsVariationalInequalitySolution G 0 0 K a := by
    rw [isVariationalInequalitySolution_zero_zero_iff]
    rw [hg]
    exact isVariationalInequalitySolution_zero_zero_iff.mp ha.1
  have hL : LipschitzWith ‖fderiv ℝ F a‖₊ G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he : G x - G y = fderiv ℝ F a (x - y) := by
      simp only [G, DGap.linearizedField, add_sub_add_left_eq_sub, map_sub]
      abel
    rw [dist_eq_norm, dist_eq_norm, he]
    exact (fderiv ℝ F a).le_opNorm _
  have h := (FacchineiPang.Chapter05.proposition_5_3_6 hK hconv hL.continuous haG
    zero_lt_one hL.lipschitzOnWith).mpr
  exact h (by rw [hg]; exact (stronglyStable_affineNormalMap hK hconv hF hFD ha).1)

/-- A strongly stable VI gives a locally invertible base Josephy model,
with a Lipschitz inverse on a neighborhood of the zero residual. -/
theorem lemma_7_3_2_base_model {K : Set E} {F : E → E} {a : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hF : Continuous F)
    (hFD : ContDiffAt ℝ 1 F a) (ha : IsVIStronglyStableSolution K F a) :
    let z := a - F a
    ∃ r > 0, ∃ s > 0, ∃ C : NNReal, 0 < C ∧ ∃ U V : Set E,
      Newton.ModelInverseOn (Newton.variationalNormalModel K F z) U V r s C := by
  let z := a - F a
  let P := bestApprox K
  let N := variationalInequalityNormalMap K F
  let M := variationalInequalityNormalMap K (DGap.linearizedField F a)
  have hne : K.Nonempty := ⟨a, (isVariationalInequalitySolution_zero_zero_iff.mp ha.1).1⟩
  have hz : P z = a := by
    have h := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv).mp ha.1
    exact (sub_eq_zero.mp h).symm
  have hNz : N z = 0 := by
    change F (P z) + z - P z = 0
    rw [hz]
    dsimp only [z]
    abel
  obtain ⟨hMstab, L, hM⟩ := stronglyStable_affineNormalMap hK hconv hF hFD ha
  have hbase := Newton.modelInverseOn_of_stronglyRegularZero hM
    (hMstab.isEquationStronglyRegularZero hM.continuous.continuousOn)
  have hEq : (fun d => M (z + d)) = Newton.variationalNormalModel K F z := by
    funext d
    have h := Newton.normalMap_add_variationalNormalModel (K := K) (F := F) z d
    change N z + Newton.variationalNormalModel K F z d =
      variationalInequalityNormalMap K (DGap.linearizedField F (P z)) (z + d) at h
    rw [hNz, zero_add, hz] at h
    exact h.symm
  rwa [hEq] at hbase

/-- **Lemma 7.3.2** of [facchinei2003finite]. Strong stability of the VI
makes the partially linearized model a nonsingular Newton approximation of
the normal map. -/
theorem lemma_7_3_2 {K : Set E} {F : E → E} {a : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hF : Continuous F)
    (hFD : ContDiffAt ℝ 1 F a) (ha : IsVIStronglyStableSolution K F a) :
    ∃ ρ > (0 : ℝ), ∃ C : NNReal, 0 < C ∧
      definition_7_2_2_nonsingular (variationalInequalityNormalMap K F)
        (fun x => {Newton.variationalNormalModel K F x}) (a - F a) ρ C := by
  let z := a - F a
  let P := bestApprox K
  let N (x : E) := (P x, x - P x)
  let S (p : E × E) := F p.1 + p.2
  let Fst := ContinuousLinearMap.fst ℝ E E
  let Snd := ContinuousLinearMap.snd ℝ E E
  let J (p : E × E) := (fderiv ℝ F p.1).comp Fst + Snd
  have hne : K.Nonempty := ⟨a, (isVariationalInequalitySolution_zero_zero_iff.mp ha.1).1⟩
  have hP := lipschitzWith_bestApprox hne hK hconv
  have hz : P z = a := by
    have h := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv).mp ha.1
    exact (sub_eq_zero.mp h).symm
  have hNL : LipschitzOnWith (max 1 (1 + 1)) N univ :=
    (hP.prodMk (LipschitzWith.id.sub hP)).lipschitzOnWith
  have hnear : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ 1 F x := hFD.eventually (by norm_num)
  obtain ⟨U, hU, hUopen, haU⟩ := _root_.mem_nhds_iff.mp hnear
  let Ω : Set (E × E) := Prod.fst ⁻¹' U
  have hΩopen : IsOpen Ω := hUopen.preimage continuous_fst
  have hΩ : Ω ∈ 𝓝 (N z) := hΩopen.mem_nhds (by change P z ∈ U; rwa [hz])
  have hS (p : E × E) (hp : p ∈ Ω) : HasFDerivAt S (J p) p := by
    have hder := ((hU hp).differentiableAt one_ne_zero).hasFDerivAt
    change HasFDerivAt (fun q : E × E => (F ∘ Fst) q + Snd q) (J p) p
    exact (hder.comp p Fst.hasFDerivAt).add Snd.hasFDerivAt
  have hJ : ContinuousOn J Ω := by
    intro p hp
    have hFJ : ContinuousAt (fun q : E × E => fderiv ℝ F q.1) p :=
      ((hU hp).continuousAt_fderiv one_ne_zero).comp continuous_fst.continuousAt
    exact ((hFJ.clm_comp continuousAt_const).add continuousAt_const).continuousWithinAt
  have hEq : Newton.compositeModel N J = Newton.variationalNormalModel K F := by
    funext x d
    have hFst : Fst (N (x + d) - N x) = P (x + d) - P x := rfl
    have hSnd : Snd (N (x + d) - N x) = (x + d - P (x + d)) - (x - P x) := rfl
    change ((fderiv ℝ F (P x)).comp Fst + Snd) (N (x + d) - N x) =
      Newton.variationalNormalModel K F x d
    rw [add_apply, ContinuousLinearMap.comp_apply, hFst, hSnd]
    simp only [Newton.variationalNormalModel, P, sub_apply, ContinuousLinearMap.id_apply]
    abel
  obtain ⟨r, hr, s, hs, C, hC, U₀, V₀, hbase⟩ := lemma_7_3_2_base_model hK hconv hF hFD ha
  have hBase : Newton.ModelInverseOn (Newton.compositeModel N J z) U₀ V₀ r s C := by
    rw [hEq]
    exact hbase
  obtain ⟨hA, W, hW, L, hLip⟩ :=
    Newton.approximationAt_compositeModel univ_mem hNL hΩ hS hJ
  have hG := hLip.continuousOn.continuousAt hW
  obtain ⟨ρ, hρ, hreg⟩ :=
    Newton.nonsingularAt_compositeModel (univ_mem) hNL hΩ hJ hA hG hr hs hC hBase
  rw [hEq] at hA hreg
  have hEqF : S ∘ N = variationalInequalityNormalMap K F := by
    funext y
    change F (P y) + (y - P y) = F (P y) + y - P y
    abel
  rw [hEqF] at hA hLip
  exact ⟨ρ, hρ, C + C, add_pos hC hC, ⟨⟨W, hW, L, hLip⟩, hA⟩, hρ, add_pos hC hC, hreg⟩

end FacchineiPang.Chapter07
