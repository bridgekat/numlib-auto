/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth
import Numlib.Optimization.Constrained.BorderedDerivativeLinearity
import Numlib.Optimization.Constrained.DirectionalActiveEqualities
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.DifferentiableBranchActive
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCParametricDerivative

/-!
# Differentiability of the implicit parametric VI branch

Source: [facchinei2003finite], Volume I, Equations (5.4.24)–(5.4.27).
-/

open Constrained ContinuousLinearMap Filter InnerProductSpace Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "Q" => E × P
local notation "M" => EuclideanSpace ℝ ι

omit [DecidableEq ι] in
private theorem fderiv_lagrangian_primal
    {g : ι → Q → ℝ} {F : Q → E} {q₀ : Q}
    (hF : ContDiffAt ℝ 1 F q₀) (hg : ∀ i, ContDiffAt ℝ 2 (g i) q₀) (ell : M) :
    fderiv ℝ (fun y => F (y, q₀.2) + ∑ i, ell i • partialGradient (g i) (y, q₀.2)) q₀.1 =
      (fderiv ℝ (fun q => F q + ∑ i, ell i • partialGradient (g i) q) q₀).comp
        (ContinuousLinearMap.inl ℝ E P) := by
  let L (q : Q) := F q + ∑ i, ell i • partialGradient (g i) q
  have hL : DifferentiableAt ℝ L q₀ :=
    (hF.differentiableAt one_ne_zero).add (DifferentiableAt.fun_sum fun i _ =>
      ((contDiffAt_partialGradient_one (hg i)).differentiableAt one_ne_zero).const_smul (ell i))
  have hIn : HasFDerivAt (fun z : E => (z, q₀.2)) (ContinuousLinearMap.inl ℝ E P) q₀.1 :=
    (hasFDerivAt_id (𝕜 := ℝ) q₀.1).prodMk (hasFDerivAt_const q₀.2 q₀.1)
  exact (hL.hasFDerivAt.comp q₀.1 hIn).fderiv

set_option maxHeartbeats 1200000 in
-- The affine VI and bordered equations share the same joint derivative.
/-- The five equivalent differentiability criteria of **Theorem 5.4.13** of
[facchinei2003finite] for the local branch supplied by Theorem 5.4.12.
Condition (c) uses the all-active equality set, as required by the source proof.
The signed bordered map encodes (5.4.26), negating its lower block row.
Any criterion also implies (5.4.27). -/
theorem theorem_5_4_13_of_joint_crcq_scoc
    {g : ι → Q → ℝ} {F : Q → E} {u D : P → E} {p₀ : P}
    (hF : ContDiffAt ℝ 1 F (u p₀, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (u p₀, p₀))
    (hd : ∃ d : E, ∀ i, g i (u p₀, p₀) = 0 →
      ⟪partialGradient (g i) (u p₀, p₀), d⟫ < 0)
    (hC : IsJointInequalityCRCQPoint g (u p₀, p₀))
    (hS : definition_5_4_11 g F (u p₀) p₀)
    (hB : HasBouligandDerivativeAt u D p₀)
    (hbranch : ∀ᶠ p in 𝓝 p₀, IsVariationalInequalitySolution (fun y => F (y, p)) 0 0
      (parametricInequalityFeasible g p) (u p)) :
    let q₀ : Q := (u p₀, p₀)
    let I := {i | g i q₀ = 0}
    let a := fun i => partialGradient (g i) q₀
    let b := fun dp i => fderiv ℝ (g i) q₀ (0, dp)
    let S := inequalityMultiplierSet I a (F q₀)
    let L := fun ell : M => fderiv ℝ (fun q => F q + ∑ i, ell i • partialGradient (g i) q) q₀
    let A := fun ell => ((L ell).comp (ContinuousLinearMap.inl ℝ E P)).toLinearMap
    let K := fun dp => directionalActiveEqualities I a (b dp)
    let system := fun ell (J : Finset ι) dp (z : E × (J → ℝ)) =>
      equalityBorderedMap (A ell) (fun i : J => a i) z =
        (-(L ell (0, dp)), fun i : J => b dp i)
    let critA := DifferentiableAt ℝ u p₀
    let critB := ∀ dp, D dp ∈ K dp
    let critC := ∀ dp ell, ell ∈ S.extremePoints ℝ → ∀ z,
      IsVariationalInequalitySolution (fun w => L ell (w, dp)) 0 0 (K dp) z ↔ z = D dp
    let critD := ∀ dp ell, ell ∈ S.extremePoints ℝ → ∀ J,
      IsActiveGradientBasis I a J → multiplierSupport ell ⊆ J →
      ∃ l, system ell J dp (D dp, l) ∧ ∀ z, system ell J dp z → z = (D dp, l)
    let critE := ∃ ell ∈ S.extremePoints ℝ, ∃ J,
      IsActiveGradientBasis I a J ∧ multiplierSupport ell ⊆ J ∧
      ∀ dp, ∃ l, system ell J dp (D dp, l) ∧ ∀ z, system ell J dp z → z = (D dp, l)
    (critA ↔ critB) ∧ (critA ↔ critC) ∧ (critA ↔ critD) ∧ (critA ↔ critE) ∧
      (critA → ∀ dp, directionalCriticalMultipliers I a (b dp) (F q₀) = S) := by
  let q₀ : Q := (u p₀, p₀)
  let I := {i | g i q₀ = 0}
  let a := fun i => partialGradient (g i) q₀
  let b := fun dp i => fderiv ℝ (g i) q₀ (0, dp)
  let S := inequalityMultiplierSet I a (F q₀)
  let L := fun ell : M => fderiv ℝ (fun q => F q + ∑ i, ell i • partialGradient (g i) q) q₀
  let A := fun ell => ((L ell).comp (ContinuousLinearMap.inl ℝ E P)).toLinearMap
  let K := fun dp => directionalActiveEqualities I a (b dp)
  let H (ell : M) (J : Finset ι) := equalityBorderedMap (A ell) (fun i : J => a i)
  let rhs (ell : M) (J : Finset ι) : P →ₗ[ℝ] E × (J → ℝ) :=
    (-((L ell).comp (ContinuousLinearMap.inr ℝ E P)).toLinearMap).prod
      (LinearMap.pi fun i : J =>
        ((fderiv ℝ (g i) q₀).comp (ContinuousLinearMap.inr ℝ E P)).toLinearMap)
  let critA := DifferentiableAt ℝ u p₀
  let critB := ∀ dp, D dp ∈ K dp
  let critC := ∀ dp ell, ell ∈ S.extremePoints ℝ → ∀ z,
    IsVariationalInequalitySolution (fun w => L ell (w, dp)) 0 0 (K dp) z ↔ z = D dp
  let critD := ∀ dp ell, ell ∈ S.extremePoints ℝ → ∀ (J : Finset ι),
    IsActiveGradientBasis I a J → multiplierSupport ell ⊆ J →
    ∃ l, H ell J (D dp, l) = rhs ell J dp ∧ ∀ z, H ell J z = rhs ell J dp → z = (D dp, l)
  let critE := ∃ ell ∈ S.extremePoints ℝ, ∃ J,
    IsActiveGradientBasis I a J ∧ multiplierSupport ell ⊆ J ∧
    ∀ dp, ∃ l, H ell J (D dp, l) = rhs ell J dp ∧ ∀ z, H ell J z = rhs ell J dp → z = (D dp, l)
  change (critA ↔ critB) ∧ (critA ↔ critC) ∧ (critA ↔ critD) ∧ (critA ↔ critE) ∧ _
  obtain ⟨ν, hν, _⟩ := theorem_5_4_10_exists_optimal_multiplier hbranch.self_of_nhds
    hF hg hd (hB.2 0) hbranch
  have hνS : ν ∈ S := hν.1
  have hne : (S.extremePoints ℝ).Nonempty := exists_extreme_inequalityMultiplier I a _ ⟨ν, hνS⟩
  have hAB : critA → critB := by
    intro h dp
    have hEq := theorem_5_4_13_active_equalities_of_hasFDerivAt (F q₀) h.hasFDerivAt
      (fun i => (hg i).differentiableAt (by norm_num)) (hbranch.mono fun _ v => v.1) dp
    have he : D dp = fderiv ℝ u p₀ dp := ((hB.2 dp).bouligandDerivative_eq).symm.trans
      (HasFDerivAt.hasRightLineDerivAt h.hasFDerivAt dp).bouligandDerivative_eq
    intro i hi
    rw [he]
    exact hEq.1 i hi
  have hAll (h : critB) (dp : P) :
      directionalCriticalMultipliers I a (b dp) (F q₀) = S :=
    directionalCriticalMultipliers_eq_of_active_linearization_eq_zero I a (b dp) _ _ (h dp)
  have hInjective (ell : M) (he : ell ∈ S.extremePoints ℝ) (J : Finset ι)
      (hJ : IsActiveGradientBasis I a J) (hs : multiplierSupport ell ⊆ J) :
      Function.Injective (H ell J) := by
    let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let B := fun ell : M => LinearMap.toMatrix e e (A ell)
    have hS' : HasStrongCoherentOrientation I a (F q₀) B := by
      have hEq (l : M) :
          (fderiv ℝ (fun y => F (y, p₀) + ∑ i, l i • partialGradient (g i) (y, p₀))
            (u p₀)).toLinearMap = A l :=
        congrArg ContinuousLinearMap.toLinearMap (fderiv_lagrangian_primal hF hg l)
      simpa only [definition_5_4_11, hEq] using hS
    obtain ⟨s, _, hsign⟩ := hS'
    have hblock : isSCOCBlock I a (F q₀) J ell := by
      refine ⟨hJ.1, hJ.2.1, he.1, fun i hi => ?_⟩
      exact not_ne_iff.mp fun hn => hi (hs (mem_multiplierSupport.mpr hn))
    have hdet := right_ne_zero_of_mul (ne_of_gt (hsign J ell hblock))
    have hmat : (B ell).toEuclideanLin = A ell := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact Matrix.toLin_toMatrix _ _ _
    have hh := equalityBorderedMap_injective_of_det_ne_zero hdet
    rwa [hmat] at hh
  have hVI (dp : P) (ell : M) (J : Finset ι) (hJ : IsActiveGradientBasis I a J)
      (hw : D dp ∈ K dp) (z : E) :
      IsVariationalInequalitySolution (fun w => L ell (w, dp)) 0 0 (K dp) z ↔
        ∃ l, H ell J (z, l) = rhs ell J dp := by
    have he : (fun w => L ell (w, dp)) = fun w => L ell (0, dp) + A ell w := by
      funext w
      change L ell (w, dp) = L ell (0, dp) + L ell (w, 0)
      rw [← map_add]
      simp
    change IsVariationalInequalitySolution (fun w => L ell (w, dp)) 0 0
      (directionalActiveEqualities I a (b dp)) z ↔ _
    rw [directionalActiveEqualities_eq_of_basis hJ hw, he]
    exact isVariationalInequalitySolution_iff_exists_equalityBorderedMap (A ell)
      (fun i : J => a i) (fun i : J => b dp i) (L ell (0, dp)) z
  have hBC : critB → critC := by
    intro hb dp ell he z
    have hopt : ell ∈ directionalCriticalMultipliers I a (b dp) (F q₀) := (hAll hb dp).symm ▸ he.1
    have hsol := theorem_5_4_10_all_optimal_multipliers_of_joint_crcq hF hg hd hC
      (hB.2 dp) hbranch ell hopt
    have hhalf := (isVariationalInequalitySolution_zero_zero_iff.mp hsol).2
    have hv : IsVariationalInequalitySolution (fun w => L ell (w, dp)) 0 0 (K dp) (D dp) :=
      isVariationalInequalitySolution_zero_zero_iff.mpr
        ⟨hb dp, fun w hw => hhalf _ (directionalActiveEqualities_subset_directionalCriticalPrimalSet
          hνS hw)⟩
    obtain ⟨J, hJ, hs⟩ := exists_activeGradientBasis_superset_support he
    refine ⟨fun hz => ?_, fun hz => hz.symm ▸ hv⟩
    obtain ⟨l, hl⟩ := (hVI dp ell J hJ (hb dp) z).mp hz
    obtain ⟨m, hm⟩ := (hVI dp ell J hJ (hb dp) (D dp)).mp hv
    exact congrArg Prod.fst (hInjective ell he J hJ hs (hl.trans hm.symm))
  have hCB : critC → critB := by
    intro hc dp
    obtain ⟨ell, he⟩ := hne
    exact (isVariationalInequalitySolution_zero_zero_iff.mp
      ((hc dp ell he (D dp)).mpr rfl)).1
  have hCD : critC → critD := by
    intro hc dp ell he J hJ hs
    have h := (hc dp ell he (D dp)).mpr rfl
    obtain ⟨l, hl⟩ := (hVI dp ell J hJ (hCB hc dp) (D dp)).mp h
    exact ⟨l, hl, fun z hz => hInjective ell he J hJ hs (hz.trans hl.symm)⟩
  have hDE : critD → critE := by
    intro hd'
    obtain ⟨ell, he⟩ := hne
    obtain ⟨J, hJ, hs⟩ := exists_activeGradientBasis_superset_support he
    exact ⟨ell, he, J, hJ, hs, fun dp => hd' dp ell he J hJ hs⟩
  have hEA : critE → critA := by
    rintro ⟨ell, _, J, _, _, h⟩
    exact hB.differentiableAt_of_fixed_bordered_system (H ell J) (rhs ell J) h
  exact ⟨⟨hAB, hEA ∘ hDE ∘ hCD ∘ hBC⟩, ⟨hBC ∘ hAB, hEA ∘ hDE ∘ hCD⟩,
    ⟨hCD ∘ hBC ∘ hAB, hEA ∘ hDE⟩, ⟨hDE ∘ hCD ∘ hBC ∘ hAB, hEA⟩, hAll ∘ hAB⟩

end FacchineiPang.Chapter05
