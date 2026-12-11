/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability
import Numlib.Optimization.Constrained.LICQSCOC
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.StrongCoherentOrientation

/-!
# A wedge counterexample with fixed-slice CRCQ and SCOC
-/

open Constrained ContinuousLinearMap Filter InnerProductSpace Matrix Set Topology
open scoped Matrix RealInnerProductSpace

namespace FacchineiPang.Chapter05

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "P" => EuclideanSpace ℝ (Fin 1)

private noncomputable def a : E := EuclideanSpace.single 0 1

private def sign (i : Bool) : ℝ := if i then 1 else -1

private def wedge (i : Bool) (q : E × P) : ℝ := q.1 0 + sign i * q.2 0 * q.1 1

private def B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, -1]

private noncomputable def field (q : E × P) : E := -a + B.toEuclideanLin q.1

private theorem field_zero (q : E × P) : field q 0 = -1 := by
  simp [field, a, B, Matrix.toEuclideanLin_apply, dotProduct, Fin.sum_univ_two]

private theorem field_one (q : E × P) : field q 1 = -q.1 1 := by
  simp [field, a, B, Matrix.toEuclideanLin_apply, dotProduct, Fin.sum_univ_two]

private theorem contDiff_wedge (i : Bool) : ContDiff ℝ 2 (wedge i) := by
  let x₁ : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  let x₂ : E →L[ℝ] ℝ := EuclideanSpace.proj 1
  let t : P →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact (x₁.contDiff.comp contDiff_fst).add
    ((contDiff_const.mul (t.contDiff.comp contDiff_snd)).mul (x₂.contDiff.comp contDiff_fst))

private theorem convex_wedge (p : P) (i : Bool) : ConvexOn ℝ univ (fun y => wedge i (y, p)) := by
  refine ⟨convex_univ, fun x _ y _ u v _ _ _ => le_of_eq ?_⟩
  simp only [wedge, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem wedge_zero (i : Bool) :
    (fun y : E => wedge i (y, 0)) = ⇑(EuclideanSpace.proj 0) := by
  funext y
  simp [wedge]

private theorem wedge_gradient (i : Bool) (y : E) :
    gradient (fun z : E => wedge i (z, 0)) y = a := by
  let P₀ : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  rw [wedge_zero]
  change gradient (⇑P₀) y = a
  rw [gradient, (P₀.hasFDerivAt (x := y)).fderiv]
  apply (toDual ℝ E).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext w
  simp [a, toDual_apply_apply, EuclideanSpace.inner_single_left]
  rfl

private theorem wedge_mfcq :
    IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) (fun i y => wedge i (y, 0)) (0 : E) := by
  apply isMFCQPoint_iff_direction.mpr
  refine ⟨⟨fun i => i.elim0, fun j => by simp [wedge]⟩,
    linearIndependent_empty_type, -a, fun i => i.elim0, fun j _ => ?_⟩
  let P₀ : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  rw [wedge_zero]
  change fderiv ℝ (⇑P₀) 0 (-a) < 0
  rw [(P₀.hasFDerivAt (x := (0 : E))).fderiv]
  change (-a) 0 < 0
  simp [a]

private theorem wedge_crcq : IsInequalityCRCQPoint (fun i y => wedge i (y, 0)) (0 : E) := by
  refine ⟨fun j => by simp [wedge], Eventually.of_forall fun y J _ => ?_⟩
  have he : (fun j : J => gradient (fun z : E => wedge j (z, 0)) y) =
      (fun j : J => gradient (fun z : E => wedge j (z, 0)) 0) :=
    funext fun j => (wedge_gradient j y).trans (wedge_gradient j 0).symm
  rw [he]

set_option linter.flexible false in
private theorem signed_det_of_singleton (J : Finset Bool) (j₀ : J)
    (he : ∀ j : J, j = j₀) :
    (signedKKTMatrix (J := J) B (fun _ => a)).det = -1 := by
  classical
  let e : Fin 1 ≃ J := Equiv.ofBijective (fun _ => j₀)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun j => ⟨0, (he j).symm⟩⟩
  let r : Fin 3 ≃ Fin 2 ⊕ J :=
    (finSumFinEquiv (m := 2) (n := 1)).symm.trans (Equiv.sumCongr (Equiv.refl _) e)
  let M := signedKKTMatrix (J := J) B (fun _ => a)
  have h₀ : r 0 = Sum.inl (0 : Fin 2) := by
    have h : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 :=
      finSumFinEquiv_symm_apply_castAdd (0 : Fin 2)
    change (Equiv.sumCongr (Equiv.refl _) e) ((finSumFinEquiv (m := 2) (n := 1)).symm 0) = _
    rw [h]
    rfl
  have h₁ : r 1 = Sum.inl (1 : Fin 2) := by
    have h : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 :=
      finSumFinEquiv_symm_apply_castAdd (1 : Fin 2)
    change (Equiv.sumCongr (Equiv.refl _) e) ((finSumFinEquiv (m := 2) (n := 1)).symm 1) = _
    rw [h]
    rfl
  have h₂ : r 2 = Sum.inr j₀ := by
    have h : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 :=
      finSumFinEquiv_symm_apply_natAdd (0 : Fin 1)
    change (Equiv.sumCongr (Equiv.refl _) e) ((finSumFinEquiv (m := 2) (n := 1)).symm 2) = _
    rw [h]
    rfl
  change M.det = _
  rw [← det_submatrix_equiv_self r, det_fin_three]
  simp [Matrix.submatrix_apply, h₀, h₁, h₂, M, B, a, signedKKTMatrix]
  change (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) * -(if (0 : Fin 2) = 0 then 1 else 0) = -1
  norm_num

private theorem wedge_scoc : definition_5_4_11 wedge field (0 : E) (0 : P) := by
  classical
  unfold definition_5_4_11
  have ha (i : Bool) (y : E) : partialGradient (wedge i) (y, 0) = a := wedge_gradient i y
  have hB (ell : EuclideanSpace ℝ Bool) :
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (ContinuousLinearMap.toLinearMap
          (fderiv ℝ (fun y => field (y, 0) + ∑ i, ell i • partialGradient (wedge i) (y, 0)) 0)) =
          B := by
    have he : (fun y : E => field (y, 0) + ∑ i, ell i • partialGradient (wedge i) (y, 0)) =
        fun y => -a + B.toEuclideanLin y + ∑ i, ell i • a := by
      funext y
      simp only [field, ha]
    rw [he]
    have hd : HasFDerivAt (fun y : E => -a + B.toEuclideanLin y + ∑ i, ell i • a)
        B.toEuclideanLin.toContinuousLinearMap 0 :=
      (B.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.const_add
        (-a)).add_const (∑ i, ell i • a)
    rw [hd.fderiv]
    change LinearMap.toMatrix _ _ B.toEuclideanLin = B
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  refine ⟨-1, Or.inr rfl, fun J ell hJ => ?_⟩
  have hnon : J.Nonempty := by
    by_contra he
    have hf := hJ.2.2.1.2.2
    have hz (i : Bool) : ell i = 0 := hJ.2.2.2 i fun hi => he ⟨i, hi⟩
    simp only [hz, zero_smul, Finset.sum_const_zero, add_zero] at hf
    have hh := congrArg (fun z : E => z 0) hf
    simp [field_zero] at hh
  obtain ⟨j, hj⟩ := hnon
  let j₀ : J := ⟨j, hj⟩
  have hei (i : J) : i = j₀ := hJ.2.1.injective ((ha i 0).trans (ha j₀ 0).symm)
  dsimp only
  rw [hB, show (fun i => partialGradient (wedge i) (0, 0)) = fun _ => a from funext fun i => ha i 0,
    signed_det_of_singleton J j₀ hei]
  norm_num

private noncomputable def wing (t : ℝ) : E :=
  EuclideanSpace.single 0 (-t ^ 2) + EuclideanSpace.single 1 t

private theorem wing_zero (t : ℝ) : wing t 0 = -t ^ 2 := by simp [wing]

private theorem wing_one (t : ℝ) : wing t 1 = t := by simp [wing]

private theorem continuous_esingle {l : ℕ} (i : Fin l) :
    Continuous (fun t : ℝ => (EuclideanSpace.single i t : EuclideanSpace ℝ (Fin l))) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    change Continuous (fun t : ℝ => Pi.single (M := fun _ : Fin l => ℝ) i t i)
    convert (continuous_id : Continuous (id : ℝ → ℝ)) using 1
    funext t
    exact Pi.single_eq_same (M := fun _ : Fin l => ℝ) i t
  · change Continuous (fun t : ℝ => Pi.single (M := fun _ : Fin l => ℝ) i t j)
    simpa only [Pi.single_eq_of_ne h] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

private theorem tip_solution (p : P) : IsVariationalInequalitySolution (fun y => field (y, p))
    0 0 (inequalityFeasible (fun i y => wedge i (y, p))) 0 := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  refine ⟨fun i => by simp [wedge], fun y hy => ?_⟩
  have h₁ := hy true
  have h₂ := hy false
  simp only [wedge, sign, ite_true, Bool.false_eq_true, ite_false,
    one_mul, neg_one_mul] at h₁ h₂
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, sub_zero, field_zero, field_one, PiLp.zero_apply, neg_zero]
  linarith only [h₁, h₂]

private theorem wing_solution (p : P) : IsVariationalInequalitySolution (fun y => field (y, p))
    0 0 (inequalityFeasible (fun i y => wedge i (y, p))) (wing (p 0)) := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  refine ⟨?_, fun y hy => ?_⟩
  · intro i
    change wedge i (wing (p 0), p) ≤ 0
    cases i <;> simp only [wedge, sign, ite_true, Bool.false_eq_true, ite_false,
      one_mul, neg_one_mul, wing_zero, wing_one] <;> nlinarith [sq_nonneg (p 0)]
  · have h₁ := hy true
    change wedge true (y, p) ≤ 0 at h₁
    simp only [wedge, sign, ite_true, one_mul] at h₁
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, PiLp.sub_apply, field_zero, field_one, wing_zero, wing_one]
    nlinarith only [h₁]

/-- The uniqueness conclusion in **Theorem 5.4.12(a)** of
[facchinei2003finite] can fail if CRCQ is imposed only on the fixed slice.
Two copies of a half-space inequality rotate into a wedge. MFCQ and SCOC
hold at the base, and the tip and one wing give distinct nearby solutions. -/
theorem counterexample_5_4_12_fixed_slice_crcq :
    ∃ (g : Bool → E × P → ℝ) (F : E × P → E),
      (∀ i, ContDiff ℝ 2 (g i)) ∧ ContDiff ℝ 1 F ∧
      (∀ p i, ConvexOn ℝ univ (fun y => g i (y, p))) ∧
      IsVariationalInequalitySolution (fun y => F (y, 0)) 0 0
        (inequalityFeasible (fun i y => g i (y, 0))) 0 ∧
      IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) (fun i y => g i (y, 0)) (0 : E) ∧
      IsInequalityCRCQPoint (fun i y => g i (y, 0)) (0 : E) ∧
      definition_5_4_11 g F 0 0 ∧
      ∀ N ∈ 𝓝 (0 : E), ∀ W ∈ 𝓝 (0 : P), ∃ p ∈ W, 0 < p 0 ∧
        ∃ x ∈ N, x ≠ 0 ∧
          IsVariationalInequalitySolution (fun y => F (y, p)) 0 0
            (inequalityFeasible (fun i y => g i (y, p))) 0 ∧
          IsVariationalInequalitySolution (fun y => F (y, p)) 0 0
            (inequalityFeasible (fun i y => g i (y, p))) x := by
  refine ⟨wedge, field, contDiff_wedge,
    contDiff_const.add (B.toEuclideanLin.toContinuousLinearMap.contDiff.comp contDiff_fst),
    convex_wedge, tip_solution 0, wedge_mfcq, wedge_crcq, wedge_scoc, ?_⟩
  intro N hN W hW
  let param (t : ℝ) : P := EuclideanSpace.single 0 t
  have hpC : ContinuousAt param 0 := (continuous_esingle (0 : Fin 1)).continuousAt
  have hxC : ContinuousAt wing 0 := by
    have h₀ : ContinuousAt (fun t : ℝ => -t ^ 2) 0 := (continuous_id.pow 2).neg.continuousAt
    exact ((continuous_esingle (0 : Fin 2)).continuousAt.comp h₀).add
      (continuous_esingle (1 : Fin 2)).continuousAt
  have hparam0 : param 0 = 0 := by
    ext i
    simp [param, EuclideanSpace.single, PiLp.single_apply]
  have hwing0 : wing 0 = 0 := by ext i; fin_cases i <;> norm_num [wing_zero, wing_one]
  have hp : Tendsto param (𝓝 0) (𝓝 0) := by simpa only [hparam0] using hpC.tendsto
  have hx : Tendsto wing (𝓝 0) (𝓝 0) := by simpa only [hwing0] using hxC.tendsto
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), param t ∈ W ∧ wing t ∈ N :=
    ((hp.eventually hW).and (hx.eventually hN)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨hW', hN'⟩, ht⟩ := (he.and self_mem_nhdsWithin).exists
  have ht₀ : 0 < t := ht
  have hpt : param t 0 = t := by simp [param]
  refine ⟨param t, hW', by rwa [hpt], wing t, hN', ?_, tip_solution _, ?_⟩
  · intro hz
    exact ht₀.ne' (by simpa only [wing_one, PiLp.zero_apply] using congrArg (fun z : E => z 1) hz)
  · simpa only [hpt] using wing_solution (param t)

end FacchineiPang.Chapter05
