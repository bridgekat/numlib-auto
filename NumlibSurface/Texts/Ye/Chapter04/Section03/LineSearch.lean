/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.LeastSquares
import NumlibSurface.Texts.Ye.Chapter04.Section03.Reduction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Ye, Section 4.3: Attainment of the potential line searches

For the line searches of Algorithm 4.3 of [ye1997interior]: on an affine parameter line of
complementarity products, a positive tolerance gives two alternatives. A strictly feasible trial
reaches the tolerance, or each nonempty potential search attains its minimum. If no trial reaches
tolerance, the gap lower bound and the potential sublevel bound keep the product of the coordinates
away from zero. Each nonconstant line then has compact sublevels.

## Main results

* `Ye.exists_gap_le_or_isMinOn_affineProductPotential` gives the two alternatives on a
  closed set of affine-line parameters.
* `Ye.exists_dualPotentialSearch_gap_le_or_isMinOn` and
  `Ye.exists_primalPotentialRay_gap_le_or_isMinOn` apply this to the searches of Algorithm 4.3.
-/

open Matrix Set Bornology Metric
open scoped BigOperators Matrix

namespace Ye

/-- On a real affine line of complementarity products, a positive gap tolerance can be
reached or the potential attains its minimum over the positive products. The parameter
set can be any closed set, in particular the full line or the nonnegative ray. -/
theorem exists_gap_le_or_isMinOn_affineProductPotential {n : Type*} [Fintype n] [Nonempty n]
    {D : Set ℝ} (hD : IsClosed D) (a b : n → ℝ) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) :
    let w : ℝ → n → ℝ := fun t i => a i + t * b i
    let S : Set ℝ := {t ∈ D | ∀ i, 0 < w t i}
    let g : ℝ → ℝ := fun t => ∑ i, w t i
    let f : ℝ → ℝ := fun t => lpPrimalDualPotential ρ (fun _ => 1) (w t)
    S.Nonempty →
      (∃ t ∈ S, g t ≤ ε) ∨ ∃ t ∈ S, IsMinOn f S t := by
  classical
  let w : ℝ → n → ℝ := fun t i => a i + t * b i
  let S : Set ℝ := {t ∈ D | ∀ i, 0 < w t i}
  let g : ℝ → ℝ := fun t => ∑ i, w t i
  let f : ℝ → ℝ := fun t => lpPrimalDualPotential ρ (fun _ => 1) (w t)
  let N : ℝ := Fintype.card n
  let β := N + ρ
  change S.Nonempty → (∃ t ∈ S, g t ≤ ε) ∨ ∃ t ∈ S, IsMinOn f S t
  rintro ⟨t₀, ht₀⟩
  by_cases htol : ∃ t ∈ S, g t ≤ ε
  · exact Or.inl htol
  right
  have hgap (t : ℝ) (ht : t ∈ S) : ε < g t := lt_of_not_ge fun h => htol ⟨t, ht, h⟩
  by_cases hb : b = 0
  · refine ⟨t₀, ht₀, isMinOn_iff.mpr fun t _ => ?_⟩
    simp [f, w, hb]
  let γ := f t₀
  let K : Set ℝ := {t ∈ D | (∀ i, 0 ≤ w t i) ∧ ε ≤ g t ∧
    Real.exp (β * Real.log (max ε (g t)) - γ) ≤ ∏ i, w t i}
  have hdot (t : ℝ) : (fun _ : n => (1 : ℝ)) ⬝ᵥ w t = g t := by
    simp only [dotProduct, one_mul, g]
  have hfun (t : ℝ) : f t = β * Real.log (g t) - ∑ i, Real.log (w t i) := by
    simp only [f, lpPrimalDualPotential, dualAnalyticPotential, hdot, one_mul, β, N]
  have hprod (t : ℝ) (ht : t ∈ S) :
      Real.log (∏ i, w t i) = ∑ i, Real.log (w t i) :=
    Real.log_prod (fun i _ => (ht.2 i).ne')
  have hmem (t : ℝ) : t ∈ K ↔ t ∈ S ∧ f t ≤ γ := by
    constructor
    · rintro ⟨htD, hw, hg, hP⟩
      have hprodpos : 0 < ∏ i, w t i := (Real.exp_pos _).trans_le hP
      have htS : t ∈ S := by
        refine ⟨htD, fun i => lt_of_le_of_ne (hw i) ?_⟩
        intro hz
        exact hprodpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz.symm)
      refine ⟨htS, ?_⟩
      rw [max_eq_right hg] at hP
      have hlog := (Real.le_log_iff_exp_le hprodpos).mpr hP
      rw [hprod t htS] at hlog
      rw [hfun]
      linarith only [hlog]
    · rintro ⟨htS, hf⟩
      have hg := (hgap t htS).le
      refine ⟨htS.1, fun i => (htS.2 i).le, hg, ?_⟩
      rw [max_eq_right hg, ← Real.le_log_iff_exp_le (Finset.prod_pos fun i _ =>
        htS.2 i), hprod t htS]
      rw [hfun] at hf
      linarith only [hf]
  have hwc (i : n) : Continuous (fun t => w t i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hgc : Continuous g := continuous_finsetSum _ (fun i _ => hwc i)
  have hKc : IsClosed K := by
    have hnn : IsClosed {t : ℝ | ∀ i, 0 ≤ w t i} := by
      simpa only [Set.ofPred_forall] using isClosed_iInter
        (fun i => isClosed_le continuous_const (hwc i))
    have hlog : Continuous (fun t => Real.log (max ε (g t))) :=
      (continuous_const.max hgc).log (fun t => (hε.trans_le (le_max_left ε (g t))).ne')
    have hleft : Continuous (fun t => Real.exp (β * Real.log (max ε (g t)) - γ)) :=
      Real.continuous_exp.comp ((continuous_const.mul hlog).sub continuous_const)
    have hprodC : Continuous (fun t => ∏ i, w t i) :=
      continuous_finsetProd _ (fun i _ => hwc i)
    exact hD.inter (hnn.inter
      ((isClosed_le continuous_const hgc).inter (isClosed_le hleft hprodC)))
  have hgbound (t : ℝ) (ht : t ∈ K) : g t ≤ Real.exp ((γ - N * Real.log N) / ρ) := by
    obtain ⟨hS, hf⟩ := (hmem t).mp ht
    have he := gap_le_exp_lpPrimalDualPotential hρ (x := fun _ : n => 1)
      (s := w t) (fun _ => zero_lt_one) hS.2
    change (fun _ : n => (1 : ℝ)) ⬝ᵥ w t ≤ Real.exp ((f t - N * Real.log N) / ρ) at he
    rw [hdot] at he
    exact he.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (sub_le_sub_right hf _) hρ.le))
  have hb' : ∃ i, b i ≠ 0 := by
    by_contra! hn
    exact hb (funext hn)
  obtain ⟨i, hi⟩ := hb'
  let B := Real.exp ((γ - N * Real.log N) / ρ)
  have hKb : IsBounded K := by
    refine isBounded_iff_forall_norm_le.mpr ⟨(B + |a i|) / |b i|, fun t ht => ?_⟩
    obtain ⟨htS, _⟩ := (hmem t).mp ht
    have hwi : w t i ≤ g t := Finset.single_le_sum (fun j _ => (htS.2 j).le)
      (Finset.mem_univ i)
    have he : t * b i = w t i - a i := by dsimp [w]; ring
    rw [Real.norm_eq_abs, le_div_iff₀ (abs_pos.mpr hi), ← abs_mul, he]
    calc
      |w t i - a i| ≤ |w t i| + |a i| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (w t i) (a i)
      _ ≤ _ := by rw [abs_of_pos (htS.2 i)]; exact add_le_add (hwi.trans (hgbound t ht)) le_rfl
  have hfc : ContinuousOn f K := by
    have he : f = fun t => β * Real.log (g t) - ∑ i, Real.log (w t i) := funext hfun
    rw [he]
    refine (continuousOn_const.mul (hgc.continuousOn.log ?_)).sub ?_
    · exact fun t ht => (hε.trans (hgap t ((hmem t).mp ht).1)).ne'
    · exact continuousOn_finsetSum _ fun i _ => (hwc i).continuousOn.log
        (fun t ht => (((hmem t).mp ht).1.2 i).ne')
  obtain ⟨t, ht, hmin⟩ := (isCompact_iff_isClosed_bounded.mpr ⟨hKc, hKb⟩).exists_isMinOn
    ⟨t₀, (hmem t₀).mpr ⟨ht₀, le_rfl⟩⟩ hfc
  refine ⟨t, ((hmem t).mp ht).1, isMinOn_iff.mpr fun u hu => ?_⟩
  by_cases hU : f u ≤ γ
  · exact isMinOn_iff.mp hmin u ((hmem u).mpr ⟨hu, hU⟩)
  · exact (((hmem t).mp ht).2.trans (le_of_not_ge hU))

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A positive primal iterate gives an invertible weighted Gram matrix when the
constraint rows are independent. -/
theorem isUnit_lpScaledGram_det_of_linearIndependent (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {x : n → ℝ} (hx : ∀ i, 0 < x i) :
    IsUnit (P.A * diagonal x * diagonal x * P.Aᵀ).det := by
  let X := diagonal x
  let B := P.A * X
  have hBt : Bᵀ = X * P.Aᵀ := by simp [B, X, transpose_mul]
  have hiA : Function.Injective (fun u : m → ℝ => P.Aᵀ *ᵥ u) := by
    apply Matrix.mulVec_injective_iff.mpr
    exact hA
  have hB : LinearIndependent ℝ B := by
    change LinearIndependent ℝ Bᵀ.col
    apply Matrix.mulVec_injective_iff.mp
    intro u v huv
    apply hiA
    change Bᵀ *ᵥ u = Bᵀ *ᵥ v at huv
    simp only [hBt, ← mulVec_mulVec] at huv
    ext i
    have he := congrFun huv i
    change (diagonal x *ᵥ (P.Aᵀ *ᵥ u)) i = (diagonal x *ᵥ (P.Aᵀ *ᵥ v)) i at he
    simp only [mulVec_diagonal] at he
    exact mul_left_cancel₀ (hx i).ne' he
  have hpd := Matrix.posDef_self_mul_conjTranspose_of_linearIndependent hB
  rw [conjTranspose_eq_transpose_of_trivial] at hpd
  have he : P.A * diagonal x * diagonal x * P.Aᵀ = B * Bᵀ := by
    rw [hBt]
    simp only [B, X, Matrix.mul_assoc]
  rw [he]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
private theorem lpPrimalDualPotential_one_products (ρ : ℝ) (x s : n → ℝ) :
    lpPrimalDualPotential ρ (fun _ => 1) (fun i => x i * s i) =
      lpPrimalDualPotential ρ x s := by
  simp only [lpPrimalDualPotential, dotProduct, one_mul]

/-- The nonnegative ray followed by the primal line search in Algorithm 4.3.
The direction is computed at the accepted dual objective value. -/
noncomputable def primalPotentialRay (P : LinearProgram m n) (x : n → ℝ)
    (z ρ t : ℝ) : n → ℝ :=
  x - t • (diagonal x *ᵥ primalPotentialProjectedGradient P x z ρ)

/-- The admissible primal search parameters give strictly feasible points on the ray. -/
def primalPotentialRayDomain (P : LinearProgram m n) (x : n → ℝ) (z ρ : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ primalPotentialRay P x z ρ t ∈ P.primalInterior}

/-- The admissible dual search parameters give strictly feasible dual trials. -/
def dualPotentialSearchDomain (P : LinearProgram m n) (x : n → ℝ) (ρ : ℝ) : Set ℝ :=
  {z | dualPotentialTrial P x z ρ ∈ P.dualInterior}

/-- A dual trial satisfies the dual affine equations by construction. -/
theorem mem_dualPotentialSearchDomain_iff (P : LinearProgram m n) (x : n → ℝ) (z ρ : ℝ) :
    z ∈ dualPotentialSearchDomain P x ρ ↔ ∀ i, 0 < (dualPotentialTrial P x z ρ).2 i := by
  change _ ∈ P.dualInterior ↔ _
  rw [LinearProgram.mem_dualInterior]
  exact and_iff_right (add_sub_cancel _ _)

/-- A nonempty dual search finds a tolerance point or attains a minimum. -/
theorem exists_dualPotentialSearch_gap_le_or_isMinOn [Nonempty n] (P : LinearProgram m n)
    {x : n → ℝ} (hx : ∀ i, 0 < x i) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    let D := dualPotentialSearchDomain P x ρ
    let f := fun z => lpPrimalDualPotential ρ x (dualPotentialTrial P x z ρ).2
    D.Nonempty →
      (∃ z ∈ D, x ⬝ᵥ (dualPotentialTrial P x z ρ).2 ≤ ε) ∨ ∃ z ∈ D, IsMinOn f D z := by
  let D := dualPotentialSearchDomain P x ρ
  let f := fun z => lpPrimalDualPotential ρ x (dualPotentialTrial P x z ρ).2
  let X := diagonal x
  let G := P.A * X * X * P.Aᵀ
  let β : ℝ := Fintype.card n + ρ
  let y₁ := G⁻¹ *ᵥ P.b
  let y₂ := G⁻¹ *ᵥ ((P.A * X * X) *ᵥ P.c)
  let y₀ := y₂ - (P.primalObjective x / β) • y₁
  let s₀ := P.c - P.Aᵀ *ᵥ y₀
  let d := P.Aᵀ *ᵥ y₁
  let a : n → ℝ := fun i => x i * s₀ i
  let b : n → ℝ := fun i => -(x i * d i) / β
  let w : ℝ → n → ℝ := fun t i => a i + t * b i
  let S : Set ℝ := {t ∈ (Set.univ : Set ℝ) | ∀ i, 0 < w t i}
  change D.Nonempty → (∃ z ∈ D, x ⬝ᵥ (dualPotentialTrial P x z ρ).2 ≤ ε) ∨
    ∃ z ∈ D, IsMinOn f D z
  intro hne
  have hy (z : ℝ) : (dualPotentialTrial P x z ρ).1 = y₀ + (z / β) • y₁ := by
    change y₂ - ((P.primalObjective x - z) / β) • y₁ = _
    ext i
    simp only [y₀, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_div]
    ring
  have hprod (z : ℝ) (i : n) : w z i = x i * (dualPotentialTrial P x z ρ).2 i := by
    let y := (dualPotentialTrial P x z ρ).1
    change a i + z * b i = x i * (P.c - P.Aᵀ *ᵥ y) i
    have hj : y = y₀ + (z / β) • y₁ := hy z
    rw [hj, mulVec_add, mulVec_smul]
    simp only [a, b, s₀, d, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hS (t : ℝ) : t ∈ S ↔ t ∈ D := by
    change (t ∈ (Set.univ : Set ℝ) ∧ ∀ i, 0 < w t i) ↔ t ∈ D
    simp only [mem_univ, true_and, D, mem_dualPotentialSearchDomain_iff, hprod]
    exact ⟨fun h i => pos_of_mul_pos_right (h i) (hx i).le, fun h i => mul_pos (hx i) (h i)⟩
  have hS₀ : S.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨t, (hS t).mpr ht⟩
  have hg (z : ℝ) : (∑ i, w z i) = x ⬝ᵥ (dualPotentialTrial P x z ρ).2 := by
    simp only [hprod, dotProduct]
  have hpot (z : ℝ) : lpPrimalDualPotential ρ (fun _ => 1) (w z) = f z := by
    have hw : w z = fun i => x i * (dualPotentialTrial P x z ρ).2 i := funext (hprod z)
    rw [hw, lpPrimalDualPotential_one_products]
  rcases exists_gap_le_or_isMinOn_affineProductPotential isClosed_univ a b hρ hε hS₀ with
    ⟨t, ht, htol⟩ | ⟨t, ht, hmin⟩
  · left
    exact ⟨t, (hS t).mp ht, (hg t) ▸ htol⟩
  · right
    refine ⟨t, (hS t).mp ht, isMinOn_iff.mpr fun u hu => ?_⟩
    rw [← hpot t, ← hpot u]
    exact isMinOn_iff.mp hmin u ((hS u).mpr hu)

/-- A primal ray preserves the affine equations when the Gram matrix is nonsingular. -/
theorem primalPotentialRay_mulVec (P : LinearProgram m n)
    {x : n → ℝ} {z ρ : ℝ} (hAx : P.A *ᵥ x = P.b)
    (hG : IsUnit (P.A * diagonal x * diagonal x * P.Aᵀ).det)
    (hg : P.primalObjective x - z ≠ 0) (hβ : (Fintype.card n : ℝ) + ρ ≠ 0) (t : ℝ) :
    P.A *ᵥ primalPotentialRay P x z ρ t = P.b := by
  rw [primalPotentialRay, mulVec_sub, mulVec_smul, hAx,
    primalPotentialProjectedGradient_mulVec_eq_zero P hAx hG hg hβ, smul_zero, sub_zero]

/-- The primal line search finds a tolerance point or attains its minimum. -/
theorem exists_primalPotentialRay_gap_le_or_isMinOn [Nonempty n] (P : LinearProgram m n)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (hx : x ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    (hG : IsUnit (P.A * diagonal x * diagonal x * P.Aᵀ).det) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) :
    let z := P.dualObjective ys
    let D := primalPotentialRayDomain P x z ρ
    let f := fun t => lpPrimalDualPotential ρ (primalPotentialRay P x z ρ t) ys.2
    (∃ t ∈ D, primalPotentialRay P x z ρ t ⬝ᵥ ys.2 ≤ ε) ∨ ∃ t ∈ D, IsMinOn f D t := by
  let z := P.dualObjective ys
  let u := primalPotentialRay P x z ρ
  let v := diagonal x *ᵥ primalPotentialProjectedGradient P x z ρ
  let D := primalPotentialRayDomain P x z ρ
  let f := fun t => lpPrimalDualPotential ρ (u t) ys.2
  let a : n → ℝ := fun i => x i * ys.2 i
  let b : n → ℝ := fun i => -(v i * ys.2 i)
  let w : ℝ → n → ℝ := fun t i => a i + t * b i
  let S : Set ℝ := {t ∈ Set.Ici 0 | ∀ i, 0 < w t i}
  have hg0 : 0 < P.primalObjective x - z := by
    change 0 < P.dualityGap x ys
    rw [LinearProgram.dualityGap_eq_dotProduct hx.1 hy.1]
    exact Finset.sum_pos (fun i _ => mul_pos (hx.2 i) (hy.2 i)) Finset.univ_nonempty
  have hβ : 0 < (Fintype.card n : ℝ) + ρ :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hρ
  have hAu (t : ℝ) : P.A *ᵥ u t = P.b :=
    primalPotentialRay_mulVec P hx.1.1 hG hg0.ne' hβ.ne' t
  have hprod (t : ℝ) (i : n) : w t i = u t i * ys.2 i := by
    change a i + t * b i = (x - t • v) i * ys.2 i
    simp only [a, b, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hS (t : ℝ) : t ∈ S ↔ t ∈ D := by
    change (0 ≤ t ∧ ∀ i, 0 < w t i) ↔ (0 ≤ t ∧ u t ∈ P.primalInterior)
    rw [LinearProgram.mem_primalInterior, hAu]
    simp only [true_and, hprod]
    exact and_congr_right (fun _ => ⟨fun h i => pos_of_mul_pos_left (h i) (hy.2 i).le,
      fun h i => mul_pos (h i) (hy.2 i)⟩)
  have hS₀ : S.Nonempty := by
    refine ⟨0, (hS _).mpr ⟨le_rfl, ?_⟩⟩
    simpa only [u, primalPotentialRay, zero_smul, sub_zero] using hx
  have hg (t : ℝ) : (∑ i, w t i) = u t ⬝ᵥ ys.2 := by simp only [hprod, dotProduct]
  have hpot (t : ℝ) : lpPrimalDualPotential ρ (fun _ => 1) (w t) = f t := by
    have hw : w t = fun i => u t i * ys.2 i := funext (hprod t)
    rw [hw, lpPrimalDualPotential_one_products]
  rcases exists_gap_le_or_isMinOn_affineProductPotential isClosed_Ici a b hρ hε hS₀ with
    ⟨t, ht, htol⟩ | ⟨t, ht, hmin⟩
  · left
    exact ⟨t, (hS t).mp ht, (hg t) ▸ htol⟩
  · right
    refine ⟨t, (hS t).mp ht, isMinOn_iff.mpr fun u' hu => ?_⟩
    change f t ≤ f u'
    rw [← hpot t, ← hpot u']
    exact isMinOn_iff.mp hmin u' ((hS u').mpr hu)

end Ye
