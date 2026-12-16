/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Ye, Section 2.1: Affine perturbation of a shallow cap of the unit ball

A cap cut strictly below the reciprocal of the dimension admits an affine
perturbation with determinant exceeding one. The two cap inequalities support
the dimension-factor bounds for John and Löwner ellipsoids.
This is §2.1 of [ye1997interior].
-/

open Filter Matrix Metric Set
open scoped Matrix Topology

namespace Ye

private theorem small_positive_det_axis_update {d : ℕ} (hd : 0 < d)
    {γ ε : ℝ} (hγ : γ < 1 / (d : ℝ)) (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 ε, 1 < (1 + t * (1 - γ)) * (1 - t * γ) ^ (d - 1) := by
  let k := d - 1
  let f : ℝ → ℝ := fun t ↦ (1 + t * (1 - γ)) * (1 - t * γ) ^ k
  have h₁ : HasDerivAt (fun t : ℝ ↦ 1 + t * (1 - γ)) (1 - γ) 0 := by
    simpa only [id_eq, one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const (1 - γ)).const_add 1)
  have h₂ : HasDerivAt (fun t : ℝ ↦ 1 - t * γ) (-γ) 0 := by
    simpa only [id_eq, one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const γ).const_sub 1)
  have hkc : (k : ℝ) = (d : ℝ) - 1 := by
    change ((d - 1 : ℕ) : ℝ) = _
    rw [Nat.cast_sub (Nat.succ_le_of_lt hd), Nat.cast_one]
  have hderiv : HasDerivAt f (1 - (d : ℝ) * γ) 0 := by
    convert h₁.mul (h₂.pow k) using 1
    simp only [Pi.pow_apply, zero_mul, add_zero, one_pow, mul_one, sub_zero, one_mul, hkc]
    ring
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hpos : 0 < 1 - (d : ℝ) * γ := by
    rwa [sub_pos, mul_comm, ← lt_div_iff₀ hd']
  have hs := hderiv.tendsto_slope_zero_right.eventually_const_lt hpos
  have htε : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < ε :=
    (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 ε ∧ 1 < f t := by
    filter_upwards [hs, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)), htε] with t hh ht hlt
    have ht' : 0 < t := ht
    have hzero : f 0 = 1 := by simp [f]
    simp only [zero_add, smul_eq_mul, hzero] at hh
    exact ⟨⟨ht', hlt⟩, sub_pos.mp (pos_of_mul_pos_right hh (inv_nonneg.mpr ht'.le))⟩
  exact he.exists

variable {m : Type*} [Fintype m]

/-- A coordinate cap cut below $1/m$ admits a self-adjoint affine perturbation
whose determinant exceeds one. The affine map sends the cap into the unit ball,
and the ellipsoid given by its forward image of the unit ball has support
function at most one on the cap. -/
theorem exists_coordinateShallowCap_affinePerturbation (i : m) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : β < 1 / (Fintype.card m : ℝ)) :
    ∃ (A : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (b : EuclideanSpace ℝ m),
      1 < A.det ∧ A.adjoint = A ∧
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ m) 1, x i ≤ β → ‖A x + b‖ ≤ 1) ∧
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ m) 1, x i ≤ β → ‖A x‖ + inner ℝ b x ≤ 1) := by
  classical
  let V := EuclideanSpace ℝ m
  let d := Fintype.card m
  let D := (d : ℝ)
  have : Nonempty m := ⟨i⟩
  have hd : 0 < d := Fintype.card_pos
  have hD : 0 < D := by
    change 0 < (d : ℝ)
    exact_mod_cast hd
  have hD₁ : 1 ≤ D := by
    change 1 ≤ (d : ℝ)
    exact_mod_cast hd
  have hβ₁ : β < 1 := hβ.trans_le ((div_le_iff₀ hD).mpr (by simpa using hD₁))
  let γ := (β + 1 / D) / 2
  let η := γ - β
  have hγ : 0 < γ := div_pos (add_pos_of_nonneg_of_pos hβ₀ (one_div_pos.mpr hD)) (by norm_num)
  change β < 1 / D at hβ
  have hγD : γ < 1 / D := by
    dsimp [γ]
    linarith only [hβ]
  have hη : 0 < η := by
    dsimp [η, γ]
    linarith only [hβ]
  let e := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let g : V := (1 - β) • e
  let M := 2 + γ
  have hM : 0 < M := by positivity
  let ε := min (1 / 2) (min (1 / (2 * γ)) (η / M ^ 2))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨t, ht, hdet⟩ := small_positive_det_axis_update hd hγD hε
  have ht₀ : 0 < t := ht.1
  have hsmall₁ : 0 ≤ 1 - 2 * t * γ := by
    have htγ : t < 1 / (2 * γ) :=
      ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * γ)).mp htγ
    nlinarith
  have hsmall₂ : t * M ^ 2 ≤ η :=
    ((lt_div_iff₀ (by positivity : 0 < M ^ 2)).mp
      (ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le
  let s : m → ℝ := fun j ↦ if j = i then 1 + t * (1 - γ) else 1 - t * γ
  let A := (Matrix.toEuclideanLin (Matrix.diagonal s)).toContinuousLinearMap
  let b := t • g
  have hAdet : A.det = (1 + t * (1 - γ)) * (1 - t * γ) ^ (d - 1) := by
    change LinearMap.det (Matrix.toEuclideanLin (Matrix.diagonal s)) = _
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_diagonal,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm]
    have hs : ∏ j ∈ Finset.univ.erase i, s j = ∏ _j ∈ Finset.univ.erase i, (1 - t * γ) :=
      Finset.prod_congr rfl fun _ hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [hs, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    simp [s, d]
  have hAx (x : V) (j : m) : A x j = s j * x j := by
    change (Matrix.toEuclideanLin (Matrix.diagonal s)) x j = _
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec_diagonal]
  have hformula (x : V) : A x = x + t • (x i • e - γ • x) := by
    apply PiLp.ext
    intro j
    change A x j = x j + t * (x i * e j - γ * x j)
    rw [hAx]
    simp only [s, e, PiLp.single_apply]
    by_cases hj : j = i
    · subst j
      simp only [eq_self, ite_true, mul_one]
      ring
    · simp only [ite_eq_right hj, mul_zero]
      ring
  have hsymm : A.adjoint = A := by
    ext1 x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, hAx]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hg : ‖g‖ = 1 - β := by
    rw [show g = (1 - β) • e from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hβ₁), he, mul_one]
  have hgle : ‖g‖ ≤ 1 := hg.trans_le (sub_le_self _ hβ₀)
  have ht₁ : t < 1 := (ht.2.trans_le (min_le_left _ _)).trans (by norm_num)
  -- Taking `w = g` gives the cap containment estimate, and `w = 0` gives
  -- the squared estimate for the support function.
  have hmain (x : V) (hx : x ∈ closedBall 0 1) (hxi : x i ≤ β) (w : V) (hw : ‖w‖ ≤ 1) :
      ‖A x + t • w‖ ^ 2 + (2 * t) * inner ℝ x (g - w) ≤ 1 := by
    let v := x i • e - γ • x + w
    have hxn : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hxi_abs : |x i| ≤ 1 := (PiLp.norm_apply_le x i).trans hxn
    have hxi_lo : -1 ≤ x i := (abs_le.mp hxi_abs).1
    have hxe : inner ℝ x e = x i := by
      simpa only [one_mul, starRingEnd_apply, star_trivial] using
        EuclideanSpace.inner_single_right i (1 : ℝ) x
    have hinner : inner ℝ x v + inner ℝ x (g - w) ≤ β - γ * ‖x‖ ^ 2 := calc
      _ = (x i) ^ 2 - γ * ‖x‖ ^ 2 + (1 - β) * x i := by
        simp only [v, g, inner_add_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hxe]
        ring
      _ ≤ _ := by
        have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x i + 1 by linarith)
          (sub_nonpos.mpr hxi)
        nlinarith only [hh]
    have hv : ‖v‖ ≤ M := calc
      _ ≤ ‖x i • e - γ • x‖ + ‖w‖ := norm_add_le _ _
      _ ≤ ‖x i • e‖ + ‖γ • x‖ + ‖w‖ := add_le_add_left (norm_sub_le _ _) _
      _ ≤ |x i| + γ * ‖x‖ + 1 := by
        simp only [norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_pos hγ]
        exact add_le_add_right hw _
      _ ≤ M := by
        have h := mul_le_mul_of_nonneg_left hxn hγ.le
        dsimp [M]
        linarith
    have hvsq : ‖v‖ ^ 2 ≤ M ^ 2 := (sq_le_sq₀ (norm_nonneg _) hM.le).mpr hv
    have hxnsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    calc
      _ = ‖x‖ ^ 2 + (2 * t) * (inner ℝ x v + inner ℝ x (g - w)) + t ^ 2 * ‖v‖ ^ 2 := by
        have heq : A x + t • w = x + t • v := by
          rw [hformula]
          dsimp only [v]
          rw [smul_add, add_assoc]
        rw [heq, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht₀, mul_pow]
        ring
      _ ≤ ‖x‖ ^ 2 + (2 * t) * (β - γ * ‖x‖ ^ 2) + t ^ 2 * M ^ 2 :=
        add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hinner (by positivity)) _)
          (mul_le_mul_of_nonneg_left hvsq (sq_nonneg _))
      _ = (1 - 2 * t * γ) * ‖x‖ ^ 2 + 2 * t * β + t ^ 2 * M ^ 2 := by ring
      _ ≤ (1 - 2 * t * γ) * 1 + 2 * t * β + t ^ 2 * M ^ 2 :=
        add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hxnsq hsmall₁) _) _
      _ ≤ 1 := by
        have htη := mul_le_mul_of_nonneg_left hsmall₂ ht₀.le
        dsimp [η] at htη
        nlinarith only [htη, mul_nonneg ht₀.le hη.le]
  refine ⟨A, b, by rw [hAdet]; exact hdet, hsymm, ?_, ?_⟩
  · intro x hx hxi
    have he := hmain x hx hxi g hgle
    simp only [sub_self, inner_zero_right, mul_zero, add_zero] at he
    change ‖A x + t • g‖ ≤ 1
    nlinarith [norm_nonneg (A x + t • g)]
  · intro x hx hxi
    have he := hmain x hx hxi 0 (by simp)
    simp only [smul_zero, add_zero, sub_zero] at he
    have hb : inner ℝ b x = t * inner ℝ x g := by
      rw [show b = t • g from rfl, real_inner_smul_left, real_inner_comm g x]
    have hsq : ‖A x‖ ^ 2 ≤ (1 - inner ℝ b x) ^ 2 := by
      rw [hb]
      nlinarith only [he, sq_nonneg (t * inner ℝ x g)]
    have hxn : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hinner : inner ℝ b x ≤ t := by
      rw [hb]
      apply (mul_le_mul_of_nonneg_left _ ht₀.le).trans_eq (mul_one _)
      exact (real_inner_le_norm x g).trans
        ((mul_le_mul hxn hgle (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hh := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 1 - inner ℝ b x by linarith)).mp hsq
    linarith

end Ye
