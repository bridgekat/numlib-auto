/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.MeritDerivative

/-!
# Stationary points of the Fischer–Burmeister KKT merit
-/

open Constrained InnerProductSpace Numlib.Optimization Set

namespace Complementarity.KKT

variable {n e m : Type*} [Fintype n] [Fintype e] [Fintype m]

local notation "E" => EuclideanSpace ℝ n
local notation "M" => EuclideanSpace ℝ e
local notation "V" => EuclideanSpace ℝ m
local notation "X" => EuclideanSpace ℝ ((n ⊕ e) ⊕ m)

variable {F : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
  {h : e → EuclideanSpace ℝ n → ℝ} {g : m → EuclideanSpace ℝ n → ℝ}

private theorem fb_energy {s lam dg : m → ℝ} {w : m → ℝ × ℝ} {Q : ℝ}
    (hw : ∀ i, IsFischerBurmeisterWeights (lam i, s i) (w i))
    (hQ : 0 ≤ Q)
    (hzero : Q - (∑ i, (w i).2 * fischerBurmeister (lam i) (s i) * dg i) = 0)
    (hstat : ∀ i,
      dg i + (w i).1 * fischerBurmeister (lam i) (s i) = 0 ∨
      (lam i = 0 ∧ 0 ≤ dg i + (w i).1 * fischerBurmeister (lam i) (s i))) :
    Q = 0 ∧ ∀ i, fischerBurmeister (lam i) (s i) = 0 := by
  classical
  let r (i : m) := fischerBurmeister (lam i) (s i)
  let a (i : m) := (w i).1 * r i
  let b (i : m) := (w i).2 * r i
  have hpos (i : m) (hne : r i ≠ 0) : 0 < -(b i * dg i) := by
    have ha := (hw i).weighted_sign (Or.inl rfl)
    have hb := (hw i).weighted_sign (Or.inr rfl)
    change (0 < a i ↔ r i < 0) ∧ (a i = 0 ↔ r i = 0) ∧ (a i < 0 ↔ 0 < r i) at ha
    change (0 < b i ↔ r i < 0) ∧ (b i = 0 ↔ r i = 0) ∧ (b i < 0 ↔ 0 < r i) at hb
    rcases hstat i with he | ⟨hl, hge⟩
    · have hd : dg i = -a i := eq_neg_of_add_eq_zero_left he
      rw [hd, mul_neg, neg_neg]
      rcases lt_or_gt_of_ne hne with hr | hr
      · exact mul_pos (hb.1.mpr hr) (ha.1.mpr hr)
      · exact mul_pos_of_neg_of_neg (hb.2.2.mpr hr) (ha.2.2.mpr hr)
    · have hr : 0 ≤ r i := by
        dsimp [r, fischerBurmeister]
        rw [hl, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, sub_zero, Real.sqrt_sq_eq_abs]
        exact sub_nonneg.mpr (le_abs_self (s i))
      have hr' : 0 < r i := lt_of_le_of_ne hr hne.symm
      have hd : 0 < dg i := by
        change 0 ≤ dg i + a i at hge
        linarith only [hge, ha.2.2.mpr hr']
      exact neg_pos.mpr (mul_neg_of_neg_of_pos (hb.2.2.mpr hr') hd)
  have hn (i : m) : 0 ≤ -(b i * dg i) := by
    by_cases hr : r i = 0
    · simp [b, hr]
    · exact (hpos i hr).le
  have hsum : Q + (∑ i, -(b i * dg i)) = 0 := by
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
    exact hzero
  have hs : 0 ≤ (∑ i, -(b i * dg i)) := Finset.sum_nonneg fun i _ ↦ hn i
  have hz : (∑ i, -(b i * dg i)) = 0 := by linarith only [hQ, hs, hsum]
  refine ⟨by linarith only [hQ, hs, hsum], fun i ↦ ?_⟩
  by_contra hi
  exact (hpos i hi).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hn i).mp hz i
    (Finset.mem_univ i))

private theorem meritDerivative_blocks [DecidableEq e] [DecidableEq m]
    (hF : ContDiff ℝ 1 F) (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (x : E) (μ : M) (lam : V) {w : m → ℝ × ℝ}
    (hw : ∀ i, IsFischerBurmeisterWeights (lam i, -g i x) (w i)) :
    let L := fun y ↦ vectorLagrangian F h g y μ lam
    let D := fderiv ℝ (fischerBurmeisterMerit F h g) (triple x μ lam)
    (∀ v : E, D (triple v 0 0) =
      inner ℝ (L x) (fderiv ℝ L x v) + (∑ j, h j x * fderiv ℝ (h j) x v) -
      ∑ i, (w i).2 * fischerBurmeister (lam i) (-g i x) * fderiv ℝ (g i) x v) ∧
      (∀ j : e, D (triple 0 (PiLp.single 2 j 1) 0) = fderiv ℝ (h j) x (L x)) ∧
      ∀ i : m, D (triple 0 0 (PiLp.single 2 i 1)) =
        fderiv ℝ (g i) x (L x) + (w i).1 * fischerBurmeister (lam i) (-g i x) := by
  refine ⟨fun v ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [fischerBurmeisterMerit_fderiv_apply hF hh hg x v μ (0 : M) lam (0 : V) hw]
    simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [fischerBurmeisterMerit_fderiv_apply hF hh hg x (0 : E) μ _ lam (0 : V) hw]
    simp [PiLp.single_apply, ite_mul, Finset.sum_ite_eq']
  · rw [fischerBurmeisterMerit_fderiv_apply hF hh hg x (0 : E) μ (0 : M) lam _ hw]
    simp [PiLp.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq', mul_comm]

omit [Fintype e] [Fintype m] in
/-- The equality residual of a consistent affine system lies in the image of
the equality derivative at every point. -/
theorem exists_fderiv_eq_equality_residual_of_affine
    (h : e → E →ᵃ[ℝ] ℝ) (x : E) (hconsistent : ∃ y, ∀ j, h j y = 0) :
    ∃ v : E, ∀ j, fderiv ℝ (fun y ↦ h j y) x v = h j x := by
  obtain ⟨y, hy⟩ := hconsistent
  refine ⟨x - y, fun j ↦ ?_⟩
  rw [(h j).hasFDerivAt_of_finiteDimensional x |>.fderiv]
  change (h j).linear (x - y) = h j x
  rw [← vsub_eq_sub, (h j).linear_apply_vsub, vsub_eq_sub, hy, sub_zero]

private theorem isVIKKTPoint_of_stationary_blocks (x : E) (μ : M) (lam : V)
    {w : m → ℝ × ℝ}
    (hrange : ∃ v : E, ∀ j, fderiv ℝ (h j) x v = h j x)
    (hP : let L := fun y ↦ vectorLagrangian F h g y μ lam
      ∀ v : E, inner ℝ (L x) (fderiv ℝ L x v) + (∑ j, h j x * fderiv ℝ (h j) x v) -
        ∑ i, (w i).2 * fischerBurmeister (lam i) (-g i x) * fderiv ℝ (g i) x v = 0)
    (hL : vectorLagrangian F h g x μ lam = 0) (hFB : ∀ i, fischerBurmeister (lam i) (-g i x) = 0) :
    IsVIKKTPoint F h g x μ lam := by
  obtain ⟨v, hv⟩ := hrange
  have he := hP v
  simp only [hL, inner_zero_left, zero_add, hFB, mul_zero, zero_mul, Finset.sum_const_zero,
    sub_zero, hv] at he
  have hn : ∀ j, h j x = 0 := fun j ↦
    mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_self_nonneg (h j x))).mp he j (Finset.mem_univ j))
  have hc i := fischerBurmeister_eq_zero_iff.mp (hFB i)
  exact isVIKKTPoint_iff.mpr
    ⟨mem_feasible.mpr ⟨hn, fun i ↦ nonpos_of_neg_nonneg (hc i).2.1⟩, hL,
      fun i ↦ (hc i).1, fun i ↦ by simpa only [mul_neg, neg_eq_zero] using (hc i).2.2⟩

/-- Positive semidefiniteness and strict positivity on the common constraint
null space ensure that an unconstrained stationary merit point is KKT. -/
theorem isVIKKTPoint_of_fischerBurmeisterMerit_stationary (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (x : E) (μ : M) (lam : V)
    (hstat : fderiv ℝ (fischerBurmeisterMerit F h g) (triple x μ lam) = 0)
    (hpsd : ∀ v : E, 0 ≤ inner ℝ v (fderiv ℝ (fun y ↦ vectorLagrangian F h g y μ lam) x v))
    (hstrict : ∀ v : E, (∀ j, fderiv ℝ (h j) x v = 0) → (∀ i, fderiv ℝ (g i) x v = 0) →
      v ≠ 0 → 0 < inner ℝ v (fderiv ℝ (fun y ↦ vectorLagrangian F h g y μ lam) x v))
    (hrange : ∃ v : E, ∀ j, fderiv ℝ (h j) x v = h j x) :
    IsVIKKTPoint F h g x μ lam := by
  classical
  let w (i : m) := fischerBurmeisterWeights (lam i, -g i x)
  have hw (i : m) : IsFischerBurmeisterWeights (lam i, -g i x) (w i) :=
    isFischerBurmeisterWeights_weights _
  obtain ⟨hP, hM, hV⟩ := meritDerivative_blocks hF hh hg x μ lam hw
  rw [hstat] at hP hM hV
  simp only [zero_apply, eq_comm (a := (0 : ℝ))] at hP hM hV
  let L := fun y ↦ vectorLagrangian F h g y μ lam
  let v := L x
  have hMv (j : e) : fderiv ℝ (h j) x v = 0 := hM j
  have he := hP v
  simp only [hMv, mul_zero, Finset.sum_const_zero, add_zero] at he
  obtain ⟨hzero, hFB⟩ := fb_energy hw (hpsd v) he (fun i ↦ Or.inl (hV i))
  have hG (i : m) : fderiv ℝ (g i) x v = 0 := by
    simpa only [hFB i, mul_zero, add_zero] using hV i
  have hz : v = 0 := by
    by_contra hn
    exact (hstrict v hM hG hn).ne' hzero
  exact isVIKKTPoint_of_stationary_blocks x μ lam hrange hP hz hFB

/-- Stationarity of the Fischer–Burmeister KKT merit with the inequality
multipliers constrained to be nonnegative. -/
def IsNonnegMultiplierStationary [DecidableEq m]
    (F : E → E) (h : e → E → ℝ) (g : m → E → ℝ) (x : E) (μ : M) (lam : V) : Prop :=
  let D := fderiv ℝ (fischerBurmeisterMerit F h g) (triple x μ lam)
  (∀ v : E, D (triple v 0 0) = 0) ∧ (∀ p : M, D (triple 0 p 0) = 0) ∧
    ∀ i : m, 0 ≤ lam i ∧ 0 ≤ D (triple 0 0 (PiLp.single 2 i 1)) ∧
      lam i * D (triple 0 0 (PiLp.single 2 i 1)) = 0

/-- On the multiplier orthant, strict copositivity is needed only in
directions compatible with the complementarity status of the coordinates. -/
theorem isVIKKTPoint_of_fischerBurmeisterMerit_nonnegMultiplierStationary [DecidableEq m]
    (hF : ContDiff ℝ 1 F) (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (x : E) (μ : M) (lam : V) (hstat : IsNonnegMultiplierStationary F h g x μ lam)
    (hpsd : ∀ v : E, 0 ≤ inner ℝ v (fderiv ℝ (fun y ↦ vectorLagrangian F h g y μ lam) x v))
    (hstrict : ∀ v : E, (∀ j, fderiv ℝ (h j) x v = 0) →
      (∀ i, if lam i = 0 ∧ fischerBurmeister (lam i) (-g i x) = 0 then
        0 ≤ fderiv ℝ (g i) x v else fderiv ℝ (g i) x v = 0) →
      v ≠ 0 → 0 < inner ℝ v (fderiv ℝ (fun y ↦ vectorLagrangian F h g y μ lam) x v))
    (hrange : ∃ v : E, ∀ j, fderiv ℝ (h j) x v = h j x) :
    IsVIKKTPoint F h g x μ lam := by
  classical
  let w (i : m) := fischerBurmeisterWeights (lam i, -g i x)
  have hw (i : m) : IsFischerBurmeisterWeights (lam i, -g i x) (w i) :=
    isFischerBurmeisterWeights_weights _
  obtain ⟨hP, hM, hV⟩ := meritDerivative_blocks hF hh hg x μ lam hw
  let L := fun y ↦ vectorLagrangian F h g y μ lam
  let v := L x
  have hP' d := (hP d).symm.trans (hstat.1 d)
  have hM' j := (hM j).symm.trans (hstat.2.1 (PiLp.single 2 j 1))
  have hV' (i : m) := hV i ▸ hstat.2.2 i
  have hMv (j : e) : fderiv ℝ (h j) x v = 0 := hM' j
  have he := hP' v
  simp only [hMv, mul_zero, Finset.sum_const_zero, add_zero] at he
  have hrow i : fderiv ℝ (g i) x v + (w i).1 * fischerBurmeister (lam i) (-g i x) = 0 ∨
      (lam i = 0 ∧ 0 ≤ fderiv ℝ (g i) x v + (w i).1 * fischerBurmeister (lam i) (-g i x)) := by
    rcases mul_eq_zero.mp (hV' i).2.2 with hout | hin
    · exact Or.inr ⟨hout, (hV' i).2.1⟩
    · exact Or.inl hin
  obtain ⟨hq, hFB⟩ := fb_energy hw (hpsd v) he hrow
  have hcone i : if lam i = 0 ∧ fischerBurmeister (lam i) (-g i x) = 0 then
      0 ≤ fderiv ℝ (g i) x v else fderiv ℝ (g i) x v = 0 := by
    have hv := hV' i
    rw [hFB i, mul_zero, add_zero] at hv
    simp only [hFB i, and_true]
    split_ifs with hzero
    · exact hv.2.1
    · exact (mul_eq_zero.mp hv.2.2).resolve_left hzero
  have hz : v = 0 := by
    by_contra hn
    exact (hstrict v hM' hcone hn).ne' hq
  exact isVIKKTPoint_of_stationary_blocks x μ lam hrange hP' hz hFB

end Complementarity.KKT
