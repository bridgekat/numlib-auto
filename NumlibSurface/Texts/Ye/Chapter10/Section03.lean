/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter10.Section02

/-!
# Ye, Section 10.3: High-order predictor–corrector method

This module formalizes Algorithm 10.1 of [ye1997interior]. At a point $(x, s)$ of the one-sided wide
neighborhood $\mathcal N_\infty^-(\eta)$, the coefficients $d^{(j)}$, $j = 1, \dots, r$, solve the
Newton system with the same matrix and convolution right-hand sides (10.16)–(10.17), and the next
iterate lies on the polynomial curve $x(\theta) = x + \sum_j \theta^j d_x^{(j)}$. Every point on
the curve satisfies the affine equations, and the gap decreases affinely in $\theta$.

## Main definitions

* Equations (10.16)–(10.17), `Ye.higherOrderCoefficients`: the coefficient recursion.
* Algorithm 10.1, `Ye.algorithm_10_1`: one step of the high-order method.

## Deviations from the source

* **Algorithm 10.1** (reading). The step takes the largest parameter keeping the curve in the
  neighborhood; a search that reaches the gap tolerance at an admissible parameter may stop there.
  See `Ye.algorithm_10_1`.
-/

namespace Ye

open Matrix Set

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Primal, dual multiplier, and dual slack components of a polynomial
predictor coefficient or of a point on its curve. -/
structure HigherOrderLPDirection (m n : Type*) where
  /-- The primal variables. -/
  x : n → ℝ
  /-- The dual multipliers. -/
  y : m → ℝ
  /-- The dual slacks. -/
  s : n → ℝ

/-- Equations (10.16)–(10.17) of [ye1997interior]. Each coefficient satisfies the
homogeneous feasibility equations. The first coefficient has the ordinary Newton
right-hand side, and subsequent right-hand sides are negative convolutions. -/
def higherOrderCoefficients (P : LinearProgram m n) (x s : n → ℝ) (r : ℕ) (γ : ℝ)
    (d : ℕ → HigherOrderLPDirection m n) : Prop :=
  ∀ j ∈ Finset.Icc 1 r,
    P.A *ᵥ (d j).x = 0 ∧ P.Aᵀ *ᵥ (d j).y + (d j).s = 0 ∧
      ∀ i, s i * (d j).x i + x i * (d j).s i =
        if j = 1 then γ * ((x ⬝ᵥ s) / Fintype.card n) - x i * s i
        else -∑ t ∈ Finset.Ico 1 j, (d t).x i * (d (j - t)).s i

/-- The degree-$r$ feasible predictor curve in Algorithm 10.1. -/
def higherOrderCurve (x : n → ℝ) (ys : (m → ℝ) × (n → ℝ)) (r : ℕ)
    (d : ℕ → HigherOrderLPDirection m n) (t : ℝ) : HigherOrderLPDirection m n :=
  ⟨x + ∑ j ∈ Finset.Icc 1 r, t ^ j • (d j).x,
    ys.1 + ∑ j ∈ Finset.Icc 1 r, t ^ j • (d j).y,
    ys.2 + ∑ j ∈ Finset.Icc 1 r, t ^ j • (d j).s⟩

/-- The one-sided wide neighborhood in Algorithm 10.1. -/
def higherOrderWideNeighborhood (P : LinearProgram m n) (η : ℝ)
    (q : HigherOrderLPDirection m n) : Prop :=
  q.x ∈ P.primalInterior ∧ (q.y, q.s) ∈ P.dualInterior ∧
    ∀ i, η * ((q.x ⬝ᵥ q.s) / Fintype.card n) ≤ q.x i * q.s i

/-- The admissible parameters keep the entire preceding curve segment in the
wide neighborhood. -/
def higherOrderAdmissible (P : LinearProgram m n) (η : ℝ)
    (x : n → ℝ) (ys : (m → ℝ) × (n → ℝ)) (r : ℕ)
    (d : ℕ → HigherOrderLPDirection m n) : Set ℝ :=
  {t | 0 ≤ t ∧ ∀ u ∈ Icc 0 t, higherOrderWideNeighborhood P η (higherOrderCurve x ys r d u)}

/-- **Algorithm 10.1** of [ye1997interior]. Given $(x^k, s^k) \in \mathcal N_\infty^-(\eta)$, an
order $r$, $\gamma \in (0, 1)$ and a tolerance $\varepsilon$, a step computes the coefficients
(10.16)–(10.17) and moves to the point of the polynomial curve at the largest parameter $\theta \in
(0, 1]$ such that the curve stays in the neighborhood on $[0, \theta]$.

**Reading.** The source takes the largest $\theta$ with the curve in the neighborhood. Above the
tolerance this parameter is attained; the step may also stop at an admissible parameter whose gap
already meets the tolerance, where the strict neighborhood could otherwise omit the endpoint. -/
def algorithm_10_1 (P : LinearProgram m n) (r : ℕ) (η γ ε : ℝ)
    (q q' : HigherOrderLPDirection m n) : Prop :=
  (q.x ⬝ᵥ q.s ≤ ε ∧ q' = q) ∨
    (ε < q.x ⬝ᵥ q.s ∧ ∃ d,
      higherOrderCoefficients P q.x q.s r γ d ∧
      ∃ t ∈ higherOrderAdmissible P η q.x (q.y, q.s) r d,
        q' = higherOrderCurve q.x (q.y, q.s) r d t ∧
          (q'.x ⬝ᵥ q'.s ≤ ε ∨ IsGreatest (higherOrderAdmissible P η q.x (q.y, q.s) r d) t))

/-- A primal coefficient is orthogonal to every dual slack coefficient.
The orders of the two coefficients may differ. -/
theorem higherOrderCoefficients_cross {P : LinearProgram m n} {x s : n → ℝ} {r : ℕ}
    {γ : ℝ} {d : ℕ → HigherOrderLPDirection m n}
    (hd : higherOrderCoefficients P x s r γ d) {j k : ℕ}
    (hj : j ∈ Finset.Icc 1 r) (hk : k ∈ Finset.Icc 1 r) :
    (d j).x ⬝ᵥ (d k).s = 0 := by
  have h := congrArg ((d j).x ⬝ᵥ ·) (hd k hk).2.1
  rw [dotProduct_add, dotProduct_transpose_mulVec, (hd j hj).1,
    dotProduct_zero, zero_add, dotProduct_zero] at h
  exact h

/-- Every point on the predictor curve satisfies the original affine
feasibility equalities. -/
theorem higherOrderCurve_affine {P : LinearProgram m n} {x : n → ℝ}
    {ys : (m → ℝ) × (n → ℝ)} {r : ℕ} {γ : ℝ} {d : ℕ → HigherOrderLPDirection m n}
    (hx : P.A *ᵥ x = P.b) (hy : P.Aᵀ *ᵥ ys.1 + ys.2 = P.c)
    (hd : higherOrderCoefficients P x ys.2 r γ d) (t : ℝ) :
    let q := higherOrderCurve x ys r d t
    P.A *ᵥ q.x = P.b ∧ P.Aᵀ *ᵥ q.y + q.s = P.c := by
  dsimp [higherOrderCurve]
  simp only [mulVec_add, mulVec_sum, mulVec_smul]
  constructor
  · rw [hx, Finset.sum_eq_zero (fun j hj ↦ by rw [(hd j hj).1, smul_zero]), add_zero]
  · rw [add_add_add_comm, hy, ← Finset.sum_add_distrib]
    refine add_eq_left.mpr (Finset.sum_eq_zero fun j hj ↦ ?_)
    rw [← smul_add, (hd j hj).2.1, smul_zero]

/-- In the total gap, all higher-order linear coefficient contributions vanish.
Only the first coefficient changes the total linearized complementarity. -/
theorem higherOrderCoefficients_gap_slope [Nonempty n] {P : LinearProgram m n}
    {x s : n → ℝ} {r : ℕ} {γ : ℝ} {d : ℕ → HigherOrderLPDirection m n}
    (hd : higherOrderCoefficients P x s r γ d) {j : ℕ} (hj : j ∈ Finset.Icc 1 r) :
    (d j).x ⬝ᵥ s + x ⬝ᵥ (d j).s = if j = 1 then (γ - 1) * (x ⬝ᵥ s) else 0 := by
  have hsum := Finset.sum_congr
    (rfl : (Finset.univ : Finset n) = Finset.univ) fun i _ ↦ (hd j hj).2.2 i
  rw [Finset.sum_add_distrib] at hsum
  have hleft : (∑ i, s i * (d j).x i) + ∑ i, x i * (d j).s i =
      (d j).x ⬝ᵥ s + x ⬝ᵥ (d j).s := by
    change s ⬝ᵥ (d j).x + x ⬝ᵥ (d j).s = _
    rw [dotProduct_comm s (d j).x]
  rw [hleft] at hsum
  by_cases hj₁ : j = 1
  · simp only [ite_eq_left hj₁, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hsum ⊢
    change (d j).x ⬝ᵥ s + x ⬝ᵥ (d j).s =
      ↑(Fintype.card n) * (γ * ((x ⬝ᵥ s) / ↑(Fintype.card n))) - x ⬝ᵥ s at hsum
    have hn : (Fintype.card n : ℝ) ≠ 0 := by positivity
    rw [hsum]
    field_simp [hn]
  · simp only [ite_eq_right hj₁, Finset.sum_neg_distrib] at hsum ⊢
    rw [Finset.sum_comm] at hsum
    rw [hsum, neg_eq_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    exact higherOrderCoefficients_cross hd
      (Finset.mem_Icc.mpr (by have := Finset.mem_Ico.mp hk; have := Finset.mem_Icc.mp hj; omega))
      (Finset.mem_Icc.mpr (by have := Finset.mem_Ico.mp hk; have := Finset.mem_Icc.mp hj; omega))

/-- The complementarity gap along the polynomial curve decreases affinely,
independently of the order of the predictor. -/
theorem higherOrderCurve_gap [Nonempty n] {P : LinearProgram m n} {x : n → ℝ}
    {ys : (m → ℝ) × (n → ℝ)} {r : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    {d : ℕ → HigherOrderLPDirection m n} (hd : higherOrderCoefficients P x ys.2 r γ d) (t : ℝ) :
    let q := higherOrderCurve x ys r d t
    q.x ⬝ᵥ q.s = (1 + (γ - 1) * t) * (x ⬝ᵥ ys.2) := by
  let I := Finset.Icc 1 r
  let dx : n → ℝ := ∑ j ∈ I, t ^ j • (d j).x
  let ds : n → ℝ := ∑ j ∈ I, t ^ j • (d j).s
  have hcross : dx ⬝ᵥ ds = 0 := by
    rw [show dx = ∑ j ∈ I, t ^ j • (d j).x from rfl, sum_dotProduct]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [smul_dotProduct, show ds = ∑ k ∈ I, t ^ k • (d k).s from rfl, dotProduct_sum]
    rw [Finset.sum_eq_zero, smul_zero]
    intro k hk
    rw [dotProduct_smul, higherOrderCoefficients_cross hd hj hk, smul_zero]
  have hlinear : dx ⬝ᵥ ys.2 + x ⬝ᵥ ds = t * ((γ - 1) * (x ⬝ᵥ ys.2)) := by
    unfold dx ds
    rw [sum_dotProduct, dotProduct_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ j ∈ I, t ^ j * (if j = 1 then (γ - 1) * (x ⬝ᵥ ys.2) else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [smul_dotProduct, dotProduct_smul, ← smul_add, higherOrderCoefficients_gap_slope hd hj]
        rfl
      _ = _ := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro j _ hj
          simp [hj]
        · exact fun h ↦ (h (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)).elim
  change (x + dx) ⬝ᵥ (ys.2 + ds) = _
  simp only [dotProduct_add, add_dotProduct, hcross]
  linear_combination hlinear


omit [Fintype m] [Fintype n] in
/-- The polynomial curve starts at the current primal-dual point. -/
theorem higherOrderCurve_zero (x : n → ℝ) (ys : (m → ℝ) × (n → ℝ)) (r : ℕ)
    (d : ℕ → HigherOrderLPDirection m n) :
    higherOrderCurve x ys r d 0 = ⟨x, ys.1, ys.2⟩ := by
  have hz (j : ℕ) (hj : j ∈ Finset.Icc 1 r) : (0 : ℝ) ^ j = 0 :=
    zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  simp only [higherOrderCurve, HigherOrderLPDirection.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [Finset.sum_eq_zero (fun j hj ↦ by rw [hz j hj, zero_smul]), add_zero]

/-- Above positive tolerance the one-sided wide neighborhood is closed along
the feasible polynomial curve. Thus the search in Algorithm 10.1 attains
its largest parameter or reaches the tolerance at an admissible parameter. -/
theorem higherOrderAdmissible_attainment_or_tolerance [Nonempty n]
    {P : LinearProgram m n} {q : HigherOrderLPDirection m n} {η γ ε : ℝ}
    (hη : 0 < η) (hγ : γ < 1) (hε : 0 < ε) (hstart : higherOrderWideNeighborhood P η q)
    (hgap : ε < q.x ⬝ᵥ q.s) {r : ℕ} (hr : 1 ≤ r) {d : ℕ → HigherOrderLPDirection m n}
    (hd : higherOrderCoefficients P q.x q.s r γ d) :
    ∃ t ∈ higherOrderAdmissible P η q.x (q.y, q.s) r d,
      (higherOrderCurve q.x (q.y, q.s) r d t).x ⬝ᵥ
        (higherOrderCurve q.x (q.y, q.s) r d t).s ≤ ε ∨
      IsGreatest (higherOrderAdmissible P η q.x (q.y, q.s) r d) t := by
  let C := higherOrderCurve q.x (q.y, q.s) r d
  let g := q.x ⬝ᵥ q.s
  let cap := (1 - ε / g) / (1 - γ)
  let T := higherOrderAdmissible P η q.x (q.y, q.s) r d
  have hg : 0 < g := hε.trans hgap
  have hγ' : 0 < 1 - γ := sub_pos.mpr hγ
  have hn : 0 < (Fintype.card n : ℝ) := by positivity
  have hcap : 0 < cap := div_pos
    (sub_pos.mpr ((div_lt_iff₀ hg).mpr (by simpa only [one_mul] using hgap))) hγ'
  have hCg (u : ℝ) : (C u).x ⬝ᵥ (C u).s = (1 + (γ - 1) * u) * g :=
    higherOrderCurve_gap hr hd u
  have hcapgap : (1 + (γ - 1) * cap) * g = ε := by
    dsimp [cap]
    field_simp [hg.ne', hγ'.ne']
    ring
  have hgmin {u : ℝ} (hu : u ≤ cap) : ε ≤ (C u).x ⬝ᵥ (C u).s := by
    rw [hCg, ← hcapgap]
    apply mul_le_mul_of_nonneg_right _ hg.le
    linarith only [mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr hγ.le)]
  have hCx (i : n) : Continuous fun u ↦ (C u).x i := by
    simp only [C, higherOrderCurve, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hCs (i : n) : Continuous fun u ↦ (C u).s i := by
    simp only [C, higherOrderCurve, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hCgap : Continuous fun u ↦ (C u).x ⬝ᵥ (C u).s := by
    simp only [hCg]
    fun_prop
  let B (u : ℝ) (i : n) : Prop :=
    0 ≤ (C u).x i ∧ 0 ≤ (C u).s i ∧
      η * (((C u).x ⬝ᵥ (C u).s) / Fintype.card n) ≤ (C u).x i * (C u).s i
  let R : Set ℝ := {t ∈ Icc 0 cap | ∀ v : Icc (0 : ℝ) 1, ∀ i, B (v.val * t) i}
  have hR : IsCompact R := by
    refine (isCompact_Icc (a := (0 : ℝ)) (b := cap)).of_isClosed_subset ?_ fun t ht ↦ ht.1
    change IsClosed (Icc 0 cap ∩ {t : ℝ | ∀ v : Icc (0 : ℝ) 1, ∀ i, B (v.val * t) i})
    apply isClosed_Icc.inter
    rw [show {t : ℝ | ∀ v : Icc (0 : ℝ) 1, ∀ i, B (v.val * t) i} =
        ⋂ v : Icc (0 : ℝ) 1, ⋂ i, {t : ℝ | B (v.val * t) i} by ext t; simp]
    refine isClosed_iInter fun v ↦ isClosed_iInter fun i ↦ ?_
    have hmul : Continuous fun t : ℝ ↦ v.val * t := continuous_const.mul continuous_id
    exact (isClosed_le continuous_const ((hCx i).comp hmul)).inter
      ((isClosed_le continuous_const ((hCs i).comp hmul)).inter
      (isClosed_le (continuous_const.mul ((hCgap.comp hmul).div_const _))
        (((hCx i).comp hmul).mul ((hCs i).comp hmul))))
  have hCx₀ : C 0 = q := by
    unfold C
    rw [higherOrderCurve_zero]
  have h0 : 0 ∈ R := by
    refine ⟨⟨le_rfl, hcap.le⟩, fun v i ↦ ?_⟩
    rw [mul_zero]
    unfold B
    rw [hCx₀]
    exact ⟨((P.mem_primalInterior.mp hstart.1).2 i).le,
      ((P.mem_dualInterior.mp hstart.2.1).2 i).le, hstart.2.2 i⟩
  have hrelax {t : ℝ} (ht : t ∈ T) (h : t ≤ cap) : t ∈ R := by
    refine ⟨⟨ht.1, h⟩, fun v i ↦ ?_⟩
    have hv : v.val * t ∈ Icc 0 t := ⟨mul_nonneg v.property.1 ht.1,
      (mul_le_mul_of_nonneg_right v.property.2 ht.1).trans_eq (one_mul t)⟩
    have hw := ht.2 _ hv
    exact ⟨((P.mem_primalInterior.mp hw.1).2 i).le,
      ((P.mem_dualInterior.mp hw.2.1).2 i).le, hw.2.2 i⟩
  have hstrict {t : ℝ} (ht : t ∈ R) : t ∈ T := by
    refine ⟨ht.1.1, fun u hu ↦ ?_⟩
    obtain ⟨v, hv⟩ : ∃ v : Icc (0 : ℝ) 1, v.val * t = u := by
      by_cases ht₀ : t = 0
      · refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
        have hu₀ : u = 0 := le_antisymm (ht₀ ▸ hu.2) hu.1
        simp [hu₀]
      · have htpos : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm ht₀)
        exact ⟨⟨u / t, div_nonneg hu.1 htpos.le,
          (div_le_iff₀ htpos).mpr (by simpa only [one_mul] using hu.2)⟩,
          div_mul_cancel₀ u ht₀⟩
    have hcoord i := ht.2 v i
    simp only [hv] at hcoord
    have hprod (i : n) : 0 < (C u).x i * (C u).s i :=
      (mul_pos hη (div_pos (hε.trans_le (hgmin (hu.2.trans ht.1.2))) hn)).trans_le (hcoord i).2.2
    obtain ⟨ha, hc⟩ := higherOrderCurve_affine (P.mem_primalInterior.mp hstart.1).1
      (P.mem_dualInterior.mp hstart.2.1).1 hd u
    exact ⟨P.mem_primalInterior.mpr ⟨ha, fun i ↦ pos_of_mul_pos_left (hprod i) (hcoord i).2.1⟩,
      P.mem_dualInterior.mpr ⟨hc, fun i ↦ pos_of_mul_pos_right (hprod i) (hcoord i).1⟩,
      fun i ↦ (hcoord i).2.2⟩
  obtain ⟨t, ht, hm⟩ := hR.exists_isMaxOn ⟨0, h0⟩ continuous_id.continuousOn
  have htT := hstrict ht
  refine ⟨t, htT, ?_⟩
  by_cases h : t = cap
  · exact Or.inl (by rw [h, hCg, hcapgap])
  · right
    refine ⟨htT, fun u hu ↦ ?_⟩
    by_cases huc : u ≤ cap
    · exact hm (hrelax hu huc)
    · have hcapT : cap ∈ T := ⟨hcap.le, fun w hw ↦ hu.2 w ⟨hw.1, hw.2.trans (le_of_not_ge huc)⟩⟩
      exact (h (le_antisymm ht.1.2 (hm (hrelax hcapT le_rfl)))).elim

/-- When the coefficient solves are available, the guarded higher-order
iteration has a next point in the wide neighborhood. -/
theorem algorithm_10_1_step_exists [Nonempty n] {P : LinearProgram m n}
    {q : HigherOrderLPDirection m n} {η γ ε : ℝ} (hη : 0 < η) (hγ : γ < 1) (hε : 0 < ε)
    (hstart : higherOrderWideNeighborhood P η q) {r : ℕ} (hr : 1 ≤ r)
    (hcoeff : ∃ d, higherOrderCoefficients P q.x q.s r γ d) :
    ∃ q', higherOrderWideNeighborhood P η q' ∧ algorithm_10_1 P r η γ ε q q' := by
  by_cases hgap : ε < q.x ⬝ᵥ q.s
  · obtain ⟨d, hd⟩ := hcoeff
    obtain ⟨t, ht, hstep⟩ :=
      higherOrderAdmissible_attainment_or_tolerance hη hγ hε hstart hgap hr hd
    exact ⟨_, ht.2 t ⟨ht.1, le_rfl⟩, Or.inr ⟨hgap, d, hd, t, ht, rfl, hstep⟩⟩
  · exact ⟨q, hstart, Or.inl ⟨le_of_not_gt hgap, rfl⟩⟩


/-- With independent constraint rows, the common Newton coefficient system
is solvable for every right-hand side. -/
theorem higherOrderCoefficient_exists (P : LinearProgram m n) {x s : n → ℝ}
    (hA : LinearIndependent ℝ P.A) (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (a : n → ℝ) :
    ∃ d : HigherOrderLPDirection m n,
      P.A *ᵥ d.x = 0 ∧ P.Aᵀ *ᵥ d.y + d.s = 0 ∧
        ∀ i, s i * d.x i + x i * d.s i = a i := by
  classical
  let scale (i : n) := Real.sqrt (x i / s i)
  let c (i : n) := a i / x i
  let b : m → ℝ := 0
  let G := scaledNormalMatrix P.A scale
  let rhs := b - (P.A * diagonal (fun i ↦ scale i ^ 2)) *ᵥ c
  let y := G⁻¹ *ᵥ rhs
  have hpos (i : n) : 0 < scale i := Real.sqrt_pos.mpr (div_pos (hx i) (hs i))
  have hG : IsUnit G := (scaledNormalMatrix_posDef P.A scale hA hpos).isUnit
  have hny : G *ᵥ y = rhs := by
    rw [show y = G⁻¹ *ᵥ rhs from rfl, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG), one_mulVec]
  obtain ⟨dx, hdx, ha⟩ :=
    (normalEquation_iff_augmented P.A scale c b y (fun i ↦ (hpos i).ne')).mpr hny
  refine ⟨⟨dx, y, -(P.Aᵀ *ᵥ y)⟩, ha, add_neg_cancel _, fun i ↦ ?_⟩
  have hi := congrFun hdx i
  simp only [mulVec_diagonal, Pi.sub_apply] at hi
  have ht : scale i ^ 2 = x i / s i :=
    Real.sq_sqrt (div_nonneg (hx i).le (hs i).le)
  rw [ht, inv_div] at hi
  change s i / x i * dx i - (P.Aᵀ *ᵥ y) i = a i / x i at hi
  field_simp [(hx i).ne'] at hi
  change s i * dx i + x i * -(P.Aᵀ *ᵥ y) i = a i
  linear_combination hi

private noncomputable def higherOrderCoefficientRecursion (x s : n → ℝ) (γ : ℝ)
    (solve : (n → ℝ) → HigherOrderLPDirection m n)
    (j : ℕ) (prior : ∀ k, k < j → HigherOrderLPDirection m n) : HigherOrderLPDirection m n :=
  solve fun i ↦
    if j = 1 then γ * ((x ⬝ᵥ s) / Fintype.card n) - x i * s i
    else -∑ k ∈ (Finset.Ico 1 j).attach,
      (prior k (Finset.mem_Ico.mp k.property).2).x i *
        (prior (j - k) (by have h := Finset.mem_Ico.mp k.property; omega)).s i

/-- Compute successive predictor coefficients using the same solver for each
right-hand side of the complementarity recurrence. -/
noncomputable def higherOrderCoefficientsFromSolver (x s : n → ℝ) (γ : ℝ)
    (solve : (n → ℝ) → HigherOrderLPDirection m n) (j : ℕ) : HigherOrderLPDirection m n :=
  Nat.strongRecOn j (higherOrderCoefficientRecursion x s γ solve)

/-- A solver valid for each complementarity right-hand side yields the
coefficient recurrence of Algorithm 10.1 at every order. -/
theorem higherOrderCoefficientsFromSolver_spec (P : LinearProgram m n) {x s : n → ℝ}
    (solve : (n → ℝ) → HigherOrderLPDirection m n)
    (hsolve : ∀ a, P.A *ᵥ (solve a).x = 0 ∧ P.Aᵀ *ᵥ (solve a).y + (solve a).s = 0 ∧
      ∀ i, s i * (solve a).x i + x i * (solve a).s i = a i)
    (r : ℕ) (γ : ℝ) : higherOrderCoefficients P x s r γ
      (higherOrderCoefficientsFromSolver x s γ solve) := by
  let d := higherOrderCoefficientsFromSolver x s γ solve
  intro j _
  have hstep : d j = higherOrderCoefficientRecursion x s γ solve j (fun k _ ↦ d k) :=
    Nat.strongRecOn_eq (higherOrderCoefficientRecursion x s γ solve) j
  change P.A *ᵥ (d j).x = 0 ∧ P.Aᵀ *ᵥ (d j).y + (d j).s = 0 ∧
    ∀ i, s i * (d j).x i + x i * (d j).s i =
      if j = 1 then γ * ((x ⬝ᵥ s) / Fintype.card n) - x i * s i
      else -∑ k ∈ Finset.Ico 1 j, (d k).x i * (d (j - k)).s i
  rw [hstep]
  have h := hsolve (fun i ↦
    if j = 1 then γ * ((x ⬝ᵥ s) / Fintype.card n) - x i * s i
    else -∑ k ∈ (Finset.Ico 1 j).attach, (d k).x i * (d (j - k)).s i)
  refine ⟨h.1, h.2.1, fun i ↦ ?_⟩
  dsimp only [higherOrderCoefficientRecursion]
  rw [h.2.2 i, Finset.sum_attach (Finset.Ico 1 j) (fun k ↦ (d k).x i * (d (j - k)).s i)]

/-- The recursive convolution defines a coefficient sequence of every
requested order when the common block is invertible. -/
theorem higherOrderCoefficients_exists (P : LinearProgram m n) {x s : n → ℝ}
    (hA : LinearIndependent ℝ P.A) (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (r : ℕ) (γ : ℝ) : ∃ d, higherOrderCoefficients P x s r γ d := by
  classical
  let solve (a : n → ℝ) := Classical.choose (higherOrderCoefficient_exists P hA hx hs a)
  have hsolve (a : n → ℝ) := Classical.choose_spec (higherOrderCoefficient_exists P hA hx hs a)
  exact ⟨_, higherOrderCoefficientsFromSolver_spec P solve hsolve r γ⟩

/-- Starting in the wide neighborhood with independent rows, the algorithm
always admits a next strictly feasible iterate. -/
theorem algorithm_10_1_step_exists_of_linearIndependent [Nonempty n] {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {q : HigherOrderLPDirection m n} {η γ ε : ℝ}
    (hη : 0 < η) (hγ : γ < 1) (hε : 0 < ε) (hstart : higherOrderWideNeighborhood P η q)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ q', higherOrderWideNeighborhood P η q' ∧ algorithm_10_1 P r η γ ε q q' :=
  algorithm_10_1_step_exists hη hγ hε hstart hr
    (higherOrderCoefficients_exists P hA (P.mem_primalInterior.mp hstart.1).2
      (P.mem_dualInterior.mp hstart.2.1).2 r γ)

end Ye
