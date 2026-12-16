/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.FiniteSelectiveCompatibleBinary

/-!
# Ye, Section 5.3.2: A central start from one cap row

Adding the row $w^Tx + t = r$ with a slack $t \ge 0$ to a linear program, for suitable prices $w$,
makes a given positive point exactly central, and keeps an original optimum when the cap radius $r$
is large enough. This gives a central start for the finite selective algorithm in the analysis of
Theorem 5.10 of [ye1997interior].

## Main definitions

* `Ye.lpOneRowCap`: the capped linear program.
* `Ye.lpCentralCapWeights`: the prices that make a given point central.
-/

open Matrix Set WithLp
open scoped Matrix BigOperators

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The extra row caps a linear function of the original primal coordinates
and has a nonnegative unit slack. -/
def lpOneRowCap (P : LinearProgram m n) (w : n → ℝ) (r : ℝ) :
    LinearProgram (m ⊕ Unit) (n ⊕ Unit) :=
  ⟨(fun
    | .inl i, .inl j => P.A i j
    | .inl _, .inr _ => 0
    | .inr _, .inl j => w j
    | .inr _, .inr _ => 1),
    Sum.elim P.b (fun _ ↦ r),
    Sum.elim P.c (fun _ ↦ 0)⟩

omit [Fintype m] in
private theorem lpOneRowCap_mulVec (P : LinearProgram m n) (w : n → ℝ) (r : ℝ)
    (u : n ⊕ Unit → ℝ) :
    (lpOneRowCap P w r).A *ᵥ u =
      Sum.elim (P.A *ᵥ (u ∘ Sum.inl)) (fun _ ↦ w ⬝ᵥ (u ∘ Sum.inl) + u (.inr ())) := by
  funext i
  rcases i with (i | ⟨⟩)
  · simp [lpOneRowCap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [lpOneRowCap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

omit [Fintype n] in
private theorem lpOneRowCap_transpose_mulVec (P : LinearProgram m n) (w : n → ℝ) (r : ℝ)
    (v : m ⊕ Unit → ℝ) :
    (lpOneRowCap P w r).Aᵀ *ᵥ v =
      Sum.elim (P.Aᵀ *ᵥ (v ∘ Sum.inl) + v (.inr ()) • w) (fun _ ↦ v (.inr ())) := by
  funext i
  change (∑ j, (lpOneRowCap P w r).A j i * v j) = _
  rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  rcases i with (i | ⟨⟩)
  · change (∑ j, P.A j i * v (.inl j)) + w i * v (.inr ()) =
      (∑ j, P.A j i * v (.inl j)) + v (.inr ()) * w i
    rw [mul_comm (w i)]
  · change (∑ j : m, 0 * v (.inl j)) + 1 * v (.inr ()) = v (.inr ())
    simp

omit [Fintype m] [Fintype n] in
/-- The cap preserves independence of the original equations. -/
theorem lpOneRowCap_linearIndependent [Finite m] [Finite n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A)
    (w : n → ℝ) (r : ℝ) : LinearIndependent ℝ (lpOneRowCap P w r).A := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  let Q := lpOneRowCap P w r
  have hAI : Function.Injective P.Aᵀ.mulVec := by
    change Function.Injective (fun v : m → ℝ ↦ P.Aᵀ *ᵥ v)
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hA
  have hQ : Function.Injective Q.Aᵀ.mulVec := by
    intro a b hab
    have hcap : a (.inr ()) = b (.inr ()) := by
      rw [lpOneRowCap_transpose_mulVec, lpOneRowCap_transpose_mulVec] at hab
      exact congrFun hab (.inr ())
    have he : P.Aᵀ *ᵥ (a ∘ Sum.inl) = P.Aᵀ *ᵥ (b ∘ Sum.inl) := by
      rw [lpOneRowCap_transpose_mulVec, lpOneRowCap_transpose_mulVec, hcap] at hab
      exact add_right_cancel (funext fun i ↦ congrFun hab (.inl i))
    funext i
    rcases i with (i | ⟨⟩)
    · exact congrFun (hAI he) i
    · exact hcap
  have h := mulVec_injective_iff.mp hQ
  exact h

omit [Fintype m] in
/-- The original primal vector and an explicit slack satisfy the capped
program exactly when they satisfy the original equations and the cap. -/
theorem lpOneRowCap_primalFeasible_iff (P : LinearProgram m n) (w : n → ℝ) (r : ℝ)
    (u : n ⊕ Unit → ℝ) :
    u ∈ (lpOneRowCap P w r).primalFeasible ↔
      u ∘ Sum.inl ∈ P.primalFeasible ∧ 0 ≤ u (.inr ()) ∧
        w ⬝ᵥ (u ∘ Sum.inl) + u (.inr ()) = r := by
  rw [LinearProgram.mem_primalFeasible, LinearProgram.mem_primalFeasible, lpOneRowCap_mulVec]
  constructor
  · rintro ⟨h, hu⟩
    exact ⟨⟨funext fun i ↦ congrFun h (.inl i), fun i ↦ hu (.inl i)⟩,
      hu (.inr ()), congrFun h (.inr ())⟩
  · rintro ⟨⟨h, hu⟩, hs, hc⟩
    constructor
    · funext i
      rcases i with (i | ⟨⟩)
      · exact congrFun h i
      · exact hc
    · rintro (i | ⟨⟩)
      · exact hu i
      · exact hs

omit [Fintype m] in
/-- The cap slack has zero objective coefficient. -/
theorem lpOneRowCap_primalObjective (P : LinearProgram m n) (w : n → ℝ) (r : ℝ)
    (u : n ⊕ Unit → ℝ) :
    (lpOneRowCap P w r).primalObjective u = P.primalObjective (u ∘ Sum.inl) := by
  simp [lpOneRowCap, LinearProgram.primalObjective, dotProduct, Fintype.sum_sum_type]

omit [Fintype m] in
/-- An original optimum satisfying the cap lifts to a capped optimum. -/
theorem lpOneRowCap_lift_optimal (P : LinearProgram m n) (w : n → ℝ) {r : ℝ}
    {x : n → ℝ} (hx : x ∈ P.primalOptimal) (hw : w ⬝ᵥ x ≤ r) :
    Sum.elim x (fun _ : Unit ↦ r - w ⬝ᵥ x) ∈ (lpOneRowCap P w r).primalOptimal := by
  have hsum : w ⬝ᵥ x + (r - w ⬝ᵥ x) = r := by ring
  refine ⟨(lpOneRowCap_primalFeasible_iff _ _ _ _).mpr
    ⟨hx.1, sub_nonneg.mpr hw, hsum⟩, ?_⟩
  intro u hu
  change (lpOneRowCap P w r).primalObjective (Sum.elim x (fun _ : Unit ↦ r - w ⬝ᵥ x)) ≤
    (lpOneRowCap P w r).primalObjective u
  rw [lpOneRowCap_primalObjective, lpOneRowCap_primalObjective]
  exact hx.2 ((lpOneRowCap_primalFeasible_iff _ _ _ _).mp hu).1

omit [Fintype m] in
/-- A retained original optimum ensures every capped optimum also
minimizes the original objective. -/
theorem lpOneRowCap_project_optimal (P : LinearProgram m n) (w : n → ℝ) {r : ℝ}
    {x : n → ℝ} (hx : x ∈ P.primalOptimal) (hw : w ⬝ᵥ x ≤ r)
    {v : n ⊕ Unit → ℝ} (hv : v ∈ (lpOneRowCap P w r).primalOptimal) :
    v ∘ Sum.inl ∈ P.primalOptimal := by
  have he := hv.2 (lpOneRowCap_lift_optimal P w hx hw).1
  change (lpOneRowCap P w r).primalObjective v ≤
    (lpOneRowCap P w r).primalObjective (Sum.elim x (fun _ : Unit ↦ r - w ⬝ᵥ x)) at he
  rw [lpOneRowCap_primalObjective, lpOneRowCap_primalObjective] at he
  exact ⟨((lpOneRowCap_primalFeasible_iff _ _ _ _).mp hv.1).1,
    fun _ hz ↦ he.trans (hx.2 hz)⟩

/-- The cap prices that make a specified positive primal point exactly central. -/
noncomputable def lpCentralCapWeights (P : LinearProgram m n) (x : n → ℝ)
    (μ : ℝ) : n → ℝ :=
  fun i ↦ (x i)⁻¹ - P.c i / μ

omit [Fintype m] in
/-- The central cap measures the sum of coordinates relative to the
starting coordinates, minus the objective scaled by the chosen mean. -/
theorem lpCentralCapWeights_dotProduct (P : LinearProgram m n) (x u : n → ℝ) (μ : ℝ) :
    lpCentralCapWeights P x μ ⬝ᵥ u = (∑ i, u i / x i) - P.primalObjective u / μ := by
  simp only [lpCentralCapWeights, LinearProgram.primalObjective, dotProduct, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_div]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A primal feasible positive vector becomes the strictly feasible
exactly central start of the capped program. -/
noncomputable def lpCentralCapStart (P : LinearProgram m n) {x : n → ℝ}
    (hx : x ∈ P.primalInterior) {μ : ℝ} (hμ : 0 < μ) :
    PrimalDualPotentialState
      (lpOneRowCap P (lpCentralCapWeights P x μ) ((lpCentralCapWeights P x μ) ⬝ᵥ x + 1)) := by
  let w := lpCentralCapWeights P x μ
  let r := w ⬝ᵥ x + 1
  let u := Sum.elim x (fun _ : Unit ↦ (1 : ℝ))
  let y := Sum.elim (0 : m → ℝ) (fun _ : Unit ↦ -μ)
  let s := Sum.elim (fun i ↦ μ / x i) (fun _ : Unit ↦ μ)
  refine ⟨u, (y, s), ?_, ?_⟩
  · rw [LinearProgram.mem_primalInterior]
    constructor
    · rw [lpOneRowCap_mulVec]
      change Sum.elim (P.A *ᵥ x) (fun _ : Unit ↦ r) = Sum.elim P.b fun _ : Unit ↦ r
      rw [hx.1.1]
    · rintro (i | ⟨⟩)
      · exact hx.2 i
      · exact one_pos
  · rw [LinearProgram.mem_dualInterior]
    refine ⟨?_, by rintro (i | ⟨⟩); exacts [div_pos hμ (hx.2 i), hμ]⟩
    rw [lpOneRowCap_transpose_mulVec]
    funext i
    rcases i with (i | ⟨⟩)
    · change (P.Aᵀ *ᵥ (0 : m → ℝ)) i + (-μ) * ((x i)⁻¹ - P.c i / μ) + μ / x i = P.c i
      rw [mulVec_zero, Pi.zero_apply]
      field_simp [hμ.ne', (hx.2 i).ne']
      ring
    · change -μ + μ = 0
      simp

/-- The central start has all coordinate products equal to the chosen mean. -/
theorem lpCentralCapStart_mem_centralNeighborhoodTwo (P : LinearProgram m n)
    {x : n → ℝ} (hx : x ∈ P.primalInterior) {μ : ℝ} (hμ : 0 < μ)
    {η : ℝ} (hη : 0 ≤ η) :
    lpCentralCapStart P hx hμ ∈ centralNeighborhoodTwo
      (lpOneRowCap P (lpCentralCapWeights P x μ)
        ((lpCentralCapWeights P x μ) ⬝ᵥ x + 1)) η := by
  let q := lpCentralCapStart P hx hμ
  have hp (i : n ⊕ Unit) : q.x i * q.ys.2 i = μ := by
    rcases i with (i | ⟨⟩)
    · exact mul_div_cancel₀ _ (hx.2 i).ne'
    · exact one_mul μ
  have hN : (Fintype.card (n ⊕ Unit) : ℝ) ≠ 0 := by positivity
  have hmean : pathFollowingMean q.x q.ys.2 = μ := by
    simp only [pathFollowingMean, dotProduct, hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hN
  have hr : pathFollowingResidual q.x q.ys.2 = 0 := by
    funext i
    simp [pathFollowingResidual, hp, hmean]
  change ‖toLp 2 (pathFollowingResidual q.x q.ys.2)‖ ≤ η * pathFollowingMean q.x q.ys.2
  rw [hr, hmean, WithLp.toLp_zero, norm_zero]
  exact mul_nonneg hη hμ.le

/-- The primal component of a strictly complementary optimum is positive
on every coordinate that can be positive at an optimum. -/
theorem primalOptimal_support_subset_strictlyComplementary {P : LinearProgram m n}
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (h : P.strictlyComplementary x ys) {u : n → ℝ} (hu : u ∈ P.primalOptimal) {j : n}
    (hj : 0 < u j) : 0 < x j := by
  by_contra! hn
  have hp := (P.primalOptimal_eq_face_of_strictlyComplementary h ▸ hu).2 j
  have hs : 0 < ys.2 j := by linarith only [hn, h.2.2.2 j]
  exact hj.ne' (hp hs)

end Ye
