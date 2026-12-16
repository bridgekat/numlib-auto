/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section05.WideNeighborhoodStep

/-!
# Ye, Section 4.5.2: Wide-neighborhood iteration

The adaptive algorithm of [ye1997interior] uses the maximal admissible Newton
prefix in one selected wide neighborhood. A dimension-dependent contraction
controls the gap at every continuing iteration.

## Main definitions

* Algorithm 4.6, `Ye.IsWideNeighborhoodIteration` and `Ye.wideNeighborhoodRun`.

## Main results

* Theorem 4.20, `Ye.theorem_4_20`. Both variants reach tolerance with the
  stated dimension-linear logarithmic bound.

## Deviations from the source

* **Equation (4.28)** (correction). The printed proof drops the minimum with $1$ in
  $\theta_2\ge\min\{1,4\eta\gamma/n\}$, which does not establish the printed coefficient for
  $n=1$; no counterexample is known. The step bound keeps the minimum, and equals the printed
  one for $n\ge2$. See `Ye.wideNeighborhoodUniformStep_eq_of_two_le`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n] [DecidableEq m] [DecidableEq n]

/-- **Algorithm 4.6** of [ye1997interior]. A continuing state uses the
greatest parameter in the tolerance-capped wide-neighborhood domain
`Ye.wideNeighborhoodDomain`. A state at or below tolerance is kept fixed. -/
def IsWideNeighborhoodIteration (P : LinearProgram m n) (kind : WideNeighborhoodVariant)
    (η γ ε : ℝ) (q qNext : PrimalDualPotentialState P) : Prop :=
  (q.gap ≤ ε ∧ qNext = q) ∨
    (ε < q.gap ∧ ∃ θ, IsGreatest (wideNeighborhoodDomain q kind η γ ε) θ ∧
      qNext.x = (pathFollowingRay q (wideNeighborhoodDirection q γ) θ).1 ∧
      qNext.ys = (pathFollowingRay q (wideNeighborhoodDirection q γ) θ).2)

/-- A state in either wide neighborhood admits an iteration whose result
stays in that neighborhood. -/
theorem exists_wideNeighborhoodIteration {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (kind : WideNeighborhoodVariant) {η γ ε : ℝ} (hη : 0 < η) (hη₁ : η < 1)
    (hγ₁ : γ < 1) (hε : 0 < ε) (q : PrimalDualPotentialState P)
    (hq : q ∈ wideNeighborhood P kind η) :
    ∃ next : {v : PrimalDualPotentialState P // v ∈ wideNeighborhood P kind η},
      IsWideNeighborhoodIteration P kind η γ ε q next.1 := by
  by_cases htol : q.gap ≤ ε
  · exact ⟨⟨q, hq⟩, Or.inl ⟨htol, rfl⟩⟩
  have hbefore : ε < q.gap := lt_of_not_ge htol
  obtain ⟨θ, hθ⟩ := wideNeighborhoodDomain_exists_isGreatest q kind hq hγ₁ hbefore
  let u := pathFollowingRay q (wideNeighborhoodDirection q γ) θ
  obtain ⟨hx, hy, _, hres⟩ := wideNeighborhoodDomain_spec hA q kind hη hη₁ hγ₁ hε hθ.1
  let next : PrimalDualPotentialState P := ⟨u.1, u.2, hx, hy⟩
  have hnext : next ∈ wideNeighborhood P kind η :=
    (mem_wideNeighborhood kind next η).2 hres
  exact ⟨⟨next, hnext⟩, Or.inr ⟨hbefore, θ, hθ, rfl, rfl⟩⟩

private noncomputable def wideNeighborhoodCertifiedRun (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (kind : WideNeighborhoodVariant) {η γ ε : ℝ}
    (hη : 0 < η) (hη₁ : η < 1) (hγ₁ : γ < 1) (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (hq₀ : q₀ ∈ wideNeighborhood P kind η) :
    ℕ → {q : PrimalDualPotentialState P // q ∈ wideNeighborhood P kind η} :=
  fun k => Nat.rec ⟨q₀, hq₀⟩
    (fun _ q => Classical.choose (exists_wideNeighborhoodIteration hA kind hη hη₁ hγ₁ hε q.1 q.2)) k

/-- The wide-neighborhood run of Algorithm 4.6, using one selected
neighborhood throughout. -/
noncomputable def wideNeighborhoodRun (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (kind : WideNeighborhoodVariant) {η γ ε : ℝ}
    (hη : 0 < η) (hη₁ : η < 1) (hγ₁ : γ < 1) (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (hq₀ : q₀ ∈ wideNeighborhood P kind η) :
    ℕ → PrimalDualPotentialState P :=
  fun k => (wideNeighborhoodCertifiedRun P hA kind hη hη₁ hγ₁ hε q₀ hq₀ k).1

/-- The wide-neighborhood run starts from the supplied strictly feasible state. -/
@[simp] theorem wideNeighborhoodRun_zero (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (kind : WideNeighborhoodVariant) {η γ ε : ℝ}
    (hη : 0 < η) (hη₁ : η < 1) (hγ₁ : γ < 1) (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (hq₀ : q₀ ∈ wideNeighborhood P kind η) :
    wideNeighborhoodRun P hA kind hη hη₁ hγ₁ hε q₀ hq₀ 0 = q₀ := rfl

/-- Every iterate remains in its selected wide neighborhood. -/
theorem wideNeighborhoodRun_mem (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (kind : WideNeighborhoodVariant) {η γ ε : ℝ}
    (hη : 0 < η) (hη₁ : η < 1) (hγ₁ : γ < 1) (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (hq₀ : q₀ ∈ wideNeighborhood P kind η) (k : ℕ) :
    wideNeighborhoodRun P hA kind hη hη₁ hγ₁ hε q₀ hq₀ k ∈ wideNeighborhood P kind η :=
  (wideNeighborhoodCertifiedRun P hA kind hη hη₁ hγ₁ hε q₀ hq₀ k).2

/-- Every successor obeys the iteration rule of Algorithm 4.6. -/
theorem wideNeighborhoodRun_succ_iteration (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (kind : WideNeighborhoodVariant) {η γ ε : ℝ}
    (hη : 0 < η) (hη₁ : η < 1) (hγ₁ : γ < 1) (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (hq₀ : q₀ ∈ wideNeighborhood P kind η) (k : ℕ) :
    IsWideNeighborhoodIteration P kind η γ ε (wideNeighborhoodRun P hA kind hη hη₁ hγ₁ hε q₀ hq₀ k)
      (wideNeighborhoodRun P hA kind hη hη₁ hγ₁ hε q₀ hq₀ (k + 1)) :=
  let q := wideNeighborhoodCertifiedRun P hA kind hη hη₁ hγ₁ hε q₀ hq₀ k
  Classical.choose_spec (exists_wideNeighborhoodIteration hA kind hη hη₁ hγ₁ hε q.1 q.2)

omit [Fintype m] [Fintype n] [Nonempty n] [DecidableEq m] [DecidableEq n] in
/-- **Equation (4.28)** of [ye1997interior], the dimension-dependent lower bound
$\min\{1,4\eta\gamma/n\}$ for a continuing wide-neighborhood step.

**Correction.** The proof of Theorem 4.20 in the source passes from Lemma 4.19 to
$\theta_2\ge4\eta\gamma/n$, dropping the minimum with $1$, and then states the contraction
(4.28) with the coefficient $4\eta\gamma(1-\gamma)/n$. When $4\eta\gamma>n$, which the parameter
restrictions allow only for $n=1$, the printed proof does not establish that coefficient; no
counterexample is known. The bound here keeps the minimum, and
`Ye.wideNeighborhoodUniformStep_eq_of_two_le` shows that it equals $4\eta\gamma/n$ for
$n\ge2$. -/
noncomputable def wideNeighborhoodUniformStep (N : ℕ) (η γ : ℝ) : ℝ :=
  min 1 (4 * η * γ / (N : ℝ))

/-- The dimension-dependent bound follows from Lemmas 4.14 and 4.15 for
both wide neighborhoods. -/
theorem wideNeighborhoodUniformStep_le_bound {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (q : PrimalDualPotentialState P)
    (kind : WideNeighborhoodVariant) {η γ : ℝ} (hη : 0 < η) (hη₁ : η < 1)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hγ₂ : γ ≤ 2 * (1 - η))
    (hq : q ∈ wideNeighborhood P kind η) :
    let d := wideNeighborhoodDirection q γ
    wideNeighborhoodUniformStep (Fintype.card n) η γ ≤
      wideNeighborhoodStepBound (η * γ * pathFollowingMean q.x q.ys.2)
        (wideNeighborhoodMeasure kind (fun i => d.primal i * d.slack i)) := by
  let s := q.ys.2
  let μ := pathFollowingMean q.x s
  let N : ℝ := Fintype.card n
  let d := wideNeighborhoodDirection q γ
  let W : n → ℝ := fun i => d.primal i * d.slack i
  let R := wideNeighborhoodMeasure kind W
  have hx : ∀ i, 0 < q.x i := (P.mem_primalInterior.mp q.primalInterior).2
  have hs : ∀ i, 0 < s i := (P.mem_dualInterior.mp q.dualInterior).2
  have hμ : 0 < μ := q.pathFollowingMean_pos
  have hN : 0 < N := by positivity
  have hd : IsSymmetricNewtonDirection P.A q.x s (γ * μ) d :=
    symmetricNewtonDirection_spec P.A hA hx hs _
  have hmean : ∑ i, q.x i * s i = N * μ :=
    q.gap_eq_dotProduct.symm.trans q.gap_eq_card_mul_pathFollowingMean
  have hprod (i : n) : (1 - η) * μ ≤ q.x i * s i := by
    have hh := ((wideNeighborhoodMeasure_le_iff kind (mul_nonneg hη.le hμ.le)).mp
      ((mem_wideNeighborhood kind q η).mp hq) i).1
    change -(η * μ) ≤ q.x i * s i - μ at hh
    linarith only [hh]
  have hr := ((lemma_4_15 q.x s (η := η) hx hs hμ hmean).2.2 γ hη hη₁ hγ hγ₁ hγ₂ hprod).1
  have hR : R ≤ N * μ / 4 := (wideNeighborhoodMeasure_le_norm kind W).trans
    ((hd.product_sup_norm_le hx hs).trans (div_le_div_of_nonneg_right hr (by norm_num)))
  change min 1 (4 * η * γ / N) ≤ wideNeighborhoodStepBound (η * γ * μ) R
  by_cases hR₀ : R = 0
  · rw [wideNeighborhoodStepBound, ite_eq_left hR₀]
    exact min_le_left _ _
  have hRpos : 0 < R := lt_of_le_of_ne (wideNeighborhoodMeasure_nonneg kind W) (Ne.symm hR₀)
  rw [wideNeighborhoodStepBound, ite_eq_right hR₀]
  apply min_le_min le_rfl
  apply (le_div_iff₀ hRpos).2
  calc
    _ ≤ (4 * η * γ / N) * (N * μ / 4) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by field_simp [hN.ne']

/-- The uniform form of Equation (4.28). A continuing iteration contracts
the gap by the centering reduction times the clipped predictor fraction. -/
theorem IsWideNeighborhoodIteration.gap_contracts {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {kind : WideNeighborhoodVariant} {η γ ε : ℝ}
    (hη : 0 < η) (hη₁ : η < 1) (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hγ₂ : γ ≤ 2 * (1 - η)) (hε : 0 < ε)
    {q next : PrimalDualPotentialState P} (hq : q ∈ wideNeighborhood P kind η)
    (h : IsWideNeighborhoodIteration P kind η γ ε q next) (hnext : ε < next.gap) :
    next.gap ≤ (1 - wideNeighborhoodUniformStep (Fintype.card n) η γ * (1 - γ)) * q.gap := by
  rcases h with ⟨hstop, rfl⟩ | ⟨hbefore, θ, hθ, hnx, hny⟩
  · exact (hnext.not_ge hstop).elim
  let d := wideNeighborhoodDirection q γ
  let b := wideNeighborhoodStepBound (η * γ * pathFollowingMean q.x q.ys.2)
    (wideNeighborhoodMeasure kind (fun i => d.primal i * d.slack i))
  have hgap : next.gap = (1 - θ * (1 - γ)) * q.gap := by
    rw [next.gap_eq_dotProduct, hnx, hny]
    exact (wideNeighborhoodDomain_spec hA q kind hη hη₁ hγ₁ hε hθ.1).2.2.1
  have hbeforecap : θ < wideNeighborhoodGapCap q γ ε := by
    apply (lt_div_iff₀ (sub_pos.mpr hγ₁)).2
    rw [hgap, ← div_lt_iff₀ q.gap_pos] at hnext
    linarith only [hnext]
  have hmin : min (wideNeighborhoodGapCap q γ ε) b ≤ θ :=
    lemma_4_19 hA q kind hη hγ hγ₁ hbefore hq hθ
  have hb : b ≤ θ := (min_le_iff.mp hmin).resolve_left (not_le.mpr hbeforecap)
  have hu : wideNeighborhoodUniformStep (Fintype.card n) η γ ≤ θ :=
    (wideNeighborhoodUniformStep_le_bound hA q kind hη hη₁ hγ hγ₁ hγ₂ hq).trans hb
  rw [hgap]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hγ₁.le)) 1) q.gap_pos.le

/-- The iteration count with the exact clipped contraction factor of
Equation (4.28). -/
theorem wideNeighborhoodRun_reaches_gap_le (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (kind : WideNeighborhoodVariant) {η γ ε : ℝ}
    (hη : 0 < η) (hη₁ : η < 1) (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hγ₂ : γ ≤ 2 * (1 - η)) (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (hq₀ : q₀ ∈ wideNeighborhood P kind η) :
    let κ := wideNeighborhoodUniformStep (Fintype.card n) η γ * (1 - γ)
    ∃ k ≤ ⌈Real.log (q₀.gap / ε) / κ⌉₊,
      (wideNeighborhoodRun P hA kind hη hη₁ hγ₁ hε q₀ hq₀ k).gap ≤ ε := by
  let κ := wideNeighborhoodUniformStep (Fintype.card n) η γ * (1 - γ)
  let q := wideNeighborhoodRun P hA kind hη hη₁ hγ₁ hε q₀ hq₀
  let K : ℕ := ⌈Real.log (q₀.gap / ε) / κ⌉₊
  have hκ : 0 < κ := by
    refine mul_pos (lt_min zero_lt_one ?_) (sub_pos.mpr hγ₁)
    positivity
  have hK : Real.log (q₀.gap / ε) ≤ (K : ℝ) * κ := (div_le_iff₀ hκ).mp (Nat.le_ceil _)
  change ∃ k ≤ K, (q k).gap ≤ ε
  by_contra! hnone
  have hdesc (k : ℕ) (hk : k ≤ K) :
      Real.log (q k).gap ≤ Real.log q₀.gap - (k : ℝ) * κ := by
    induction k with
    | zero => simp [q]
    | succ k ih =>
      have hstep := (wideNeighborhoodRun_succ_iteration P hA kind hη hη₁ hγ₁ hε q₀ hq₀ k)
        |>.gap_contracts hA hη hη₁ hγ hγ₁ hγ₂ hε
          (wideNeighborhoodRun_mem P hA kind hη hη₁ hγ₁ hε q₀ hq₀ k) (hnone (k + 1) hk)
      have hratio : (q (k + 1)).gap / (q k).gap ≤ 1 - κ :=
        (div_le_iff₀ (q k).gap_pos).2 hstep
      have hlog := Real.log_le_sub_one_of_pos (div_pos (q (k + 1)).gap_pos (q k).gap_pos)
      rw [Real.log_div (q (k + 1)).gap_pos.ne' (q k).gap_pos.ne'] at hlog
      have hprev := ih ((Nat.le_succ k).trans hk)
      push_cast
      linarith only [hprev, hratio, hlog]
  have hlog := Real.log_lt_log hε (hnone K le_rfl)
  rw [Real.log_div q₀.gap_pos.ne' hε.ne'] at hK
  linarith only [hK, hlog, hdesc K le_rfl]

omit [Fintype m] [Fintype n] [Nonempty n] [DecidableEq m] [DecidableEq n] in
/-- For $n\ge2$ and $0\le\eta$, $\gamma\le2(1-\eta)$, the clipping does not change the printed
lower bound: $\min\{1,4\eta\gamma/n\}=4\eta\gamma/n$. -/
theorem wideNeighborhoodUniformStep_eq_of_two_le {N : ℕ} (hN : 2 ≤ N)
    {η γ : ℝ} (hη : 0 ≤ η) (hγ₂ : γ ≤ 2 * (1 - η)) :
    wideNeighborhoodUniformStep N η γ = 4 * η * γ / (N : ℝ) := by
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := by linarith only [hN₂]
  have hprod : η * γ ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hγ₂ hη
    nlinarith only [h, sq_nonneg (η - 1 / 2)]
  exact min_eq_right ((div_le_one hN₀).mpr (by linarith only [hN₂, hprod]))

/-- **Theorem 4.20** of [ye1997interior]. For either wide neighborhood,
Algorithm 4.6 reaches the positive gap tolerance within
$\lceil n\log(g_0/\epsilon)/(2\eta\gamma(1-\gamma))\rceil_+$ iterations.
The constant is uniform in the dimension for fixed admissible
neighborhood and centering parameters. -/
theorem theorem_4_20 (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    (kind : WideNeighborhoodVariant) {η γ ε : ℝ} (hη : 0 < η) (hη₁ : η < 1)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hγ₂ : γ ≤ 2 * (1 - η)) (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (hq₀ : q₀ ∈ wideNeighborhood P kind η) :
    let N : ℝ := Fintype.card n
    ∃ k ≤ ⌈N * Real.log (q₀.gap / ε) / (2 * η * γ * (1 - γ))⌉₊,
      (wideNeighborhoodRun P hA kind hη hη₁ hγ₁ hε q₀ hq₀ k).gap ≤ ε := by
  let N : ℝ := Fintype.card n
  let κ := wideNeighborhoodUniformStep (Fintype.card n) η γ * (1 - γ)
  let L := Real.log (q₀.gap / ε)
  by_cases htol : q₀.gap ≤ ε
  · exact ⟨0, Nat.zero_le _, by rwa [wideNeighborhoodRun_zero]⟩
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hε).2 (le_of_not_ge htol))
  have hN₁ : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hprod : η * γ ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hγ₂ hη.le
    nlinarith only [h, sq_nonneg (η - 1 / 2)]
  have hsmall : 2 * η * γ / N ≤ 1 := (div_le_one hN).mpr (by linarith only [hN₁, hprod])
  have hbig : 2 * η * γ / N ≤ 4 * η * γ / N :=
    div_le_div_of_nonneg_right (by nlinarith only [mul_pos hη hγ]) hN.le
  have hκ : (2 * η * γ * (1 - γ)) / N ≤ κ := by
    have hb : 2 * η * γ / N ≤ wideNeighborhoodUniformStep (Fintype.card n) η γ :=
      le_min hsmall hbig
    calc
      _ = (2 * η * γ / N) * (1 - γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hγ₁.le)
  have hpos : 0 < (2 * η * γ * (1 - γ)) / N :=
    div_pos (mul_pos (by positivity) (sub_pos.mpr hγ₁)) hN
  have hbound : L / κ ≤ N * L / (2 * η * γ * (1 - γ)) := by
    calc
      _ ≤ L / ((2 * η * γ * (1 - γ)) / N) := div_le_div_of_nonneg_left hL hpos hκ
      _ = _ := by rw [div_div_eq_mul_div, mul_comm]
  obtain ⟨k, hk, hdone⟩ := wideNeighborhoodRun_reaches_gap_le P hA kind hη hη₁ hγ hγ₁ hγ₂ hε q₀ hq₀
  exact ⟨k, hk.trans (Nat.ceil_le_ceil hbound), hdone⟩

end Ye
