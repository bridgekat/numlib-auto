/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section03.Algorithm
import NumlibSurface.Texts.Ye.Chapter04.Section04
import NumlibSurface.Texts.Ye.Chapter04.Section04.SymmetricStep

/-!
# Ye, Section 4.4: Symmetric potential line search

Along the symmetric direction of [ye1997interior] the duality gap decreases
affinely. At a positive gap tolerance, either the strictly feasible ray
reaches tolerance or its primal-dual potential attains a minimum.

## Main definitions

* Algorithm 4.4, `Ye.IsSymmetricPotentialIteration` and `Ye.symmetricPotentialRun`.
  Each step uses the common primal-dual ray.

## Main results

* `Ye.IsSymmetricPotentialIteration.decreases`. An iteration that continues
  reduces the potential by at least $1/6$.
* Theorem 4.13, `Ye.theorem_4_13`. The iteration bound includes the initial
  barrier excess, which vanishes in `Ye.theorem_4_13_centralStart`.

## Deviations from the source

* **Algorithm 4.4** (reading). The line search ranges over strictly feasible trials, and a
  trial with gap at most the tolerance can end it, since the infimum need not be attained.
  See `Ye.IsSymmetricPotentialIteration`.
* **Theorem 4.13** (reading). The bound for an arbitrary start retains the initial barrier
  excess, which vanishes at a central start. See `Ye.theorem_4_13` and
  `Ye.theorem_4_13_centralStart`.
-/

open Matrix Set Bornology Metric
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n] [DecidableEq m] [DecidableEq n]

/-- The primal, multiplier, and slack ray of Algorithm 4.4. The same
nonnegative step multiplies each component of the symmetric Newton direction. -/
noncomputable def symmetricPotentialRay {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (ρ θ : ℝ) : (n → ℝ) × ((m → ℝ) × (n → ℝ)) :=
  let d := symmetricNewtonDirection P.A q.x q.ys.2 (symmetricPotentialTarget q.x q.ys.2 ρ)
  (q.x + θ • d.primal, q.ys.1 + θ • d.multiplier, q.ys.2 + θ • d.slack)

/-- Admissible line-search parameters are those on the nonnegative ray
that give both strict primal and strict dual feasibility. -/
def symmetricPotentialRayDomain {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (ρ : ℝ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ (symmetricPotentialRay q ρ θ).1 ∈ P.primalInterior ∧
    (symmetricPotentialRay q ρ θ).2 ∈ P.dualInterior}

omit [Nonempty n] in
/-- The primal and dual affine equations hold at every point of the
symmetric Newton ray. -/
theorem symmetricPotentialRay_affine {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (q : PrimalDualPotentialState P) (ρ θ : ℝ) :
    let u := symmetricPotentialRay q ρ θ
    P.A *ᵥ u.1 = P.b ∧ P.Aᵀ *ᵥ u.2.1 + u.2.2 = P.c := by
  let d := symmetricNewtonDirection P.A q.x q.ys.2 (symmetricPotentialTarget q.x q.ys.2 ρ)
  have hd : IsSymmetricNewtonDirection P.A q.x q.ys.2
      (symmetricPotentialTarget q.x q.ys.2 ρ) d :=
    symmetricNewtonDirection_spec P.A hA q.primalInterior.2 q.dualInterior.2 _
  have hx := (P.mem_primalInterior.mp q.primalInterior).1
  have hy := (P.mem_dualInterior.mp q.dualInterior).1
  refine ⟨?_, ?_⟩
  · change P.A *ᵥ (q.x + θ • d.primal) = _
    rw [mulVec_add, mulVec_smul, hx, hd.primal, smul_zero, add_zero]
  · change P.Aᵀ *ᵥ (q.ys.1 + θ • d.multiplier) + (q.ys.2 + θ • d.slack) = _
    rw [mulVec_add, mulVec_smul, hd.slack, smul_neg]
    calc
      _ = P.Aᵀ *ᵥ q.ys.1 + q.ys.2 := by abel
      _ = _ := hy

/-- The complementarity gap on the symmetric Newton ray decreases affinely
with slope $-\rho g/(n+\rho)$, where $g$ is the initial gap. -/
theorem symmetricPotentialRay_gap_eq {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (q : PrimalDualPotentialState P) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    let u := symmetricPotentialRay q ρ θ
    u.1 ⬝ᵥ u.2.2 = q.gap - θ * (ρ * q.gap / ((Fintype.card n : ℝ) + ρ)) := by
  let s := q.ys.2
  let d := symmetricNewtonDirection P.A q.x s (symmetricPotentialTarget q.x s ρ)
  have hd : IsSymmetricNewtonDirection P.A q.x s (symmetricPotentialTarget q.x s ρ) d :=
    symmetricNewtonDirection_spec P.A hA q.primalInterior.2 q.dualInterior.2 _
  let N : ℝ := Fintype.card n
  have hβ : 0 < N + ρ := by positivity
  have hcoef : N * symmetricPotentialTarget q.x s ρ - (q.x ⬝ᵥ s) =
      -(ρ * (q.x ⬝ᵥ s) / (N + ρ)) := by
    change N * ((q.x ⬝ᵥ s) / (N + ρ)) - (q.x ⬝ᵥ s) = _
    field_simp [hβ.ne']
    ring
  change (q.x + θ • d.primal) ⬝ᵥ (s + θ • d.slack) = _
  rw [hd.damped_dotProduct, hcoef, q.gap_eq_dotProduct]
  ring

/-- Algorithm 4.4's line search either reaches the positive gap tolerance
on the strictly feasible ray or attains a minimum over that ray. -/
theorem exists_symmetricPotentialRay_gap_le_or_isMinOn {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (q : PrimalDualPotentialState P)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    let u := symmetricPotentialRay q ρ
    let D := symmetricPotentialRayDomain q ρ
    let f := fun t => lpPrimalDualPotential ρ (u t).1 (u t).2.2
    (∃ t ∈ D, (u t).1 ⬝ᵥ (u t).2.2 ≤ ε) ∨ ∃ t ∈ D, IsMinOn f D t := by
  let u := symmetricPotentialRay q ρ
  let D := symmetricPotentialRayDomain q ρ
  let f := fun t => lpPrimalDualPotential ρ (u t).1 (u t).2.2
  let w : ℝ → n → ℝ := fun t i => (u t).1 i * (u t).2.2 i
  let g : ℝ → ℝ := fun t => (u t).1 ⬝ᵥ (u t).2.2
  let N : ℝ := Fintype.card n
  let β := N + ρ
  let κ := ρ * q.gap / β
  have hκ : 0 < κ := div_pos (mul_pos hρ q.gap_pos) (by positivity)
  have hgap (t : ℝ) : g t = q.gap - t * κ := symmetricPotentialRay_gap_eq hA q hρ t
  have hD (t : ℝ) : t ∈ D ↔ 0 ≤ t ∧ (∀ i, 0 < (u t).1 i) ∧ ∀ i, 0 < (u t).2.2 i := by
    obtain ⟨hAx, hAs⟩ := symmetricPotentialRay_affine hA q ρ t
    change (0 ≤ t ∧ (u t).1 ∈ P.primalInterior ∧ (u t).2 ∈ P.dualInterior) ↔ _
    rw [P.mem_primalInterior, P.mem_dualInterior, hAx, hAs]
    exact Iff.intro (fun h => ⟨h.1, h.2.1.2, h.2.2.2⟩) (fun h => ⟨h.1, ⟨rfl, h.2.1⟩, rfl, h.2.2⟩)
  have hzero : 0 ∈ D := by
    refine (hD 0).mpr ⟨le_rfl, ?_, ?_⟩
    · simpa only [u, symmetricPotentialRay, zero_smul, add_zero] using
        (P.mem_primalInterior.mp q.primalInterior).2
    · simpa only [u, symmetricPotentialRay, zero_smul, add_zero] using
        (P.mem_dualInterior.mp q.dualInterior).2
  change (∃ t ∈ D, g t ≤ ε) ∨ ∃ t ∈ D, IsMinOn f D t
  by_cases htol : ∃ t ∈ D, g t ≤ ε
  · exact Or.inl htol
  right
  have hεg (t : ℝ) (ht : t ∈ D) : ε < g t := lt_of_not_ge fun h => htol ⟨t, ht, h⟩
  let γ := f 0
  let K : Set ℝ := {t | 0 ≤ t ∧ (∀ i, 0 ≤ (u t).1 i) ∧ (∀ i, 0 ≤ (u t).2.2 i) ∧
    ε ≤ g t ∧ Real.exp (β * Real.log (max ε (g t)) - γ) ≤ ∏ i, w t i}
  have hfun (t : ℝ) : f t = β * Real.log (g t) - ∑ i, Real.log (w t i) := rfl
  have hprod (t : ℝ) (ht : t ∈ D) :
      Real.log (∏ i, w t i) = ∑ i, Real.log (w t i) := by
    obtain ⟨_, hx, hs⟩ := (hD t).mp ht
    exact Real.log_prod (fun i _ => (mul_pos (hx i) (hs i)).ne')
  have hmem (t : ℝ) : t ∈ K ↔ t ∈ D ∧ f t ≤ γ := by
    constructor
    · rintro ⟨ht, hx, hs, hg, hP⟩
      have hprodpos : 0 < ∏ i, w t i := (Real.exp_pos _).trans_le hP
      have hcoord (i : n) : w t i ≠ 0 := fun hi =>
        hprodpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have hxs (i : n) : 0 < (u t).1 i := lt_of_le_of_ne (hx i) (fun he =>
        hcoord i (by change (u t).1 i * (u t).2.2 i = 0; rw [← he, zero_mul]))
      have hss (i : n) : 0 < (u t).2.2 i := lt_of_le_of_ne (hs i) (fun he =>
        hcoord i (by change (u t).1 i * (u t).2.2 i = 0; rw [← he, mul_zero]))
      have htD : t ∈ D := (hD t).mpr ⟨ht, hxs, hss⟩
      refine ⟨htD, ?_⟩
      rw [max_eq_right hg] at hP
      have hh := (Real.le_log_iff_exp_le hprodpos).mpr hP
      rw [hprod t htD] at hh
      rw [hfun]
      linarith only [hh]
    · rintro ⟨htD, hf⟩
      obtain ⟨ht, hx, hs⟩ := (hD t).mp htD
      have hg := (hεg t htD).le
      refine ⟨ht, fun i => (hx i).le, fun i => (hs i).le, hg, ?_⟩
      rw [max_eq_right hg, ← Real.le_log_iff_exp_le (Finset.prod_pos fun i _ =>
        mul_pos (hx i) (hs i)), hprod t htD]
      rw [hfun] at hf
      linarith only [hf]
  have hxc (i : n) : Continuous (fun t => (u t).1 i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hsc (i : n) : Continuous (fun t => (u t).2.2 i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hwc (i : n) : Continuous (fun t => w t i) := (hxc i).mul (hsc i)
  have hgc : Continuous g := by
    rw [show g = fun t => q.gap - t * κ from funext hgap]
    exact continuous_const.sub (continuous_id.mul continuous_const)
  have hKc : IsClosed K := by
    have hxn : IsClosed {t : ℝ | ∀ i, 0 ≤ (u t).1 i} := by
      simpa only [Set.ofPred_forall] using isClosed_iInter
        (fun i => isClosed_le continuous_const (hxc i))
    have hsn : IsClosed {t : ℝ | ∀ i, 0 ≤ (u t).2.2 i} := by
      simpa only [Set.ofPred_forall] using isClosed_iInter
        (fun i => isClosed_le continuous_const (hsc i))
    have hlog : Continuous (fun t => Real.log (max ε (g t))) :=
      (continuous_const.max hgc).log (fun t => (hε.trans_le (le_max_left ε (g t))).ne')
    have hleft : Continuous (fun t => Real.exp (β * Real.log (max ε (g t)) - γ)) :=
      Real.continuous_exp.comp ((continuous_const.mul hlog).sub continuous_const)
    exact isClosed_Ici.inter (hxn.inter (hsn.inter
      ((isClosed_le continuous_const hgc).inter
        (isClosed_le hleft (continuous_finsetProd _ (fun i _ => hwc i))))))
  have hKb : IsBounded K := by
    refine (isBounded_Icc (0 : ℝ) ((q.gap - ε) / κ)).subset ?_
    rintro t ⟨ht, _, _, hgt, _⟩
    rw [hgap] at hgt
    exact ⟨ht, (le_div_iff₀ hκ).mpr (by linarith only [hgt])⟩
  have hfc : ContinuousOn f K := by
    rw [show f = fun t => β * Real.log (g t) - ∑ i, Real.log (w t i) from funext hfun]
    refine (continuousOn_const.mul (hgc.continuousOn.log ?_)).sub ?_
    · exact fun t ht => (hε.trans (hεg t ((hmem t).mp ht).1)).ne'
    · refine continuousOn_finsetSum _ fun i _ => (hwc i).continuousOn.log ?_
      intro t ht
      obtain ⟨_, hx, hs⟩ := (hD t).mp ((hmem t).mp ht).1
      exact (mul_pos (hx i) (hs i)).ne'
  obtain ⟨t, ht, hmin⟩ := (isCompact_iff_isClosed_bounded.mpr ⟨hKc, hKb⟩).exists_isMinOn
    ⟨0, (hmem 0).mpr ⟨hzero, le_rfl⟩⟩ hfc
  refine ⟨t, ((hmem t).mp ht).1, isMinOn_iff.mpr fun t' ht' => ?_⟩
  by_cases h : f t' ≤ γ
  · exact isMinOn_iff.mp hmin t' ((hmem t').mpr ⟨ht', h⟩)
  · exact (((hmem t).mp ht).2.trans (le_of_not_ge h))

/-- The damped symmetric trial supplies a strictly feasible ray point whose
potential is at least $1/6$ below the current value. -/
theorem exists_symmetricPotentialRay_decrease {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (q : PrimalDualPotentialState P)
    {ρ : ℝ} (hρ : Real.sqrt (Fintype.card n : ℝ) ≤ ρ) :
    ∃ t ∈ symmetricPotentialRayDomain q ρ,
      lpPrimalDualPotential ρ (symmetricPotentialRay q ρ t).1
        (symmetricPotentialRay q ρ t).2.2 ≤ q.potential ρ - 1 / 6 := by
  let s := q.ys.2
  let α : ℝ := 1 / 3
  let t := symmetricPotentialStepSize q.x s ρ α
  let u := symmetricPotentialRay q ρ t
  let M := primalDualAnalyticMinProduct q.x s
  let G := ‖WithLp.toLp 2 (symmetricPotentialScaledGradient q.x s ρ)‖
  have hρ₀ : 0 < ρ := (Real.sqrt_pos.mpr (by positivity)).trans_le hρ
  obtain ⟨hxp, hy, hdec⟩ := symmetricPotentialStep_spec P hA q.primalInterior q.dualInterior hρ₀
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  have ht : 0 ≤ t := by dsimp only [t, symmetricPotentialStepSize, α]; positivity
  refine ⟨t, ⟨ht, hxp, hy⟩, ?_⟩
  have hG : Real.sqrt (3 / 4) ≤ Real.sqrt M * G :=
    lemma_4_12 (fun i => q.x i * s i) (fun i =>
      mul_pos (q.primalInterior.2 i) (q.dualInterior.2 i)) hρ
  have hroot : (3 / 4 : ℝ) ≤ Real.sqrt (3 / 4) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hlin := hroot.trans hG
  change lpPrimalDualPotential ρ u.1 u.2.2 - q.potential ρ ≤
    -α * Real.sqrt M * G + α ^ 2 / (2 * (1 - α)) at hdec
  change lpPrimalDualPotential ρ u.1 u.2.2 ≤ _
  have hlinear : (1 / 4 : ℝ) ≤ α * Real.sqrt M * G := by
    dsimp only [α]
    rw [mul_assoc]
    linarith only [hlin]
  have hrem : α ^ 2 / (2 * (1 - α)) = 1 / 12 := by norm_num [α]
  rw [hrem, neg_mul, neg_mul] at hdec
  linarith only [hdec, hlinear]

/-- **Algorithm 4.4** of [ye1997interior] with a positive gap tolerance. A
finished iterate stays fixed. Before termination the next point comes from
the common strictly feasible ray, and either reaches tolerance or minimizes
the potential over that ray.

**Reading.** Step 2 of the source takes $\bar\alpha=\arg\min_{\alpha\ge0}$ of the potential.
The potential is defined only at strictly feasible trials, so the minimization ranges over
those, and its minimum need not be attained when the infimum is approached at the boundary.
A strictly feasible trial with gap at most the positive tolerance therefore ends the
search. -/
def IsSymmetricPotentialIteration (P : LinearProgram m n) (ρ ε : ℝ)
    (q next : PrimalDualPotentialState P) : Prop :=
  let u := symmetricPotentialRay q ρ
  let D := symmetricPotentialRayDomain q ρ
  let f := fun t => lpPrimalDualPotential ρ (u t).1 (u t).2.2
  (q.gap ≤ ε ∧ next = q) ∨
    (ε < q.gap ∧ ∃ t ∈ D, next.x = (u t).1 ∧ next.ys = (u t).2 ∧
      (next.gap ≤ ε ∨ IsMinOn f D t))

/-- Every strictly feasible state admits a symmetric iteration. -/
theorem exists_symmetricPotentialIteration (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (q : PrimalDualPotentialState P) :
    ∃ next, IsSymmetricPotentialIteration P ρ ε q next := by
  let u := symmetricPotentialRay q ρ
  by_cases htol : q.gap ≤ ε
  · exact ⟨q, Or.inl ⟨htol, rfl⟩⟩
  have hbefore : ε < q.gap := lt_of_not_ge htol
  rcases exists_symmetricPotentialRay_gap_le_or_isMinOn hA q hρ hε with
    ⟨t, ht, htol'⟩ | ⟨t, ht, hmin⟩
  · let next : PrimalDualPotentialState P := ⟨(u t).1, (u t).2, ht.2.1, ht.2.2⟩
    refine ⟨next, Or.inr ⟨hbefore, t, ht, rfl, rfl, Or.inl ?_⟩⟩
    exact next.gap_eq_dotProduct.trans_le htol'
  · let next : PrimalDualPotentialState P := ⟨(u t).1, (u t).2, ht.2.1, ht.2.2⟩
    exact ⟨next, Or.inr ⟨hbefore, t, ht, rfl, rfl, Or.inr hmin⟩⟩

/-- The potential decreases by at least $1/6$ whenever the result of a
symmetric iteration still lies above the gap tolerance. -/
theorem IsSymmetricPotentialIteration.decreases {P : LinearProgram m n}
    {ρ ε : ℝ} {q next : PrimalDualPotentialState P}
    (h : IsSymmetricPotentialIteration P ρ ε q next)
    (hA : LinearIndependent ℝ P.A) (hρ : Real.sqrt (Fintype.card n : ℝ) ≤ ρ)
    (hnext : ε < next.gap) : next.potential ρ ≤ q.potential ρ - 1 / 6 := by
  rcases h with ⟨hdone, rfl⟩ | ⟨_, t, _, hxt, hyst, htol | hmin⟩
  · exact (hnext.not_ge hdone).elim
  · exact (hnext.not_ge htol).elim
  · obtain ⟨θ, hθ, htrial⟩ := exists_symmetricPotentialRay_decrease hA q hρ
    have hbest := isMinOn_iff.mp hmin θ hθ
    rw [← hxt, ← hyst] at hbest
    exact hbest.trans htrial

/-- The symmetric potential run chooses an admissible iteration at each step
as specified in Algorithm 4.4, with tolerance exits. -/
noncomputable def symmetricPotentialRun (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) : ℕ → PrimalDualPotentialState P :=
  fun k => Nat.rec q₀
    (fun _ q => Classical.choose (exists_symmetricPotentialIteration P hA hρ hε q)) k

/-- The symmetric potential run starts from the given feasible state. -/
@[simp] theorem symmetricPotentialRun_zero (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) :
    symmetricPotentialRun P hA hρ hε q₀ 0 = q₀ := rfl

/-- Every successor in the run is an admissible symmetric iteration. -/
theorem symmetricPotentialRun_succ_iteration (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (k : ℕ) :
    IsSymmetricPotentialIteration P ρ ε (symmetricPotentialRun P hA hρ hε q₀ k)
      (symmetricPotentialRun P hA hρ hε q₀ (k + 1)) :=
  Classical.choose_spec (exists_symmetricPotentialIteration P hA hρ hε _)

/-- **Theorem 4.13** of [ye1997interior] with the initial barrier excess
retained. The symmetric run reaches the positive gap tolerance in at most
$\lceil 6(\rho\log(g_0/\epsilon)+E_0)\rceil_+$ iterations, where $\rho\ge\sqrt n$, $g_0$ is the
initial gap and $E_0$ is the analytic potential excess above $n\log n$ of the start.

**Reading.** The source states the bound $O(\sqrt n\log(g_0/\epsilon))$ for any interior
start and $\rho=O(\sqrt n)$. The argument bounds the number of iterations by the initial
potential, so the bound is read with the initial excess $E_0$ retained; $E_0=0$ at a central
start (`Ye.theorem_4_13_centralStart`). -/
theorem theorem_4_13 (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {ρ ε : ℝ} (hρ : Real.sqrt (Fintype.card n : ℝ) ≤ ρ) (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) :
    let hρ₀ : 0 < ρ := (Real.sqrt_pos.mpr (by positivity)).trans_le hρ
    let budget := ρ * Real.log (q₀.gap / ε) + q₀.barrierExcess
    ∃ k ≤ ⌈6 * budget⌉₊, (symmetricPotentialRun P hA hρ₀ hε q₀ k).gap ≤ ε := by
  let N : ℝ := Fintype.card n
  let hρ₀ : 0 < ρ := (Real.sqrt_pos.mpr (by positivity)).trans_le hρ
  let δ : ℝ := 1 / 6
  let q := symmetricPotentialRun P hA hρ₀ hε q₀
  let budget := ρ * Real.log (q₀.gap / ε) + q₀.barrierExcess
  let K : ℕ := ⌈6 * budget⌉₊
  have hδ : 0 < δ := by norm_num [δ]
  have hbudget : q₀.potential ρ = N * Real.log N + ρ * Real.log ε + budget := by
    rw [PrimalDualPotentialState.potential_eq_barrierExcess_add_log_gap]
    dsimp only [budget]
    rw [Real.log_div q₀.gap_pos.ne' hε.ne']
    ring
  have hK : budget ≤ (K : ℝ) * δ := by
    apply (div_le_iff₀ hδ).mp
    have he : budget / δ = 6 * budget := by dsimp only [δ]; ring
    rw [he]
    exact Nat.le_ceil _
  change ∃ k ≤ K, (q k).gap ≤ ε
  by_contra! hnone
  have hdesc (k : ℕ) (hk : k ≤ K) :
      (q k).potential ρ ≤ q₀.potential ρ - (k : ℝ) * δ := by
    induction k with
    | zero => simp [q]
    | succ k ih =>
      have hstep : (q (k + 1)).potential ρ ≤ (q k).potential ρ - δ :=
        (symmetricPotentialRun_succ_iteration P hA hρ₀ hε q₀ k).decreases hA hρ
          (hnone (k + 1) hk)
      have ih' := ih ((Nat.le_succ k).trans hk)
      push_cast
      linarith only [hstep, ih']
  have hlast := (q K).potential_eq_barrierExcess_add_log_gap ρ
  have hbar := (q K).barrierExcess_nonneg
  have hlog := mul_lt_mul_of_pos_left (Real.log_lt_log hε (hnone K le_rfl)) hρ₀
  linarith only [hdesc K le_rfl, hlast, hbar, hlog, hbudget, hK]

/-- At a central start the initial barrier excess vanishes and the
symmetric algorithm needs at most $\lceil 6\rho\log(g_0/\epsilon)\rceil_+$
iterations. This yields the source order with $\rho=\sqrt n$. -/
theorem theorem_4_13_centralStart (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {ρ ε : ℝ} (hρ : Real.sqrt (Fintype.card n : ℝ) ≤ ρ) (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) {μ : ℝ} (hc : IsLPCentralPoint P μ q₀.x q₀.ys) :
    let hρ₀ : 0 < ρ := (Real.sqrt_pos.mpr (by positivity)).trans_le hρ
    ∃ k ≤ ⌈6 * ρ * Real.log (q₀.gap / ε)⌉₊,
      (symmetricPotentialRun P hA hρ₀ hε q₀ k).gap ≤ ε := by
  have h := theorem_4_13 P hA hρ hε q₀
  dsimp only at h
  rw [q₀.barrierExcess_eq_zero_of_isLPCentralPoint hc, add_zero, ← mul_assoc] at h
  exact h

end Ye
