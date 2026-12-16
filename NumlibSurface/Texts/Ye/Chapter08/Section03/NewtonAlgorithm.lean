/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section03.NewtonReduction
import Mathlib.Topology.Instances.Matrix
import Numlib.Optimization.Complexity.Telescoping

/-!
# Ye, Section 8.3.2: The safeguarded common-step algorithm

Algorithm 8.3 of [ye1997interior] searches along the common Newton ray.
Orthogonality makes the complementarity gap affine in the step length
and bounds the positive definite part of the ray when $\gamma<1$.
The potential has a strictly feasible minimizer on that ray whenever
no trial is already below a positive tolerance.

## Main definitions

* `Ye.semidefiniteNewtonRayParameters` is the common positive definite ray.
* Algorithm 8.3, `Ye.algorithm_8_3`, gives the safeguarded iteration.

## Main results

* `Ye.semidefiniteNewtonSystem_step_gap` gives the exact unscaled gap slope.
* `Ye.semidefiniteNewtonRay_attainment_or_tolerance` proves the alternatives
  that justify the guarded search.
* Theorem 8.18, `Ye.theorem_8_18`, gives the central-start bound.
* `Ye.theorem_8_18_of_strict_start` gives the bound with initial barrier
  excess at an arbitrary strictly feasible start.

## Deviations from the source

* **Algorithm 8.3 and Theorem 8.18** (correction). The printed proof assumes that the exact
  line search attains its minimum, which it does not establish; the algorithm may stop at a
  strictly feasible trial below tolerance. No counterexample to the printed bound is known. See
  `Ye.theorem_8_18`.
* **Theorem 8.18** (typo). The source refers to Algorithm 8.9; the algorithm is Algorithm 8.3.
  See `Ye.theorem_8_18`.
* **Theorem 8.18** (reading). The scaled Gram matrices are assumed invertible. See
  `Ye.theorem_8_18`.
* **Theorem 8.18** (generalization). A bound with the initial barrier excess holds at every
  strictly feasible start. See `Ye.theorem_8_18_of_strict_start`.
-/

open Matrix Set
open scoped Matrix MatrixOrder

namespace Ye

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem commonNewton_trace_congruence {U B : Matrix n n ℝ}
    (hUB : U * B = 1) (hBU : B * U = 1) (X S : Matrix n n ℝ) :
    ((U * S * U) * (B * X * B)).trace = (S * X).trace := by
  have hprod : (U * S * U) * (B * X * B) = U * (S * X) * B := by
    calc
      _ = U * S * (U * B) * X * B := by noncomm_ring
      _ = _ := by rw [hUB, Matrix.mul_one, Matrix.mul_assoc U S X]
  rw [hprod, trace_mul_cycle, hBU, Matrix.one_mul]

omit [DecidableEq m] in
/-- The common step along an original Newton direction has affine trace gap
$(1+t(\gamma-1))(S\bullet X)$, including before imposing step feasibility. -/
theorem semidefiniteNewtonSystem_step_gap [Nonempty n] {P : SemidefiniteProgram m n}
    {X S : Matrix n n ℝ} (hX : X.PosDef) (hS : S.PosDef)
    {γ : ℝ} {d : SemidefiniteNewtonDirection m n}
    (hd : semidefiniteNewtonSystem P X S γ d) (t : ℝ) :
    ((S + t • d.slack) * (X + t • d.primal)).trace =
      (1 + t * (γ - 1)) * (S * X).trace := by
  let D := semidefiniteScaling X S
  let U := CFC.sqrt D
  let B := U⁻¹
  let W := semidefiniteBalancedFactor X S
  let e := semidefiniteNewtonDirectionScale D d
  have hD : D.PosDef := (semidefiniteScaling_posDef_and_congruence hX hS).1
  have hU₂ : U * U = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hUu : IsUnit U := isUnit_mul_self_iff.mp (hU₂.symm ▸ hD.isUnit)
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hUu
  have hBU : B * U = 1 := Matrix.nonsing_inv_mul U hUd
  have hUB : U * B = 1 := Matrix.mul_nonsing_inv U hUd
  obtain ⟨hW, hBalX, _⟩ := semidefiniteBalancedFactor_properties hX hS
  have hUX : B * X * B = W := hBalX
  have hUS : U * S * U = W := rfl
  have he : semidefiniteScaledNewtonSystem P X S γ e :=
    (semidefiniteNewtonSystem_scale_iff P hX hS γ d).mp hd
  have hPX : B * (X + t • d.primal) * B = W + t • e.primal := by
    have h : B * d.primal * B = e.primal := rfl
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hUX, h]
  have hPS : U * (S + t • d.slack) * U = W + t • e.slack := by
    have h : U * d.slack * U = e.slack := rfl
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hUS, h]
  have hg := semidefiniteScaledNewtonSystem_step_gap hX hS he t
  have hsym : (W + t • e.slack)ᵀ = W + t • e.slack :=
    (hW.isHermitian.isSymm.add (he.2.1.isSymm.smul t)).eq
  have hgap0 : matrixInner S X = (S * X).trace := by
    rw [matrixInner, hS.isHermitian.isSymm.eq]
  rw [← commonNewton_trace_congruence hUB hBU, hPX, hPS]
  change ((W + t • e.slack)ᵀ * (W + t • e.primal)).trace =
    (1 + t * (γ - 1)) * matrixInner S X at hg
  rwa [hsym, hgap0] at hg

/-- The common-step search in Algorithm 8.3 uses nonnegative parameters
for which both updated matrices remain positive definite. -/
def semidefiniteNewtonRayParameters (X S : Matrix n n ℝ) (d : SemidefiniteNewtonDirection m n) :
    Set ℝ :=
  {t | 0 ≤ t ∧ (X + t • d.primal).PosDef ∧ (S + t • d.slack).PosDef}

/-- The primal-dual potential along the common Newton ray. -/
noncomputable def semidefiniteNewtonRayPotential (X S : Matrix n n ℝ)
    (d : SemidefiniteNewtonDirection m n) (ρ t : ℝ) : ℝ :=
  semidefinitePrimalDualPotential (X + t • d.primal) (S + t • d.slack) ρ

omit [DecidableEq m] in
/-- The common Newton ray either yields a strictly feasible matrix pair
below positive tolerance, or the primal-dual potential attains its minimum
over all its nonnegative positive definite steps. Here $\gamma<1$ gives
the strictly negative gap slope. -/
theorem semidefiniteNewtonRay_attainment_or_tolerance [Nonempty n]
    {P : SemidefiniteProgram m n} {X S : Matrix n n ℝ}
    (hX : X.PosDef) (hS : S.PosDef) {γ : ℝ} (hγ : γ < 1)
    {d : SemidefiniteNewtonDirection m n} (hd : semidefiniteNewtonSystem P X S γ d)
    {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) :
    let T := semidefiniteNewtonRayParameters X S d
    (∃ t ∈ T, ((S + t • d.slack) * (X + t • d.primal)).trace < ε) ∨
      ∃ t ∈ T, IsMinOn (semidefiniteNewtonRayPotential X S d ρ) T t := by
  let Y (t : ℝ) := X + t • d.primal
  let Z (t : ℝ) := S + t • d.slack
  let g (t : ℝ) := (Z t * Y t).trace
  let det (t : ℝ) := (Y t * Z t).det
  let f := semidefiniteNewtonRayPotential X S d ρ
  let T := semidefiniteNewtonRayParameters X S d
  let B : ℝ := 1 / (1 - γ)
  let N : ℝ := Fintype.card n
  change (∃ t ∈ T, g t < ε) ∨ ∃ t ∈ T, IsMinOn f T t
  by_cases hsmall : ∃ t ∈ T, g t < ε
  · exact Or.inl hsmall
  refine Or.inr ?_
  have hgap (t : ℝ) (ht : t ∈ T) : ε ≤ g t :=
    le_of_not_gt fun h => hsmall ⟨t, ht, h⟩
  have hT₀ : 0 ∈ T := by
    change 0 ≤ (0 : ℝ) ∧ (Y 0).PosDef ∧ (Z 0).PosDef
    simpa only [Y, Z, zero_smul, add_zero] using And.intro (le_refl (0 : ℝ)) (And.intro hX hS)
  have hBase : 0 < (S * X).trace := hS.posSemidef.trace_mul_pos_of_posDef hS.isUnit.ne_zero hX
  have hupper (t : ℝ) (ht : t ∈ T) : t ≤ B := by
    have h := hε.trans_le (hgap t ht)
    change 0 < ((S + t • d.slack) * (X + t • d.primal)).trace at h
    rw [semidefiniteNewtonSystem_step_gap hX hS hd] at h
    have hp := pos_of_mul_pos_left h hBase.le
    change t ≤ 1 / (1 - γ)
    apply (le_div_iff₀ (sub_pos.mpr hγ)).mpr
    linarith only [hp]
  let K := (((Icc (0 : ℝ) B ∩ {t | (Y t).PosSemidef}) ∩ {t | (Z t).PosSemidef}) ∩
    {t | ε ≤ g t})
  have hsub (t : ℝ) (ht : t ∈ T) : t ∈ K :=
    ⟨⟨⟨⟨ht.1, hupper t ht⟩, ht.2.1.posSemidef⟩, ht.2.2.posSemidef⟩, hgap t ht⟩
  have hY : Continuous Y := continuous_const.add (continuous_id.smul continuous_const)
  have hZ : Continuous Z := continuous_const.add (continuous_id.smul continuous_const)
  have hg : Continuous g := (hZ.matrix_mul hY).matrix_trace
  have hdet : Continuous det := (hY.matrix_mul hZ).matrix_det
  have hYclosed : IsClosed {t : ℝ | (Y t).PosSemidef} := Matrix.posSemidef_is_closed.preimage hY
  have hZclosed : IsClosed {t : ℝ | (Z t).PosSemidef} := Matrix.posSemidef_is_closed.preimage hZ
  have hclosed : IsClosed K :=
    ((isClosed_Icc.inter hYclosed).inter hZclosed).inter (isClosed_le continuous_const hg)
  have hcompact : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed fun t ht => ht.1.1.1
  let J (t : ℝ) := det t * Real.exp (-((N + ρ) * Real.log (max ε (g t))))
  have hLog : Continuous (fun t => Real.log (max ε (g t))) :=
    (continuous_const.max hg).log fun t => (hε.trans_le (le_max_left _ _)).ne'
  have hJcont : Continuous J :=
    hdet.mul (Real.continuous_exp.comp (continuous_const.mul hLog).neg)
  obtain ⟨t, ht, hmax⟩ := hcompact.exists_isMaxOn ⟨0, hsub 0 hT₀⟩ hJcont.continuousOn
  have hdetpos (a : ℝ) (ha : a ∈ T) : 0 < det a := by
    change 0 < (Y a * Z a).det
    rw [Matrix.det_mul]
    exact mul_pos ha.2.1.det_pos ha.2.2.det_pos
  have hJ₀ : 0 < J 0 := mul_pos (hdetpos 0 hT₀) (Real.exp_pos _)
  have hJt : 0 < J t := hJ₀.trans_le (isMaxOn_iff.mp hmax 0 (hsub 0 hT₀))
  have hdt : 0 < det t := pos_of_mul_pos_left hJt (Real.exp_pos _).le
  have hYdet : (Y t).det ≠ 0 := by
    intro h
    apply hdt.ne'
    change (Y t * Z t).det = 0
    rw [Matrix.det_mul, h, zero_mul]
  have hZdet : (Z t).det ≠ 0 := by
    intro h
    apply hdt.ne'
    change (Y t * Z t).det = 0
    rw [Matrix.det_mul, h, mul_zero]
  have htT : t ∈ T :=
    ⟨ht.1.1.1.1, ht.1.1.2.posDef_iff_det_ne_zero.mpr hYdet, ht.1.2.posDef_iff_det_ne_zero.mpr hZdet⟩
  have hJ_eq (a : ℝ) (ha : a ∈ T) : J a = Real.exp (-(f a)) := by
    change det a * Real.exp (-((N + ρ) * Real.log (max ε (g a)))) =
      Real.exp (-((N + ρ) * Real.log (g a) - Real.log (det a)))
    rw [max_eq_right (hgap a ha), neg_sub, Real.exp_sub, Real.exp_log (hdetpos a ha),
      Real.exp_neg, div_eq_mul_inv]
  refine ⟨t, htT, isMinOn_iff.mpr fun a ha => ?_⟩
  have h := isMaxOn_iff.mp hmax a (hsub a ha)
  rw [hJ_eq a ha, hJ_eq t htT, Real.exp_le_exp, neg_le_neg_iff] at h
  exact h



/-- **Algorithm 8.3** of [ye1997interior]. The step uses the common
positive-definite Newton ray and an exact potential minimizer along that ray.
A strictly feasible ray point below tolerance may terminate the search early,
and a terminal state stays fixed.

The source minimizes over the whole ray. The early exit makes the step well defined when the
infimum of the potential on the ray is not attained; see `Ye.theorem_8_18`. -/
noncomputable def algorithm_8_3 (P : SemidefiniteProgram m n) (ε : ℝ)
    (X : Matrix n n ℝ) (ys : (m → ℝ) × Matrix n n ℝ)
    (Y : Matrix n n ℝ) (u : (m → ℝ) × Matrix n n ℝ) : Prop :=
  let ρ := Real.sqrt (Fintype.card n : ℝ)
  let γ := (Fintype.card n : ℝ) / (Fintype.card n + ρ)
  let d := semidefiniteNewtonDirection P X ys.2 γ
  let T := semidefiniteNewtonRayParameters X ys.2 d
  let g := P.primalObjective X - P.dualObjective ys
  (g < ε ∧ Y = X ∧ u = ys) ∨
    (ε ≤ g ∧ ∃ t ∈ T, Y = X + t • d.primal ∧
      u = (ys.1 + t • d.multiplier, ys.2 + t • d.slack) ∧
        (P.primalObjective Y - P.dualObjective u < ε ∨
          IsMinOn (semidefiniteNewtonRayPotential X ys.2 d ρ) T t))

omit [DecidableEq n] [DecidableEq m] in
private theorem newtonAlgorithm_gap_trace {P : SemidefiniteProgram m n}
    {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior) :
    P.primalObjective X - P.dualObjective ys = (ys.2 * X).trace := by
  have hS : ys.2.PosDef := hy.1
  simpa only [matrixInner, hS.isHermitian.isSymm.eq] using
    (SemidefiniteProgram.dualityGap_eq_matrixInner (P := P)
      ⟨(show X.PosDef from hx.1).posSemidef, hx.2⟩ ⟨hS.posSemidef, hy.2⟩)

/-- The guarded common-step search admits a next iterate at every strictly
feasible pair with invertible scaled Gram matrix. The next pair is strictly
feasible. -/
theorem algorithm_8_3_step_exists [Nonempty n]
    {P : SemidefiniteProgram m n} {ε : ℝ} (hε : 0 < ε)
    {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    (hG : IsUnit (semidefiniteScaledGram P (semidefiniteScaling X ys.2))) :
    ∃ Y u, Y ∈ P.primalInterior ∧ u ∈ P.dualInterior ∧ algorithm_8_3 P ε X ys Y u := by
  let N : ℝ := Fintype.card n
  let ρ := Real.sqrt N
  let γ := N / (N + ρ)
  let d := semidefiniteNewtonDirection P X ys.2 γ
  let T := semidefiniteNewtonRayParameters X ys.2 d
  by_cases hgap : P.primalObjective X - P.dualObjective ys < ε
  · exact ⟨X, ys, hx, hy, Or.inl ⟨hgap, rfl, rfl⟩⟩
  have hn : 0 < N := by
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hn
  have hden : 0 < N + ρ := add_pos hn hρ
  have hγ : γ < 1 := by
    change N / (N + ρ) < 1
    apply (div_lt_iff₀ hden).mpr
    simp only [one_mul]
    linarith only [hρ]
  have hX : X.PosDef := hx.1
  have hS : ys.2.PosDef := hy.1
  have hd : semidefiniteNewtonSystem P X ys.2 γ d :=
    semidefiniteNewtonDirection_solves P hX hS γ hG
  have hchoice : ∃ t ∈ T, ((ys.2 + t • d.slack) * (X + t • d.primal)).trace < ε ∨
      IsMinOn (semidefiniteNewtonRayPotential X ys.2 d ρ) T t := by
    rcases semidefiniteNewtonRay_attainment_or_tolerance hX hS hγ hd hε ρ with
      ⟨t, ht, he⟩ | ⟨t, ht, hm⟩
    · exact ⟨t, ht, Or.inl he⟩
    · exact ⟨t, ht, Or.inr hm⟩
  obtain ⟨t, ht, hs⟩ := hchoice
  let Y := X + t • d.primal
  let u := (ys.1 + t • d.multiplier, ys.2 + t • d.slack)
  obtain ⟨_, _, hyeq, hueq⟩ := semidefiniteNewtonSystem_affine_step hx hy hd t
  have hY : Y ∈ P.primalInterior := ⟨ht.2.1, hyeq⟩
  have hu : u ∈ P.dualInterior := ⟨ht.2.2, hueq⟩
  refine ⟨Y, u, hY, hu, Or.inr ⟨le_of_not_gt hgap, t, ht, rfl, rfl, ?_⟩⟩
  rw [newtonAlgorithm_gap_trace hY hu]
  exact hs

/-- Before either endpoint meets tolerance, the common-step minimization
in Algorithm 8.3 decreases the potential by at least $1/6$. -/
theorem algorithm_8_3_decreases [Nonempty n] {P : SemidefiniteProgram m n} {ε : ℝ}
    {X Y : Matrix n n ℝ} {ys u : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    (hG : IsUnit (semidefiniteScaledGram P (semidefiniteScaling X ys.2)))
    (hgap : ε ≤ P.primalObjective X - P.dualObjective ys)
    (hgap' : ε ≤ P.primalObjective Y - P.dualObjective u)
    (hstep : algorithm_8_3 P ε X ys Y u) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    semidefinitePrimalDualPotential Y u.2 ρ ≤ semidefinitePrimalDualPotential X ys.2 ρ - 1 / 6 := by
  let ρ := Real.sqrt (Fintype.card n : ℝ)
  let γ := (Fintype.card n : ℝ) / (Fintype.card n + ρ)
  let d := semidefiniteNewtonDirection P X ys.2 γ
  let θ := semidefiniteNewtonStepSize X ys.2 ρ (1 / 3)
  rcases hstep with ⟨he, _, _⟩ | ⟨_, t, _, hY, hu, hs | hm⟩
  · exact (he.not_ge hgap).elim
  · exact (hs.not_ge hgap').elim
  · obtain ⟨hθ, hXθ, hSθ, hdec⟩ := semidefiniteNewtonStep_decreases P hx hy hG
    have hmem : θ ∈ semidefiniteNewtonRayParameters X ys.2 d := ⟨hθ.le, hXθ.1, hSθ.1⟩
    have he := isMinOn_iff.mp hm θ hmem
    change semidefinitePrimalDualPotential Y u.2 ρ ≤ _
    rw [hY, hu]
    exact he.trans hdec



/-- **Theorem 8.18** of [ye1997interior], with an arbitrary strictly feasible
start. The common-step algorithm has a strictly feasible run and reaches the
tolerance within
$1+\lceil 6(\sqrt n\log(g_0/\epsilon)+B_0)\rceil_+$ steps, where $g_0$ is the
initial gap and $B_0$ is the initial log-det barrier excess.

**Generalization.** The source assumes a central start throughout §8.3. At a central start
$B_0=0$, which gives `Ye.theorem_8_18`. -/
theorem theorem_8_18_of_strict_start [Nonempty n] (P : SemidefiniteProgram m n)
    {ε : ℝ} (hε : 0 < ε) {X₀ : Matrix n n ℝ} {ys₀ : (m → ℝ) × Matrix n n ℝ}
    (hx : X₀ ∈ P.primalInterior) (hy : ys₀ ∈ P.dualInterior)
    (hG : ∀ X ∈ P.primalInterior, ∀ ys ∈ P.dualInterior,
      IsUnit (semidefiniteScaledGram P (semidefiniteScaling X ys.2))) :
    let N : ℝ := Fintype.card n
    let g₀ := P.primalObjective X₀ - P.dualObjective ys₀
    let B₀ := semidefinitePrimalDualPotential X₀ ys₀.2 0 - N * Real.log N
    ∃ (X : ℕ → Matrix n n ℝ) (ys : ℕ → (m → ℝ) × Matrix n n ℝ) (k : ℕ),
      X 0 = X₀ ∧ ys 0 = ys₀ ∧
      (∀ j, X j ∈ P.primalInterior ∧ ys j ∈ P.dualInterior) ∧
      (∀ j, algorithm_8_3 P ε (X j) (ys j) (X (j + 1)) (ys (j + 1))) ∧
      k ≤ ⌈(Real.sqrt N * Real.log (g₀ / ε) + B₀) / (1 / 6)⌉₊ + 1 ∧
      P.primalObjective (X k) - P.dualObjective (ys k) < ε := by
  classical
  let Z := {q : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ) |
    q.1 ∈ P.primalInterior ∧ q.2 ∈ P.dualInterior}
  have hnext (q : Z) : ∃ r : Z, algorithm_8_3 P ε q.1.1 q.1.2 r.1.1 r.1.2 := by
    obtain ⟨Y, u, hY, hu, hstep⟩ := algorithm_8_3_step_exists hε
      q.2.1 q.2.2 (hG q.1.1 q.2.1 q.1.2 q.2.2)
    exact ⟨⟨(Y, u), hY, hu⟩, hstep⟩
  let F (q : Z) : Z := Classical.choose (hnext q)
  let q₀ : Z := ⟨(X₀, ys₀), hx, hy⟩
  let q (j : ℕ) : Z := F^[j] q₀
  let X (j : ℕ) := (q j).1.1
  let ys (j : ℕ) := (q j).1.2
  have hfeas (j : ℕ) : X j ∈ P.primalInterior ∧ ys j ∈ P.dualInterior := (q j).2
  have hrun (j : ℕ) : algorithm_8_3 P ε (X j) (ys j) (X (j + 1)) (ys (j + 1)) := by
    simpa only [X, ys, q, Function.iterate_succ_apply'] using Classical.choose_spec (hnext (q j))
  let N : ℝ := Fintype.card n
  let ρ := Real.sqrt N
  let δ : ℝ := 1 / 6
  let g (j : ℕ) := P.primalObjective (X j) - P.dualObjective (ys j)
  let pot (j : ℕ) := semidefinitePrimalDualPotential (X j) (ys j).2 ρ
  let B₀ := semidefinitePrimalDualPotential X₀ ys₀.2 0 - N * Real.log N
  let budget := ρ * Real.log ((P.primalObjective X₀ - P.dualObjective ys₀) / ε) + B₀
  let K : ℕ := ⌈budget / δ⌉₊ + 1
  have hδ : 0 < δ := by norm_num [δ]
  have htrace (j : ℕ) : g j = ((ys j).2 * X j).trace :=
    newtonAlgorithm_gap_trace (hfeas j).1 (hfeas j).2
  have hinit : P.primalObjective X₀ - P.dualObjective ys₀ = (ys₀.2 * X₀).trace :=
    newtonAlgorithm_gap_trace hx hy
  have hinitpos : 0 < P.primalObjective X₀ - P.dualObjective ys₀ := by
    rw [hinit]
    have hS : ys₀.2.PosDef := hy.1
    exact hS.posSemidef.trace_mul_pos_of_posDef hS.isUnit.ne_zero hx.1
  have hbudget : pot 0 - (ρ * Real.log ε + N * Real.log N) = budget := by
    change semidefinitePrimalDualPotential X₀ ys₀.2 ρ - (ρ * Real.log ε + N * Real.log N) =
      ρ * Real.log ((P.primalObjective X₀ - P.dualObjective ys₀) / ε) + B₀
    rw [Real.log_div hinitpos.ne' hε.ne', hinit]
    dsimp only [B₀, semidefinitePrimalDualPotential]
    ring
  have hceil : budget / δ ≤ (⌈budget / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hK : budget / δ < (K : ℝ) := by
    apply hceil.trans_lt
    change (↑⌈budget / δ⌉₊ : ℝ) < (↑(⌈budget / δ⌉₊ + 1) : ℝ)
    push_cast
    linarith
  have hhit : ∃ k ≤ K, g k < ε := by
    by_contra! hnone
    have hdec (j : ℕ) (hj : j < K) : δ ≤ pot j - pot (j + 1) := by
      have h := algorithm_8_3_decreases (hfeas j).1 (hfeas j).2
        (hG (X j) (hfeas j).1 (ys j) (hfeas j).2)
        (hnone j hj.le) (hnone (j + 1) (Nat.succ_le_of_lt hj)) (hrun j)
      change pot (j + 1) ≤ pot j - δ at h
      linarith only [h]
    have hcounts : (K : ℝ) * δ ≤ pot 0 - pot K := by
      simpa only [Finset.card_range] using
        (Optimization.card_mul_le_sub_of_decrease (φ := pot) (c := δ) (T := Finset.range K)
          (N := K) (subset_rfl)
          (fun j hj => by linarith only [hdec j hj, hδ])
          (fun j hj => hdec j (Finset.mem_range.mp hj)))
    have hlow : ρ * Real.log (g K) + N * Real.log N ≤ pot K := by
      rw [htrace K]
      exact semidefinitePrimalDualPotential_lower (hfeas K).1.1 (hfeas K).2.1 ρ
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hε (hnone K le_rfl))
      (Real.sqrt_nonneg N)
    change ρ * Real.log ε ≤ ρ * Real.log (g K) at hlog
    have hbudget_lt := (div_lt_iff₀ hδ).mp hK
    linarith only [hcounts, hlow, hlog, hbudget_lt, hbudget]
  obtain ⟨k, hk, hsmall⟩ := hhit
  exact ⟨X, ys, k, rfl, rfl, hfeas, hrun, hk, hsmall⟩

/-- **Theorem 8.18** of [ye1997interior]. Under the standing central-start
assumption and invertibility of the scaled Gram matrices, a strictly feasible
run of Algorithm 8.3 reaches gap below $\epsilon$ within
$1+\lceil 6\sqrt n\log(g_0/\epsilon)\rceil_+$ iterations.

**Correction.** The printed proof assumes that the exact line search of Algorithm 8.3 attains
its minimum, which it does not establish. For example, in the scalar problem with no equality
constraints and $C=S=X=1$, the common Newton ray is $X(t)=1-t/2$, $S(t)=1$, $0\le t<2$, and the
potential is unbounded below at its endpoint. The theorem is stated for the algorithm with a
tolerance exit, `Ye.algorithm_8_3`. No counterexample to the printed bound is known.

**Typo.** The source refers to Algorithm 8.9. The common Newton-ray algorithm
immediately preceding the theorem is Algorithm 8.3.

**Reading.** The scaled Gram matrices are assumed invertible, as the Newton direction requires. -/
theorem theorem_8_18 [Nonempty n] (P : SemidefiniteProgram m n)
    {ε : ℝ} (hε : 0 < ε) {X₀ : Matrix n n ℝ} {ys₀ : (m → ℝ) × Matrix n n ℝ}
    (hx : X₀ ∈ P.primalInterior) (hy : ys₀ ∈ P.dualInterior)
    (hcenter : CFC.sqrt X₀ * ys₀.2 * CFC.sqrt X₀ =
      (matrixInner ys₀.2 X₀ / (Fintype.card n : ℝ)) • 1)
    (hG : ∀ X ∈ P.primalInterior, ∀ ys ∈ P.dualInterior,
      IsUnit (semidefiniteScaledGram P (semidefiniteScaling X ys.2))) :
    let N : ℝ := Fintype.card n
    let g₀ := P.primalObjective X₀ - P.dualObjective ys₀
    ∃ (X : ℕ → Matrix n n ℝ) (ys : ℕ → (m → ℝ) × Matrix n n ℝ) (k : ℕ),
      X 0 = X₀ ∧ ys 0 = ys₀ ∧
      (∀ j, X j ∈ P.primalInterior ∧ ys j ∈ P.dualInterior) ∧
      (∀ j, algorithm_8_3 P ε (X j) (ys j) (X (j + 1)) (ys (j + 1))) ∧
      k ≤ ⌈(Real.sqrt N * Real.log (g₀ / ε)) / (1 / 6)⌉₊ + 1 ∧
      P.primalObjective (X k) - P.dualObjective (ys k) < ε := by
  have hS : ys₀.2.PosDef := hy.1
  have hgap : 0 < matrixInner ys₀.2 X₀ := by
    rw [matrixInner, hS.isHermitian.isSymm.eq]
    exact hS.posSemidef.trace_mul_pos_of_posDef hS.isUnit.ne_zero hx.1
  have hn : 0 < (Fintype.card n : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := n)
  have hbarrier := semidefinitePrimalDualPotential_centered hx.1 (div_pos hgap hn) hcenter
  have h := theorem_8_18_of_strict_start P hε hx hy hG
  dsimp only at h
  rw [hbarrier, sub_self, add_zero] at h
  exact h


end Ye
