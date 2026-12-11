/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# The logarithmic penalty for linearly constrained variational inequalities

Section 12.7.3 of [facchinei2003finite] combines a quadratic penalty
and a logarithmic term in each strict slack coordinate.
-/

open Set Filter Metric InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter12

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι]

local notation "Y" => EuclideanSpace ℝ ι

/-- The vector of constraint slacks of the linearly constrained VI. -/
def linearSlack (A : E →L[ℝ] Y) (b : Y) (x : E) : Y := b - A x

/-- The feasible region of the linearly constrained VI. -/
def linearVIRegion (A : E →L[ℝ] Y) (b : Y) : Set E :=
  {x | ∀ i, 0 ≤ linearSlack A b x i}

/-- The points with all linear constraint slacks strictly positive. -/
def linearVIStrictRegion (A : E →L[ℝ] Y) (b : Y) : Set E :=
  {x | ∀ i, 0 < linearSlack A b x i}

omit [Fintype ι] in
private theorem continuous_linearSlack_eval (A : E →L[ℝ] Y) (b : Y) (i : ι) :
    Continuous (fun x => linearSlack A b x i) :=
  continuous_const.sub ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp A.continuous)

omit [Fintype ι] in
/-- The feasible region of the linearly constrained problem is closed. -/
theorem isClosed_linearVIRegion (A : E →L[ℝ] Y) (b : Y) : IsClosed (linearVIRegion A b) := by
  have he : linearVIRegion A b = ⋂ i, {x : E | 0 ≤ linearSlack A b x i} := by
    ext x
    simp [linearVIRegion]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_linearSlack_eval A b i)

omit [Fintype ι] in
/-- The set of strictly feasible points is open. -/
theorem isOpen_linearVIStrictRegion [Finite ι] (A : E →L[ℝ] Y) (b : Y) :
    IsOpen (linearVIStrictRegion A b) := by
  have he : linearVIStrictRegion A b = ⋂ i, {x : E | 0 < linearSlack A b x i} := by
    ext x
    simp [linearVIStrictRegion]
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_linearSlack_eval A b i)

omit [Fintype ι] in
/-- Under Slater, strict feasibility is equivalent to belonging to the
interior of the linearly constrained region. -/
theorem linearVIStrictRegion_eq_interior [Finite ι] (A : E →L[ℝ] Y) (b : Y)
    (hne : (linearVIStrictRegion A b).Nonempty) :
    linearVIStrictRegion A b = interior (linearVIRegion A b) := by
  apply Set.Subset.antisymm
  · exact interior_maximal (fun x hx i => (hx i).le) (isOpen_linearVIStrictRegion A b)
  · obtain ⟨a, ha⟩ := hne
    intro x hx i
    have hpos := (interior_subset hx : x ∈ linearVIRegion A b) i
    by_contra hn
    have hz : linearSlack A b x i = 0 := le_antisymm (le_of_not_gt hn) hpos
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let τ := r / (2 * (‖x - a‖ + 1))
    have hτ : 0 < τ := by positivity
    have hd : ‖x + τ • (x - a) - x‖ < r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
      dsimp only [τ]
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith only [hr, norm_nonneg (x - a), mul_nonneg hr.le (norm_nonneg (x - a))]
    have hw : x + τ • (x - a) ∈ linearVIRegion A b := hrsub (by
      rw [mem_ball, dist_eq_norm]
      exact hd)
    have he : linearSlack A b (x + τ • (x - a)) i =
        linearSlack A b x i + τ * (linearSlack A b x i - linearSlack A b a i) := by
      simp only [linearSlack, map_add, map_sub, map_smul, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hf := hw i
    rw [he, hz, zero_sub, mul_neg, zero_add, neg_nonneg] at hf
    exact (mul_pos hτ (ha i)).not_ge hf

/-- The derivative of the scalar penalty, with current slack first and
reference slack second. -/
noncomputable def linearPenaltySlope (t s : ℝ) : ℝ := 2 * t - s - s ^ 2 / t

/-- The quadratic and logarithmic penalty of §12.7.3 of [facchinei2003finite]. -/
noncomputable def linearPenalty (A : E →L[ℝ] Y) (b : Y) (x y : E) : ℝ :=
  ∑ i, ((linearSlack A b x i) ^ 2 - linearSlack A b x i * linearSlack A b y i -
    (linearSlack A b y i) ^ 2 * Real.log (linearSlack A b x i / linearSlack A b y i))

variable [CompleteSpace E]

/-- The slack derivative vector pulled back through the negative adjoint. -/
noncomputable def linearPenaltyGradient (A : E →L[ℝ] Y) (b : Y) (x y : E) : E :=
  -A.adjoint (WithLp.toLp 2
    (fun i => linearPenaltySlope (linearSlack A b x i) (linearSlack A b y i)))

private theorem hasDerivAt_scalarPenalty {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (fun u => u ^ 2 - u * s - s ^ 2 * Real.log (u / s)) (linearPenaltySlope t s) t := by
  have hl := (Real.hasDerivAt_log (div_ne_zero ht.ne' hs.ne')).comp t
    ((hasDerivAt_id t).div_const s)
  have hd := ((hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).mul_const s)).sub (hl.const_mul (s ^ 2))
  convert hd using 1
  · rfl
  · unfold linearPenaltySlope
    field_simp [ht.ne', hs.ne']
    ring

omit [Fintype ι] [CompleteSpace E] in
private theorem hasFDerivAt_slack (A : E →L[ℝ] Y) (b : Y) (i : ι) (x : E) :
    HasFDerivAt (fun y => linearSlack A b y i)
      (-(PiLp.proj 2 (fun _ : ι => ℝ) i).comp A) x := by
  have hd : HasFDerivAt (fun y => (A y) i) ((PiLp.proj 2 (fun _ : ι => ℝ) i).comp A) x :=
    ((PiLp.proj 2 (fun _ : ι => ℝ) i).comp A).hasFDerivAt
  change HasFDerivAt (fun z => b i - (A z) i)
    (-(PiLp.proj 2 (fun _ : ι => ℝ) i).comp A) x
  simpa only [zero_sub] using (hasFDerivAt_const (b i) x).fun_sub hd

/-- The gradient of the linearly constrained penalty in its first
argument is the negative adjoint of the scalar slack slopes. -/
theorem gradient_linearPenalty (A : E →L[ℝ] Y) (b : Y) {x y : E}
    (hx : x ∈ linearVIStrictRegion A b) (hy : y ∈ linearVIStrictRegion A b) :
    gradient (fun z => linearPenalty A b z y) x = linearPenaltyGradient A b x y := by
  let L (i : ι) := -(PiLp.proj 2 (fun _ : ι => ℝ) i).comp A
  have hsum : HasFDerivAt (fun z => linearPenalty A b z y)
      (∑ i, linearPenaltySlope (linearSlack A b x i) (linearSlack A b y i) • L i) x :=
    HasFDerivAt.fun_sum fun i _ => by
      have hc := (hasDerivAt_scalarPenalty (hx i) (hy i)).comp_hasFDerivAt x
        (hasFDerivAt_slack A b i x)
      exact hc
  apply (toDual ℝ E).injective
  ext v
  rw [toDual_gradient, hsum.fderiv, toDual_apply_apply, linearPenaltyGradient, inner_neg_left,
    A.adjoint_inner_left, PiLp.inner_apply, sum_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [L, smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, Real.inner_apply,
    smul_eq_mul]
  ring

/-- The penalty-gradient pairing is the sum of coordinate slack pairings. -/
theorem linearPenaltyGradient_inner (A : E →L[ℝ] Y) (b : Y) (x y a : E) :
    inner ℝ (linearPenaltyGradient A b x y) (x - a) =
      ∑ i, (linearSlack A b x i - linearSlack A b a i) *
        linearPenaltySlope (linearSlack A b x i) (linearSlack A b y i) := by
  rw [linearPenaltyGradient, inner_neg_left, A.adjoint_inner_left, PiLp.inner_apply,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [linearSlack, map_sub, PiLp.sub_apply, Real.inner_apply]
  ring

/-- The equation residual at the next iterate of the linearly constrained method. -/
noncomputable def linearProximalError (A : E →L[ℝ] Y) (b : Y) (F : E → E)
    (c : ℕ → ℝ) (x : ℕ → E) (k : ℕ) : E :=
  c k • F (x (k + 1)) + linearPenaltyGradient A b (x (k + 1)) (x k)

/-- Algorithm 12.7.15 of [facchinei2003finite]. After stopping the
iterates are continued as a constant sequence. -/
def algorithm_12_7_15 (A : E →L[ℝ] Y) (b : Y) (F : E → E) (c ε : ℕ → ℝ) (x : ℕ → E) : Prop :=
  (∀ k, x k ∈ linearVIStrictRegion A b) ∧
    (∀ k, 0 < c k ∧ 0 ≤ ε k ∧ ‖linearProximalError A b F c x k‖ ≤ ε k) ∧
    ∀ k, IsVariationalInequalitySolution F 0 0 (linearVIRegion A b) (x k) → x (k + 1) = x k

end FacchineiPang.Chapter12
