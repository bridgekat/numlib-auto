import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Attainment of the weighted logarithmic potential

The sum of the coordinate logarithms minus a positive linear form attains its maximum on
the positive part of any closed subset of the nonnegative orthant containing a positive point.
The proof uses the product of the functions $u\exp(-u)$ at the weighted coordinates.
-/

open scoped BigOperators

namespace Real

variable {ι : Type*} [Fintype ι]

/-- The **weighted logarithmic potential** is $\sum_i(\log x_i-a_i x_i)$ on positive
vectors $x$. Its values outside the positive orthant follow the convention of `Real.log`. -/
noncomputable def weightedLogPotential (a x : ι → ℝ) : ℝ :=
  ∑ i, (log (x i) - a i * x i)

private noncomputable def dampedProduct (a x : ι → ℝ) : ℝ :=
  ∏ i, ((a i * x i) * exp (-(a i * x i)))

private theorem continuous_dampedProduct (a : ι → ℝ) : Continuous (dampedProduct a) := by
  unfold dampedProduct
  fun_prop

private theorem dampedProduct_eq (a x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    dampedProduct a x = (∏ i, a i) * exp (weightedLogPotential a x) := by
  rw [dampedProduct, weightedLogPotential, exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sub_eq_add_neg, exp_add, exp_log (hx i), mul_assoc]

private theorem dampedFactor_le_one {u : ℝ} (hu : 0 ≤ u) :
    u * exp (-u) ≤ 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos u)]
  linarith [quadratic_le_exp_of_nonneg hu, sq_nonneg u]

private theorem dampedFactor_le_inv {u : ℝ} (hu : 0 < u) :
    u * exp (-u) ≤ 2 / u := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos u) hu]
  nlinarith only [quadratic_le_exp_of_nonneg hu.le, hu]

private theorem le_dampedFactor_of_le_dampedProduct {a x : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hx : ∀ i, 0 ≤ x i) (i : ι) :
    dampedProduct a x ≤ (a i * x i) * exp (-(a i * x i)) := by
  classical
  let g := fun j ↦ (a j * x j) * exp (-(a j * x j))
  change ∏ j, g j ≤ g i
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← one_mul (g i)]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_one₀
      (fun j _ ↦ mul_nonneg (mul_nonneg (ha j).le (hx j)) (exp_pos _).le)
      (fun j _ ↦ dampedFactor_le_one (mul_nonneg (ha j).le (hx j))))
    (mul_nonneg (mul_nonneg (ha i).le (hx i)) (exp_pos _).le)

/-- For a finite index set, a closed subset $S$ of the nonnegative orthant containing a
strictly positive point, and coefficients $a_i>0$, the weighted logarithmic potential
$\sum_i(\log x_i-a_i x_i)$ attains a maximum on the strictly positive part of $S$. -/
theorem exists_isMaxOn_weightedLogPotential {S : Set (ι → ℝ)} (hclosed : IsClosed S)
    (hS : ∀ x ∈ S, ∀ i, 0 ≤ x i) (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ S) (hx₀pos : ∀ i, 0 < x₀ i) :
    ∃ x ∈ S ∩ {x | ∀ i, 0 < x i},
      IsMaxOn (weightedLogPotential a) (S ∩ {x | ∀ i, 0 < x i}) x := by
  classical
  let c := dampedProduct a x₀
  have hac : 0 < ∏ i, a i := Finset.prod_pos fun i _ ↦ ha i
  have hc : 0 < c := by
    rw [show c = dampedProduct a x₀ from rfl, dampedProduct_eq a x₀ hx₀pos]
    exact mul_pos hac (exp_pos _)
  let T := S ∩ {x | c ≤ dampedProduct a x}
  have hclosedT : IsClosed T := hclosed.inter
    (isClosed_le continuous_const (continuous_dampedProduct a))
  have hTne : T.Nonempty := ⟨x₀, hx₀, show c ≤ dampedProduct a x₀ from le_rfl⟩
  have hposT (x : ι → ℝ) (hx : x ∈ T) (i : ι) : 0 < x i := by
    have hf := hc.trans_le (hx.2.trans (le_dampedFactor_of_le_dampedProduct ha (hS x hx.1) i))
    by_contra! hi
    have he := le_antisymm hi (hS x hx.1 i)
    simp [he] at hf
  let M : ℝ := ∑ i, 2 / (c * a i)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ by positivity [ha i]
  have hbT : Bornology.IsBounded T := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, ?_⟩
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ ?_
    rw [norm_of_nonneg (hS x hx.1 i)]
    have hu := mul_pos (ha i) (hposT x hx i)
    have hle := hx.2.trans ((le_dampedFactor_of_le_dampedProduct ha (hS x hx.1) i).trans
      (dampedFactor_le_inv hu))
    have hb : x i ≤ 2 / (c * a i) := by
      rw [le_div_iff₀ (mul_pos hc (ha i))]
      have := (le_div_iff₀ hu).mp hle
      linarith only [this]
    have hnonneg (j : ι) : 0 ≤ (2 : ℝ) / (c * a j) := by positivity [ha j]
    exact hb.trans (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i))
  obtain ⟨x, hx, hmax⟩ := (Metric.isCompact_of_isClosed_isBounded hclosedT hbT).exists_isMaxOn
    hTne (continuous_dampedProduct a).continuousOn
  refine ⟨x, ⟨hx.1, hposT x hx⟩, fun y hy ↦ ?_⟩
  have hprod : dampedProduct a y ≤ dampedProduct a x := by
    by_cases hcy : c ≤ dampedProduct a y
    · exact hmax ⟨hy.1, hcy⟩
    · exact (le_of_not_ge hcy).trans hx.2
  rw [dampedProduct_eq a y hy.2, dampedProduct_eq a x (hposT x hx)] at hprod
  exact exp_le_exp.mp (le_of_mul_le_mul_left hprod hac)

end Real
