/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Numlib.Analysis.Variational.Inequality.Gap.DGapStationarity
import Numlib.Analysis.Variational.Inequality.Gap.DGapResidual
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewton
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability
import Numlib.Optimization.LineSearch.GuardedNewton

/-!
# A D-gap line search using semilinearized variational inequalities
-/

open Filter LineSearch Set Topology

namespace DGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {K : Set E} {F : E → E} {a b ρ p γ : ℝ}
  {x d : ℕ → E} {i η : ℕ → ℕ} {y : E}

/-- The affine approximation used in the semilinearized VI. -/
noncomputable def linearizedField (F : E → E) (x : E) (z : E) : E :=
  F x + fderiv ℝ F x (z - x)

/-- An infinite run of the semilinearized-VI safeguarded D-gap line search.
If the subproblem has a solution, the proposed direction is its displacement.
The negative gradient is used if the subproblem has no solution or the selected
direction fails the safeguard. -/
structure LinearizedLineSearchRun (K : Set E) (F : E → E) (a b ρ p γ : ℝ)
    (x d : ℕ → E) (i : ℕ → ℕ) : Prop where
  nonstationary : ∀ k, gradient (value K LinearMap.id F a b) (x k) ≠ 0
  direction : ∀ k,
    let θ := value K LinearMap.id F a b
    ((¬ ∃ z, IsVariationalInequalitySolution (linearizedField F (x k)) 0 0 K z) ∧
      d k = -gradient θ (x k)) ∨
    (∃ z, IsVariationalInequalitySolution (linearizedField F (x k)) 0 0 K z ∧
      ((satisfiesNewtonDescent θ ρ p (x k) (z - x k) ∧ d k = z - x k) ∨
       (¬ satisfiesNewtonDescent θ ρ p (x k) (z - x k) ∧ d k = -gradient θ (x k))))
  leastIndex : ∀ k,
    let θ := value K LinearMap.id F a b
    IsDiniArmijoIndex θ γ (-fderiv ℝ θ (x k) (d k)) (x k) (d k) (i k)
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

local notation "θ" => value K LinearMap.id F a b

private theorem gradient_zero_of_solution (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (ha : 0 < a) (hab : a < b)
    (hy : IsVariationalInequalitySolution F 0 0 K y) : gradient θ y = 0 := by
  have hI := isSymmetricCoercive_id (E := E)
  have hzero := (value_eq_zero_iff hne hcl hconv hI.isCoercive hI.isSymmetric ha hab F y).mpr hy
  have hmin : IsLocalMin θ y := IsMinOn.isLocalMin (s := univ)
    (fun z _ => hzero.trans_le (value_nonneg hne hcl hconv hI.isCoercive hI.isSymmetric ha hab F z))
    univ_mem
  rw [gradient, hmin.fderiv_eq_zero, map_zero]

omit [FiniteDimensional ℝ E] in
private theorem LinearizedLineSearchRun.direction_cases
    (h : LinearizedLineSearchRun K F a b ρ p γ x d i) (k : ℕ) :
    d k = -gradient θ (x k) ∨
      (IsVariationalInequalitySolution (linearizedField F (x k)) 0 0 K (x k + d k) ∧
        satisfiesNewtonDescent θ ρ p (x k) (d k)) := by
  rcases h.direction k with ⟨_, he⟩ | ⟨z, hz, ⟨hdesc, he⟩ | ⟨_, he⟩⟩
  · exact Or.inl he
  · refine Or.inr ⟨?_, he.symm ▸ hdesc⟩
    rwa [he, add_sub_cancel]
  · exact Or.inl he

private theorem LinearizedLineSearchRun.safeguarded
    (h : LinearizedLineSearchRun K F a b ρ p γ x d i)
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) (ha : 0 < a) (hab : a < b) :
    SafeguardedArmijoRun θ ρ p γ x d i := by
  refine ⟨h.nonstationary, fun k => ?_, h.leastIndex, h.next⟩
  rcases h.direction_cases k with hg | ⟨hs, hd⟩
  · exact Or.inl hg
  · refine Or.inr ⟨?_, hd⟩
    intro hz
    rw [hz, add_zero, isVariationalInequalitySolution_zero_zero_iff] at hs
    have he : linearizedField F (x k) (x k) = F (x k) := by simp [linearizedField]
    rw [he] at hs
    exact h.nonstationary k (gradient_zero_of_solution hne hcl hconv ha hab
      ((isVariationalInequalitySolution_zero_zero_iff (F := F)).mpr hs))

omit [CompleteSpace E] in
private theorem contDiff_value_id (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b) : ContDiff ℝ 1 θ :=
  contDiffOn_univ.mp (contDiffOn_value hne hcl hconv
    isSymmetricCoercive_id.isCoercive isSymmetricCoercive_id.isSymmetric ha (ha.trans hab)
    hF.contDiffOn)

/-- Every accumulation point of a semilinearized D-gap line search is stationary.
On a homogeneous subsequence of accepted semilinearized steps, the subproblem
solution points converge to the limit, which then solves the original VI. -/
theorem LinearizedLineSearchRun.gradient_eq_zero_of_subseq
    (h : LinearizedLineSearchRun K F a b ρ p γ x d i)
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b)
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y)) : gradient θ y = 0 := by
  have hf := contDiff_value_id hne hcl hconv hF ha hab
  have hd := (h.safeguarded hne hcl hconv ha hab).tendsto_direction_of_tendsto_subseq
    hρ hp hγ hf hη hy
  by_cases hFreq : ∃ᶠ k in atTop, d (η k) = -gradient θ (x (η k))
  · have hG : Continuous (gradient θ) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
    have he := tendsto_nhds_unique_of_frequently_eq hd (hG.continuousAt.tendsto.comp hy).neg hFreq
    exact neg_eq_zero.mp he.symm
  · have hVI : ∀ᶠ k in atTop,
        IsVariationalInequalitySolution (linearizedField F (x (η k))) 0 0 K (x (η k) + d (η k)) :=
      (not_frequently.mp hFreq).mono fun k hk => ((h.direction_cases (η k)).resolve_left hk).1
    have hy' := hy.add hd
    rw [add_zero] at hy'
    have hKy : y ∈ K := hcl.mem_of_tendsto hy' (hVI.mono fun k hk => hk.1)
    have hphi : Tendsto (fun k => F (x (η k)) + fderiv ℝ F (x (η k)) (d (η k)))
        atTop (𝓝 (F y)) := by
      have hD := (hF.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp hy
      have hApp : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) := by fun_prop
      have he := hApp.continuousAt.tendsto.comp (hD.prodMk_nhds hd)
      simpa only [Function.comp_apply, map_zero, add_zero] using
        (hF.continuous.continuousAt.tendsto.comp hy).add he
    apply gradient_zero_of_solution hne hcl hconv ha hab
    refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hKy, fun w hw => ?_⟩
    refine ge_of_tendsto (hphi.inner (tendsto_const_nhds.sub hy')) ?_
    filter_upwards [hVI] with k hk
    have hv := (isVariationalInequalitySolution_zero_zero_iff.mp hk).2 w hw
    simpa only [Function.comp_apply, linearizedField, add_sub_cancel_left] using hv

/-- The pair-cone stationarity criterion promotes an accumulation point to a
solution of the original variational inequality. -/
theorem LinearizedLineSearchRun.isSolution_of_subseq
    (h : LinearizedLineSearchRun K F a b ρ p γ x d i)
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b)
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hreg :
      let T := RegularizedGap.pairCone K (F y) (bestApprox K (projectedInput F b y))
        (bestApprox K (projectedInput F a y))
      ∀ v ∈ T, -(fderiv ℝ F y).adjoint v ∈ PointedCone.dual (innerₗ E) T →
        inner ℝ (F y) v = 0) : IsVariationalInequalitySolution F 0 0 K y := by
  have hs := h.gradient_eq_zero_of_subseq hne hcl hconv hF ha hab hρ hp hγ hη hy
  have hcrit := stationarity_criteria hne hcl hconv isSymmetricCoercive_id.isCoercive
    isSymmetricCoercive_id.isSymmetric ha hab (hF.differentiable one_ne_zero y).hasFDerivAt hs
  apply hcrit.1.mpr
  apply hcrit.2.mpr
  rw [point_eq_bestApprox hne hcl hconv ha, point_eq_bestApprox hne hcl hconv (ha.trans hab)]
  exact hreg

/-- An isolated accumulation point of the semilinearized run attracts the full run. -/
theorem LinearizedLineSearchRun.tendsto_of_isolated_subseqLimit
    (h : LinearizedLineSearchRun K F a b ρ p γ x d i)
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b)
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hIso : ∃ r > 0, ∀ z, dist z y < r →
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (x ∘ σ) atTop (𝓝 z)) → z = y) :
    Tendsto x atTop (𝓝 y) :=
  (h.safeguarded hne hcl hconv ha hab).tendsto_of_isolated_subseqLimit hρ hp hγ
    (contDiff_value_id hne hcl hconv hF ha hab) hη hy hIso

/-- A semistable VI solution that is a subsequential limit attracts the entire
semilinearized D-gap run. The decreasing merit has limit zero along every
convergent subsequence, so nearby accumulation points are VI solutions. -/
theorem LinearizedLineSearchRun.tendsto_of_semistable_subseqLimit
    (h : LinearizedLineSearchRun K F a b ρ p γ x d i)
    (hcl : IsClosed K) (hconv : Convex ℝ K) (hF : ContDiff ℝ 1 F)
    (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hst : IsVISemistableSolution K F y) : Tendsto x atTop (𝓝 y) := by
  have hne : K.Nonempty := ⟨y, hst.1.1⟩
  have hf := contDiff_value_id hne hcl hconv hF ha hab
  have hanti := (h.safeguarded hne hcl hconv ha hab).merit_antitone hρ hγ.1.le
  have hI := isSymmetricCoercive_id (E := E)
  have hzero := (value_eq_zero_iff hne hcl hconv hI.isCoercive hI.isSymmetric ha hab F y).mpr hst.1
  have hl : Tendsto (θ ∘ x) atTop (𝓝 0) := by
    have hsub := hf.continuous.continuousAt.tendsto.comp hy
    rw [hzero] at hsub
    refine Metric.tendsto_nhds.mpr fun ε hε => eventually_atTop.mpr ?_
    obtain ⟨k, hk⟩ := (hsub.eventually (gt_mem_nhds hε)).exists
    refine ⟨η k, fun j hj => ?_⟩
    have hn := value_nonneg hne hcl hconv hI.isCoercive hI.isSymmetric ha hab F (x j)
    rw [Real.dist_eq, Function.comp_apply, sub_zero, abs_of_nonneg hn]
    exact (hanti hj).trans_lt hk
  have hsreg := (isVISemistableSolution_iff_isVISemiregularSolution hF.continuous).mp hst
  have hiso := hsreg.eventually_eq_of_isVariationalInequalitySolution
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp hiso
  refine h.tendsto_of_isolated_subseqLimit hne hcl hconv hF ha hab hρ hp hγ hη hy
    ⟨r, hr, fun z hz ⟨σ, hσ, hlim⟩ => hR hz ?_⟩
  have he := tendsto_nhds_unique (hf.continuous.continuousAt.tendsto.comp hlim)
    (hl.comp hσ.tendsto_atTop)
  exact (value_eq_zero_iff hne hcl hconv hI.isCoercive hI.isSymmetric ha hab F z).mp he

end DGap
