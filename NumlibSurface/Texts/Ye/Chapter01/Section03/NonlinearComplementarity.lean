/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fin.VecNotation
import Numlib.Analysis.Variational.Inequality.Complementarity.Coercivity
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Coercivity
import Numlib.Analysis.Variational.Inequality.Dual
import NumlibSurface.Texts.Ye.Chapter01.Section03.Complementarity

/-!
# Ye, Section 1.3.10: The monotone nonlinear complementarity theorem

Strict feasibility implies solvability for a continuous monotone field on the nonnegative
orthant. The primal solution set is convex, and all maximal complementarity solutions have
the same coordinate supports [ye1997interior].

## Main definitions

* `Ye.ncpPrimalSolutionSet` is the set of primal solution vectors.
* `Ye.IsMaximalNCPSolution` specifies a complementary solution with both supports maximal.

## Main results

* Theorem 1.22(i), `Ye.monotone_ncp_theorem_1_22_i`: strict feasibility implies solvability.
* Theorem 1.22(ii), `Ye.monotone_ncp_theorem_1_22_ii`: the primal solution set is convex.
* Theorem 1.22(iii), `Ye.ncp_maximalSupport_iff` and `Ye.monotone_ncp_theorem_1_22_iii`:
  a nonempty solution set has a maximal solution, and all maximal solutions have identical
  primal and slack supports.
* `Ye.monotone_ncp_feasible_can_lack_solution`: feasibility alone need not imply solvability.

## Deviations from the source

* **Theorem 1.22(ii)** (reading). The solution set is the set of primal vectors. The set of
  solution pairs can be nonconvex even with strict feasibility. See
  `Ye.monotone_ncp_theorem_1_22_ii` and `Ye.monotone_ncp_solution_graph_can_be_nonconvex`.
* **Theorem 1.22(iii)** (reading). The existence of a maximal solution assumes a nonempty
  solution set. See `Ye.monotone_ncp_theorem_1_22_iii`.
-/

open Complementarity Filter Matrix Set
open scoped BigOperators Matrix Topology

namespace Ye

variable {n : Type*} [Fintype n]

/-- **Section 1.3.10** of [ye1997interior]. The primal solution set of the nonlinear
complementarity problem consists of the $x$ for which $(x,f(x))$ is a solution. -/
def ncpPrimalSolutionSet (f : (n → ℝ) → n → ℝ) : Set (n → ℝ) :=
  {x | NonlinearComplementaritySolution f x (f x)}

/-- **Theorem 1.22(iii)** of [ye1997interior]. A maximal nonlinear complementarity solution
is a solution whose primal and slack supports contain the respective supports of all solutions. -/
def IsMaximalNCPSolution (f : (n → ℝ) → n → ℝ) (x s : n → ℝ) : Prop :=
  NonlinearComplementaritySolution f x s ∧
    ∀ z t, NonlinearComplementaritySolution f z t →
      (∀ j, 0 < z j → 0 < x j) ∧ ∀ j, 0 < t j → 0 < s j

private noncomputable abbrev ncpEuclideanEquiv := EuclideanSpace.equiv (𝕜 := ℝ) (ι := n)

private noncomputable def ncpEuclideanField (f : (n → ℝ) → n → ℝ) :
    EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
  fun x ↦ ncpEuclideanEquiv.symm (f (ncpEuclideanEquiv x))

private theorem ncp_orthant_convex : Convex ℝ (nonnegOrthant n) := by
  intro x hx y hy a b ha hb _ i
  change 0 ≤ a * x i + b * y i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private theorem ncp_continuousOn_euclidean {f : (n → ℝ) → n → ℝ}
    (hF : ContinuousOn f {x | 0 ≤ x}) :
    ContinuousOn (ncpEuclideanField f) (nonnegOrthant n) :=
  ncpEuclideanEquiv.symm.continuous.comp_continuousOn
    (hF.comp ncpEuclideanEquiv.continuous.continuousOn (fun _ hx ↦ hx))

private theorem ncp_monotoneOn_euclidean {f : (n → ℝ) → n → ℝ}
    (hM : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (f x - f z) ⬝ᵥ (x - z)) :
    IsMonotoneOperatorOn (ncpEuclideanField f) (nonnegOrthant n) := by
  apply isMonotoneOperatorOn_iff.mpr
  intro x hx z hz
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact hM (ncpEuclideanEquiv x) (ncpEuclideanEquiv z) hx hz

private theorem ncp_equiv_image_solutionSet (f : (n → ℝ) → n → ℝ) :
    ncpEuclideanEquiv '' {x | IsNonlinearSolution (ncpEuclideanField f) x} =
      ncpPrimalSolutionSet f := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hs := isNonlinearSolution_iff.mp hy
    exact ⟨rfl, fun i ↦ (hs i).1, fun i ↦ (hs i).2.1, fun i ↦ (hs i).2.2⟩
  · intro hx
    have h : NonlinearComplementaritySolution f x (f x) := hx
    refine ⟨ncpEuclideanEquiv.symm x, isNonlinearSolution_iff.mpr (fun i ↦ ?_),
      ncpEuclideanEquiv.apply_symm_apply x⟩
    change 0 ≤ x i ∧ 0 ≤ f (ncpEuclideanEquiv (ncpEuclideanEquiv.symm x)) i ∧
      x i * f (ncpEuclideanEquiv (ncpEuclideanEquiv.symm x)) i = 0
    rw [ncpEuclideanEquiv.apply_symm_apply]
    exact ⟨h.2.1 i, h.2.2.1 i, h.2.2.2 i⟩

/-- **Theorem 1.22(i)** of [ye1997interior]. A continuous monotone field $f$ on the
nonnegative orthant with a positive point $u$ such that $f(u)>0$ has a complementarity solution. -/
theorem monotone_ncp_theorem_1_22_i {f : (n → ℝ) → n → ℝ}
    (hF : ContinuousOn f {x | 0 ≤ x})
    (hM : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (f x - f z) ⬝ᵥ (x - z))
    {u : n → ℝ} (hu : ∀ i, 0 < u i) (hFu : ∀ i, 0 < f u i) :
    (ncpPrimalSolutionSet f).Nonempty := by
  classical
  let F := ncpEuclideanField f
  let U := ncpEuclideanEquiv.symm u
  let V := F U
  have hU : U ∈ nonnegOrthant n := fun i ↦ (hu i).le
  have hV (i : n) : 0 < V i := by
    change 0 < f (ncpEuclideanEquiv (ncpEuclideanEquiv.symm u)) i
    rw [ncpEuclideanEquiv.apply_symm_apply]
    exact hFu i
  let C := inner ℝ V U
  have hC : 0 ≤ C := by
    rw [show C = inner ℝ V U from rfl, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dotProduct_nonneg_of_nonneg hU (fun i ↦ (hV i).le)
  let r : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ C / V i
  have hb : Bornology.IsBounded {x ∈ nonnegOrthant n | inner ℝ (F x) (x - U) ≤ 0} := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨‖r‖, ?_⟩
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmono := isMonotoneOperatorOn_iff.mp (ncp_monotoneOn_euclidean hM) hx.1 hU
    change 0 ≤ inner ℝ (F x - V) (x - U) at hmono
    rw [inner_sub_left, sub_nonneg, inner_sub_right] at hmono
    have he : inner ℝ V x = WithLp.ofLp x ⬝ᵥ WithLp.ofLp V := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hdot : WithLp.ofLp x ⬝ᵥ WithLp.ofLp V ≤ C := by
      rw [← he]
      change inner ℝ V x ≤ inner ℝ V U
      linarith only [hmono, hx.2]
    refine InteriorPoint.norm_le_of_coord_abs_le (x := x) (y := r) fun i ↦ ?_
    have hi : x i * V i ≤ C := (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hx.1 j) (hV j).le) (Finset.mem_univ i)).trans hdot
    change |x i| ≤ |C / V i|
    rw [abs_of_nonneg (hx.1 i), abs_of_nonneg (div_nonneg hC (hV i).le)]
    exact (le_div_iff₀ (hV i)).mpr hi
  have hex := compact_nonempty_setOf_isVariationalInequalitySolution_of_isBounded_radial_nonpos
    (K := nonnegOrthant n) (F := F) (u := U) InteriorPoint.isClosed_nonnegOrthant
    ncp_orthant_convex (ncp_continuousOn_euclidean hF) hU hb
  obtain ⟨x, hx⟩ := hex.1
  rw [← ncp_equiv_image_solutionSet f]
  exact ⟨ncpEuclideanEquiv x, x, isVariationalInequalitySolution_iff_isNonlinearSolution.mp hx, rfl⟩

/-- **Theorem 1.22(ii)** of [ye1997interior]. For a continuous monotone field on the
nonnegative orthant, the set of primal solutions of the complementarity problem is convex.

**Reading.** The source does not say whether the solution set consists of the vectors $x$ or of
the pairs $(x, f(x))$. Here it is the set of vectors $x$. The set of pairs can fail to be convex
for a nonlinear field, as `Ye.monotone_ncp_solution_graph_can_be_nonconvex` shows. -/
theorem monotone_ncp_theorem_1_22_ii {f : (n → ℝ) → n → ℝ}
    (hF : ContinuousOn f {x | 0 ≤ x})
    (hM : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (f x - f z) ⬝ᵥ (x - z)) :
    Convex ℝ (ncpPrimalSolutionSet f) := by
  rw [← ncp_equiv_image_solutionSet f]
  have h := convex_setOf_isVariationalInequalitySolution_of_pseudoMonotone
    (F := ncpEuclideanField f) (K := nonnegOrthant n) ncp_orthant_convex
    (ncp_continuousOn_euclidean hF)
    (ncp_monotoneOn_euclidean hM).isPseudoMonotoneOn
  simp only [isVariationalInequalitySolution_iff_isNonlinearSolution] at h
  exact h.linear_image ncpEuclideanEquiv.toLinearMap

private theorem ncpSolution_cross_zero {f : (n → ℝ) → n → ℝ}
    (hM : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (f x - f z) ⬝ᵥ (x - z))
    {x z : n → ℝ} (hx : x ∈ ncpPrimalSolutionSet f) (hz : z ∈ ncpPrimalSolutionSet f) :
    x ⬝ᵥ f z = 0 ∧ z ⬝ᵥ f x = 0 := by
  have hx' : NonlinearComplementaritySolution f x (f x) := hx
  have hz' : NonlinearComplementaritySolution f z (f z) := hz
  have hs (x : n → ℝ) (hx : x ∈ ncpPrimalSolutionSet f) : x ⬝ᵥ f x = 0 := by
    have h : NonlinearComplementaritySolution f x (f x) := hx
    simp only [dotProduct, h.2.2.2, Finset.sum_const_zero]
  have hm := hM x z hx'.2.1 hz'.2.1
  rw [dotProduct_comm, sub_dotProduct, dotProduct_sub, dotProduct_sub, hs x hx, hs z hz] at hm
  have hnn₁ := dotProduct_nonneg_of_nonneg hx'.2.1 hz'.2.2.1
  have hnn₂ := dotProduct_nonneg_of_nonneg hz'.2.1 hx'.2.2.1
  exact ⟨le_antisymm (by linarith only [hm, hnn₂]) hnn₁,
    le_antisymm (by linarith only [hm, hnn₁]) hnn₂⟩

/-- Along a segment of primal solutions of a continuous monotone NCP, every slack coordinate
is concave. In particular, the midpoint slack support contains the supports of both endpoints. -/
theorem ncpSolution_slack_concave {f : (n → ℝ) → n → ℝ}
    (hF : ContinuousOn f {x | 0 ≤ x})
    (hM : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (f x - f z) ⬝ᵥ (x - z))
    {x z : n → ℝ} (hx : x ∈ ncpPrimalSolutionSet f) (hz : z ∈ ncpPrimalSolutionSet f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (i : n) :
    a * f x i + b * f z i ≤ f (a • x + b • z) i := by
  classical
  let u := a • x + b • z
  let d : n → ℝ := Pi.single i 1
  let w : ℝ → n → ℝ := fun ε ↦ u + ε • d
  have hx' : NonlinearComplementaritySolution f x (f x) := hx
  have hz' : NonlinearComplementaritySolution f z (f z) := hz
  have huu : 0 ≤ u := fun j ↦ add_nonneg (mul_nonneg ha (hx'.2.1 j))
    (mul_nonneg hb (hz'.2.1 j))
  have hwp (ε : ℝ) (hε : 0 ≤ ε) : 0 ≤ w ε := by
    intro j
    have hd : 0 ≤ d j := by
      by_cases hj : j = i <;> simp [d, hj]
    exact add_nonneg (huu j) (mul_nonneg hε hd)
  have hgap (p : n → ℝ) (hp : p ∈ ncpPrimalSolutionSet f) : f p ⬝ᵥ p = 0 := by
    have hp' : NonlinearComplementaritySolution f p (f p) := hp
    rw [dotProduct_comm]
    simp only [dotProduct, hp'.2.2.2, Finset.sum_const_zero]
  have ⟨hxz, hzx⟩ := ncpSolution_cross_zero hM hx hz
  have hdprod (v : n → ℝ) : v ⬝ᵥ d = v i := dotProduct_single_one v i
  have htest (ε : ℝ) (hε : 0 < ε) : a * f x i + b * f z i ≤ f (w ε) i := by
    have hxle := hM (w ε) x (hwp ε hε.le) hx'.2.1
    have hzle := hM (w ε) z (hwp ε hε.le) hz'.2.1
    have hxu : f x ⬝ᵥ u = 0 := by
      dsimp only [u]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hgap x hx, dotProduct_comm (f x) z,
        hzx, smul_zero, smul_zero, add_zero]
    have hzu : f z ⬝ᵥ u = 0 := by
      dsimp only [u]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hgap z hz, dotProduct_comm (f z) x,
        hxz, smul_zero, smul_zero, add_zero]
    have hxp : f x ⬝ᵥ (w ε - x) = ε * f x i := by
      rw [dotProduct_sub, hgap x hx]
      dsimp only [w]
      rw [dotProduct_add, dotProduct_smul, hxu, hdprod, zero_add, sub_zero, smul_eq_mul]
    have hzp : f z ⬝ᵥ (w ε - z) = ε * f z i := by
      rw [dotProduct_sub, hgap z hz]
      dsimp only [w]
      rw [dotProduct_add, dotProduct_smul, hzu, hdprod, zero_add, sub_zero, smul_eq_mul]
    rw [sub_dotProduct, hxp] at hxle
    rw [sub_dotProduct, hzp] at hzle
    have hcomb : a • (w ε - x) + b • (w ε - z) = ε • d := calc
      _ = (a + b) • w ε - u := by rw [add_smul, smul_sub, smul_sub]; dsimp only [u]; abel
      _ = _ := by rw [hab, one_smul]; dsimp only [w]; abel
    have he : a * (f (w ε) ⬝ᵥ (w ε - x)) + b * (f (w ε) ⬝ᵥ (w ε - z)) =
        ε * f (w ε) i := by
      change a • (f (w ε) ⬝ᵥ (w ε - x)) + b • (f (w ε) ⬝ᵥ (w ε - z)) =
        ε • f (w ε) i
      rw [← dotProduct_smul, ← dotProduct_smul, ← dotProduct_add, hcomb, dotProduct_smul, hdprod]
    apply le_of_mul_le_mul_left _ hε
    nlinarith only [mul_nonneg ha hxle, mul_nonneg hb hzle, he]
  have hw : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
  have hlim : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    simpa [w] using (hw.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hposEvent : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hwK : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝[{x | 0 ≤ x}] u) :=
    tendsto_inf.mpr ⟨hlim, tendsto_principal.mpr (hposEvent.mono fun t ht ↦ hwp t ht.le)⟩
  have hf := ((continuous_apply i).continuousAt.tendsto.comp
    ((hF u huu).tendsto.comp hwK))
  exact ge_of_tendsto hf (hposEvent.mono htest)

private theorem ncpPositivePrimal_of_mem_support {f : (n → ℝ) → n → ℝ}
    (hM : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (f x - f z) ⬝ᵥ (x - z))
    {x z : n → ℝ} (hx : x ∈ ncpPrimalSolutionSet f) (hz : z ∈ ncpPrimalSolutionSet f)
    {j : n} (hi : j ∈ lcpSupport (x, f x)) (hj : 0 < z j) : 0 < x j := by
  have hx' : NonlinearComplementaritySolution f x (f x) := hx
  have hz' : NonlinearComplementaritySolution f z (f z) := hz
  have hnn (i : n) := mul_nonneg (hz'.2.1 i) (hx'.2.2.1 i)
  have hzxs := (ncpSolution_cross_zero hM hx hz).2
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnn i)).mp
    hzxs j (Finset.mem_univ j)
  have hs0 := (mul_eq_zero.mp he).resolve_left hj.ne'
  simpa [hs0] using (mem_lcpSupport.mp hi)

private theorem ncpPositiveSlack_of_mem_support {f : (n → ℝ) → n → ℝ}
    (hM : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (f x - f z) ⬝ᵥ (x - z))
    {x z : n → ℝ} (hx : x ∈ ncpPrimalSolutionSet f) (hz : z ∈ ncpPrimalSolutionSet f)
    {j : n} (hi : j ∈ lcpSupport (x, f x)) (hj : 0 < f z j) : 0 < f x j := by
  have hx' : NonlinearComplementaritySolution f x (f x) := hx
  have hz' : NonlinearComplementaritySolution f z (f z) := hz
  have hnn (i : n) := mul_nonneg (hx'.2.1 i) (hz'.2.2.1 i)
  have hxzs := (ncpSolution_cross_zero hM hx hz).1
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnn i)).mp
    hxzs j (Finset.mem_univ j)
  have hx0 := (mul_eq_zero.mp he).resolve_right hj.ne'
  simpa [hx0] using (mem_lcpSupport.mp hi)

/-- **Theorem 1.22(iii)** of [ye1997interior], maximality criterion. The support of $x+f(x)$
has maximal cardinality exactly when the primal and slack supports contain the corresponding
supports of every solution. -/
theorem ncp_maximalSupport_iff {f : (n → ℝ) → n → ℝ}
    (hF : ContinuousOn f {x | 0 ≤ x})
    (hM : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (f x - f z) ⬝ᵥ (x - z))
    {x : n → ℝ} (hx : x ∈ ncpPrimalSolutionSet f) :
    IsMaximalNCPSolution f x (f x) ↔
      ∀ z ∈ ncpPrimalSolutionSet f, (lcpSupport (z, f z)).card ≤ (lcpSupport (x, f x)).card := by
  classical
  constructor
  · intro h z hz
    have hz' : NonlinearComplementaritySolution f z (f z) := hz
    have hdom := h.2 _ _ hz'
    apply Finset.card_le_card
    intro i hi
    have hv : 0 < z i + f z i := mem_lcpSupport.mp hi
    rw [mem_lcpSupport]
    by_cases hi' : 0 < z i
    · exact add_pos_of_pos_of_nonneg (hdom.1 i hi') (h.1.2.2.1 i)
    · exact add_pos_of_nonneg_of_pos (h.1.2.1 i)
        (hdom.2 i (by linarith only [le_of_not_gt hi', hv]))
  · intro h
    refine ⟨hx, fun z t hz ↦ ?_⟩
    obtain ⟨rfl, hz₁, hz₂, hz₃⟩ := hz
    have hzs : z ∈ ncpPrimalSolutionSet f := ⟨rfl, hz₁, hz₂, hz₃⟩
    have hx' : NonlinearComplementaritySolution f x (f x) := hx
    let u := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z
    have hu : u ∈ ncpPrimalSolutionSet f := monotone_ncp_theorem_1_22_ii hF hM hx hzs
      (by norm_num) (by norm_num) (by norm_num)
    have hsub (i : n) (hi : i ∈ lcpSupport (x, f x) ∨ i ∈ lcpSupport (z, f z)) :
        i ∈ lcpSupport (u, f u) := by
      have hsl := ncpSolution_slack_concave hF hM hx hzs
        (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) i
      change (1 / 2 : ℝ) * f x i + (1 / 2 : ℝ) * f z i ≤ f u i at hsl
      have hux : u i = (1 / 2 : ℝ) * x i + (1 / 2 : ℝ) * z i := rfl
      rw [mem_lcpSupport]
      change 0 < u i + f u i
      simp only [mem_lcpSupport] at hi
      rcases hi with h1 | h2
      · have hn₁ : 0 ≤ z i := hz₁ i
        have hn₂ : 0 ≤ f z i := hz₂ i
        linarith only [hsl, hux, h1, hn₁, hn₂]
      · have hn₁ : 0 ≤ x i := hx'.2.1 i
        have hn₂ : 0 ≤ f x i := hx'.2.2.1 i
        linarith only [hsl, hux, h2, hn₁, hn₂]
    have hxsub : lcpSupport (x, f x) ⊆ lcpSupport (u, f u) := fun i hi ↦ hsub i (Or.inl hi)
    have hEq := Finset.eq_of_subset_of_card_le hxsub (h u hu)
    have hcontain : lcpSupport (z, f z) ⊆ lcpSupport (x, f x) := by
      intro i hi
      rw [hEq]
      exact hsub i (Or.inr hi)
    exact ⟨fun i hi ↦ ncpPositivePrimal_of_mem_support hM hx hzs
      (hcontain (mem_lcpSupport.mpr (add_pos_of_pos_of_nonneg hi (hz₂ i)))) hi,
      fun i hi ↦ ncpPositiveSlack_of_mem_support hM hx hzs
        (hcontain (mem_lcpSupport.mpr (add_pos_of_nonneg_of_pos (hz₁ i) hi))) hi⟩

/-- **Theorem 1.22(iii)** of [ye1997interior]. A nonempty solution set of a continuous
monotone complementarity problem has a maximal solution. The primal and slack supports are
invariant over all maximal solutions.

**Reading.** The source states the existence of a maximal solution without a hypothesis. The
statement assumes a nonempty solution set, which part (i) supplies under strict feasibility. -/
theorem monotone_ncp_theorem_1_22_iii {f : (n → ℝ) → n → ℝ}
    (hF : ContinuousOn f {x | 0 ≤ x})
    (hM : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (f x - f z) ⬝ᵥ (x - z))
    (hne : (ncpPrimalSolutionSet f).Nonempty) :
    ∃ x : n → ℝ, IsMaximalNCPSolution f x (f x) ∧
      ∀ u v : n → ℝ,
        IsMaximalNCPSolution f u (f u) → IsMaximalNCPSolution f v (f v) →
        (∀ j, 0 < u j ↔ 0 < v j) ∧ ∀ j, 0 < f u j ↔ 0 < f v j := by
  classical
  let sup (u : n → ℝ) := lcpSupport (u, f u)
  let T := sup '' ncpPrimalSolutionSet f
  let U := T.toFinite.toFinset
  have hmem (B : Finset n) : B ∈ U ↔ B ∈ T := T.toFinite.mem_toFinset
  have hUne : U.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨sup x, (hmem _).mpr ⟨x, hx, rfl⟩⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image U Finset.card hUne
  obtain ⟨x, hx, hxB⟩ := (hmem _).mp hB
  have hxmax := (ncp_maximalSupport_iff hF hM hx).mpr (fun z hz ↦ by
    change (sup z).card ≤ (sup x).card
    rw [hxB]
    exact hmax _ ((hmem _).mpr ⟨z, hz, rfl⟩))
  refine ⟨x, hxmax, fun u v hu hv ↦ ?_⟩
  have huv := hv.2 _ _ hu.1
  have hvu := hu.2 _ _ hv.1
  exact ⟨fun j ↦ ⟨huv.1 j, hvu.1 j⟩, fun j ↦ ⟨huv.2 j, hvu.2 j⟩⟩

private def graphCounterexampleField (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(2 * x 0 - 3) * x 1, -((x 0)^2) + 3 * x 0 + 1 + x 1]

/-- In **Theorem 1.22(ii)** of [ye1997interior], the solution-set convexity is the convexity
of the primal solution set. The continuous monotone field
$$f(a,b)=((2a-3)b,\;-a^2+3a+1+b)$$
has a strictly feasible point $(2,1)$ and nonconvex primal-slack solution graph. -/
theorem monotone_ncp_solution_graph_can_be_nonconvex :
    ∃ f : (Fin 2 → ℝ) → Fin 2 → ℝ,
      Continuous f ∧ (∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (f x - f z) ⬝ᵥ (x - z)) ∧
      (∃ u, (∀ i, 0 < u i) ∧ ∀ i, 0 < f u i) ∧
      ¬ Convex ℝ {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | NonlinearComplementaritySolution f p.1 p.2} := by
  refine ⟨graphCounterexampleField, ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous (fun x : Fin 2 → ℝ ↦ (2 * x 0 - 3) * x 1)
      fun_prop
    · change Continuous (fun x : Fin 2 → ℝ ↦ -((x 0)^2) + 3 * x 0 + 1 + x 1)
      fun_prop
  · intro x z hx hz
    have he : (graphCounterexampleField x - graphCounterexampleField z) ⬝ᵥ (x - z) =
        (x 0 - z 0) ^ 2 * (x 1 + z 1) + (x 1 - z 1) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, graphCounterexampleField]
      ring
    rw [he]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (hx 1) (hz 1))) (sq_nonneg _)
  · refine ⟨![2,1], ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num [graphCounterexampleField]
  · intro h
    let a : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![0,0], ![0,1])
    let b : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![2,0], ![0,3])
    have ha : NonlinearComplementaritySolution graphCounterexampleField a.1 a.2 := by
      refine ⟨by ext i; fin_cases i <;> norm_num [a, graphCounterexampleField], ?_, ?_, ?_⟩
      all_goals
        intro i
        fin_cases i <;> norm_num [a, graphCounterexampleField]
    have hb : NonlinearComplementaritySolution graphCounterexampleField b.1 b.2 := by
      refine ⟨by ext i; fin_cases i <;> norm_num [b, graphCounterexampleField], ?_, ?_, ?_⟩
      all_goals
        intro i
        fin_cases i <;> norm_num [b, graphCounterexampleField]
    let p := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hp : NonlinearComplementaritySolution graphCounterexampleField p.1 p.2 :=
      h ha hb (by norm_num) (by norm_num) (by norm_num)
    have hp1 := congrFun hp.1 (1 : Fin 2)
    norm_num [p, a, b, graphCounterexampleField] at hp1

private noncomputable def ncpFeasibleRatio (x : Fin 2 → ℝ) : ℝ :=
  (x 1 - 1) / (1 + x 0)

private noncomputable def feasibleWithoutSolutionField (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(ncpFeasibleRatio x ^ 2), 2 * ncpFeasibleRatio x + 1]

/-- **Section 1.3.10** of [ye1997interior]. Feasibility alone does not guarantee a solution of
a continuous monotone nonlinear complementarity problem. For
$$f(x,y)=\left(-r^2,2r+1\right),\qquad r=(y-1)/(1+x),$$
the point $(0,1)$ is feasible. At every feasible point $y=1$ and the second slack is $1$, so
its product with $y$ is positive. -/
theorem monotone_ncp_feasible_can_lack_solution :
    ∃ f : (Fin 2 → ℝ) → Fin 2 → ℝ,
      ContinuousOn f {x | 0 ≤ x} ∧
      (∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (f x - f z) ⬝ᵥ (x - z)) ∧
      (∃ x, 0 ≤ x ∧ 0 ≤ f x) ∧
      ¬ (ncpPrimalSolutionSet f).Nonempty := by
  have hden (x : Fin 2 → ℝ) (hx : 0 ≤ x) : 0 < 1 + x 0 :=
    add_pos_of_pos_of_nonneg zero_lt_one (hx 0)
  have hratio : ContinuousOn ncpFeasibleRatio {x | 0 ≤ x} :=
    (((continuous_apply 1).sub continuous_const).continuousOn).div
      ((continuous_const.add (continuous_apply 0)).continuousOn) (fun x hx ↦ (hden x hx).ne')
  refine ⟨feasibleWithoutSolutionField, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · change ContinuousOn (fun x ↦ -(ncpFeasibleRatio x ^ 2)) {x | 0 ≤ x}
      exact (hratio.pow 2).neg
    · change ContinuousOn (fun x ↦ 2 * ncpFeasibleRatio x + 1) {x | 0 ≤ x}
      exact (continuousOn_const.mul hratio).add continuousOn_const
  · intro x z hx hz
    have he (v : Fin 2 → ℝ) (hv : 0 ≤ v) : v 1 - 1 = (1 + v 0) * ncpFeasibleRatio v := by
      simp only [ncpFeasibleRatio]
      field_simp [(hden v hv).ne']
    have hy : x 1 - z 1 = (1 + x 0) * ncpFeasibleRatio x -
        (1 + z 0) * ncpFeasibleRatio z := by linarith only [he x hx, he z hz]
    have hmono : (feasibleWithoutSolutionField x - feasibleWithoutSolutionField z) ⬝ᵥ (x - z) =
        (ncpFeasibleRatio x - ncpFeasibleRatio z) ^ 2 * (2 + x 0 + z 0) := by
      simp [dotProduct, Fin.sum_univ_two, feasibleWithoutSolutionField, hy]
      ring
    rw [hmono]
    exact mul_nonneg (sq_nonneg _)
      (add_nonneg (add_nonneg (by norm_num) (hx 0)) (hz 0))
  · refine ⟨![0,1], ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num [feasibleWithoutSolutionField, ncpFeasibleRatio]
  · rintro ⟨x, hx⟩
    have h : NonlinearComplementaritySolution feasibleWithoutSolutionField x
        (feasibleWithoutSolutionField x) := hx
    have hs : 0 ≤ -(ncpFeasibleRatio x ^ 2) := h.2.2.1 0
    have hs0 : ncpFeasibleRatio x ^ 2 = 0 := by linarith only [hs, sq_nonneg (ncpFeasibleRatio x)]
    have hr := sq_eq_zero_iff.mp hs0
    have hy : x 1 - 1 = 0 :=
      (div_eq_zero_iff.mp hr).resolve_right (hden x h.2.1).ne'
    have hc : x 1 * (2 * ncpFeasibleRatio x + 1) = 0 := h.2.2.2 1
    rw [sub_eq_zero.mp hy, hr] at hc
    norm_num at hc

end Ye
