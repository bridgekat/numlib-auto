/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.ErrorBound
import Numlib.Optimization.Constrained.MultiplierStability

/-!
# Parametric stability of inequality multipliers
-/

open ConvexAnalysis Filter InnerProductSpace Metric Set Topology
open scoped BigOperators

namespace Constrained

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

/-- Multipliers supported on the active set for a prescribed stationarity equation. -/
def inequalityMultiplierSet (I : Set ι) (A : ι → E) (f : E) : Set M :=
  {ell | (∀ i, 0 ≤ ell i) ∧ (∀ i ∉ I, ell i = 0) ∧ f + ∑ i, ell i • A i = 0}

private theorem coord_inner (μ : M) (w : ι → ℝ) :
    inner ℝ μ (WithLp.toLp 2 w : M) = ∑ i, μ i * w i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

/-- For the fixed multiplier equations, the distance of any nonnegative
supported vector to the multiplier set is bounded by its stationarity
violation. This is Hoffman's bound for fixed coefficients. -/
theorem exists_pos_dist_le_stationarity_violation (I : Set ι) (A : ι → E) (f : E)
    (hS : (inequalityMultiplierSet I A f).Nonempty) :
    ∃ c > (0 : ℝ), ∀ ell : M, (∀ i, 0 ≤ ell i) → (∀ i ∉ I, ell i = 0) →
      ∃ μ ∈ inequalityMultiplierSet I A f, ‖ell - μ‖ ≤ c * ‖f + ∑ i, ell i • A i‖ := by
  classical
  let a (i : ι) : M := -PiLp.single 2 i 1
  let b (j : ι ⊕ κ) : M := Sum.elim
    (fun i => if i ∈ I then 0 else PiLp.single 2 i 1)
    (fun k => WithLp.toLp 2 (fun i => A i k)) j
  let g (j : ι ⊕ κ) : ℝ := Sum.elim (fun _ => 0) (fun k => -f k) j
  let S := {ell : M | (∀ i, inner ℝ ell (a i) ≤ (0 : ℝ)) ∧ ∀ j, inner ℝ ell (b j) = g j}
  have ha (ell : M) (i : ι) : inner ℝ ell (a i) = -ell i := by
    simp [a, EuclideanSpace.inner_single_right]
  have hb (ell : M) (i : ι) : inner ℝ ell (b (Sum.inl i)) = if i ∈ I then 0 else ell i := by
    by_cases hi : i ∈ I <;> simp [b, hi, EuclideanSpace.inner_single_right]
  have hA (ell : M) (k : κ) : inner ℝ ell (b (Sum.inr k)) = (∑ i, ell i • A i) k := by
    rw [show b (Sum.inr k) = WithLp.toLp 2 (fun i => A i k) from rfl, coord_inner]
    change _ = (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : κ => ℝ) k) (∑ i, ell i • A i)
    rw [map_sum]
    rfl
  have hEq : S = inequalityMultiplierSet I A f := by
    ext ell
    simp only [S, inequalityMultiplierSet, mem_ofPred_eq, Sum.forall, ha, hb, hA, neg_nonpos]
    constructor
    · rintro ⟨h₀, h₁, h₂⟩
      refine ⟨h₀, fun i hi => ?_, ?_⟩
      · simpa only [hi, ite_false, g, Sum.elim_inl] using h₁ i
      · ext k
        have hk := h₂ k
        change (∑ i, ell i • A i) k = -f k at hk
        change f k + (∑ i, ell i • A i) k = 0
        rw [hk, add_neg_cancel]
    · rintro ⟨h₀, h₁, h₂⟩
      refine ⟨h₀, fun i => ?_, fun k => ?_⟩
      · by_cases hi : i ∈ I <;> simp [g, hi, h₁]
      · have hk := congrArg (fun y : E => y k) h₂
        change f k + (∑ i, ell i • A i) k = 0 at hk
        exact eq_neg_of_add_eq_zero_right hk
  have hClosed : IsClosed S := by
    have he : S = (⋂ i, {ell : M | inner ℝ ell (a i) ≤ (0 : ℝ)}) ∩
        (⋂ j, {ell : M | inner ℝ ell (b j) = g j}) := by ext ell; simp [S]
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨c, hc, hH⟩ := exists_pos_infDist_linearConstraints_le a b
  refine ⟨c, hc, fun ell h₀ h₁ => ?_⟩
  let r := ‖f + ∑ i, ell i • A i‖
  have hne : S.Nonempty := hEq.symm ▸ hS
  have hI (i : ι) : inner ℝ ell (a i) - 0 ≤ r := by
    rw [ha, sub_zero]
    exact (neg_nonpos.mpr (h₀ i)).trans (norm_nonneg _)
  have hJ (j : ι ⊕ κ) : |inner ℝ ell (b j) - g j| ≤ r := by
    rcases j with i | k
    · rw [hb]
      by_cases hi : i ∈ I
      · simpa only [g, Sum.elim_inl, hi, ite_true, sub_zero, abs_zero] using
          (show 0 ≤ r from norm_nonneg _)
      · simpa only [g, Sum.elim_inl, hi, ite_false, h₁ i hi, sub_zero, abs_zero] using
          (show 0 ≤ r from norm_nonneg _)
    · rw [hA]
      change |(∑ i, ell i • A i) k - -f k| ≤ r
      rw [sub_neg_eq_add, add_comm]
      simpa only [r, PiLp.add_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (f + ∑ i, ell i • A i) k)
  have hdist : infDist ell S ≤ c * r := hH _ g hne ell r (norm_nonneg _) hI hJ
  obtain ⟨μ, hμ, hd⟩ := hClosed.exists_infDist_eq_dist hne ell
  rw [hd, dist_eq_norm] at hdist
  exact ⟨μ, hEq ▸ hμ, hdist⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The gradient of an inequality with its parameter held fixed. -/
noncomputable def partialGradient (g : E × P → ℝ) (q : E × P) : E :=
  gradient (fun x => g (x, q.2)) q.1

/-- A jointly continuously differentiable constraint has a continuous
gradient in the primal variable. -/
theorem continuousAt_partialGradient {g : E × P → ℝ} {q₀ : E × P}
    (hg : ContDiffAt ℝ 1 g q₀) : ContinuousAt (partialGradient g) q₀ := by
  let L := ContinuousLinearMap.inl ℝ E P
  have hF (q : E × P) (hq : DifferentiableAt ℝ g q) :
      fderiv ℝ (fun x => g (x, q.2)) q.1 = (fderiv ℝ g q).comp L := by
    exact (hq.hasFDerivAt.comp q.1 ((hasFDerivAt_id q.1).prodMk
      (hasFDerivAt_const q.2 q.1))).fderiv
  let T := (ContinuousLinearMap.compL ℝ E (E × P) ℝ).flip L
  have hC : ContinuousAt (fun q => (fderiv ℝ g q).comp L) q₀ :=
    T.continuous.continuousAt.comp (hg.continuousAt_fderiv one_ne_zero)
  refine ((toDual ℝ E).symm.continuous.continuousAt.comp hC).congr ?_
  filter_upwards [hg.eventually (by norm_num)] with q hq
  change (toDual ℝ E).symm ((fderiv ℝ g q).comp L) = partialGradient g q
  rw [← hF q (hq.differentiableAt one_ne_zero)]
  rfl

private theorem exists_multiplier_of_strict_direction {g : ι → E → ℝ} {F : E → E} {x : E}
    (hx : IsVariationalInequalitySolution F 0 0 {y | ∀ i, g i y ≤ 0} x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hd : ∃ v : E, ∀ i, g i x = 0 → inner ℝ (gradient (g i) x) v < 0) :
    (inequalityMultiplierSet {i | g i x = 0} (fun i => gradient (g i) x) (F x)).Nonempty := by
  let h : Fin 0 → E → ℝ := Fin.elim0
  have hSet : feasible h g = {y | ∀ i, g i y ≤ 0} := by
    ext y
    rw [mem_feasible]
    exact ⟨And.right, fun h => ⟨fun i => Fin.elim0 i, h⟩⟩
  have hx' : IsVariationalInequalitySolution F 0 0 (feasible h g) x := hSet.symm ▸ hx
  have hM : IsMFCQPoint h g x := by
    obtain ⟨v, hv⟩ := hd
    apply isMFCQPoint_iff_direction.mpr
    refine ⟨hx'.1, linearIndependent_empty_type, v, (fun i => Fin.elim0 i), fun i hi => ?_⟩
    rw [← inner_gradient_left]
    exact hv i hi
  obtain ⟨μ, ell, hk⟩ := exists_viKKTPoint_of_isAbadiePoint hx'
    (hM.isAbadiePoint (fun i => Fin.elim0 i) hg)
  obtain ⟨_, hzero, hnon, hcomp⟩ := isVIKKTPoint_iff.mp hk
  let q := WithLp.toLp 2 ell
  refine ⟨q, hnon, fun i hi => (mul_eq_zero.mp (hcomp i)).resolve_right hi, ?_⟩
  simpa only [vectorLagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hzero

/-- At a parametric inequality VI solution with a strict MFCQ direction,
nearby VI solutions have nonempty multiplier sets. The distance of each
multiplier to a base multiplier is controlled by the change in the field
and the changes in the gradients of the base active constraints. -/
theorem eventually_parametric_viInequalityMultipliers_close
    {g : ι → E × P → ℝ} {F : E × P → E} {x : E} {p₀ : P}
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0
      {y | ∀ i, g i (y, p₀) ≤ 0} x)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) (x, p₀)) (hF : ContinuousAt F (x, p₀))
    (hd : ∃ v : E, ∀ i, g i (x, p₀) = 0 →
      inner ℝ (partialGradient (g i) (x, p₀)) v < 0) :
    let I (q : E × P) := {i | g i q = 0}
    let A (q : E × P) := fun i => partialGradient (g i) q
    let S (q : E × P) := inequalityMultiplierSet (I q) (A q) (F q)
    let R (q : E × P) := ‖F q - F (x, p₀)‖ +
      ∑ i with g i (x, p₀) = 0, ‖A q i - A (x, p₀) i‖
    ∃ c > (0 : ℝ), ∀ᶠ q in 𝓝 (x, p₀),
      IsVariationalInequalitySolution (fun y => F (y, q.2)) 0 0
        {y | ∀ i, g i (y, q.2) ≤ 0} q.1 →
      (S q).Nonempty ∧ ∀ ell ∈ S q, ∃ μ ∈ S (x, p₀), ‖ell - μ‖ ≤ c * R q := by
  classical
  let q₀ := (x, p₀)
  let I (q : E × P) := {i | g i q = 0}
  let A (q : E × P) := fun i => partialGradient (g i) q
  let S (q : E × P) := inequalityMultiplierSet (I q) (A q) (F q)
  have hslice (q : E × P) (i : ι) (hi : ContDiffAt ℝ 1 (g i) q) :
      DifferentiableAt ℝ (fun x => g i (x, q.2)) q.1 :=
    (hi.differentiableAt one_ne_zero).comp q.1
      (differentiableAt_id.prodMk (differentiableAt_const q.2))
  have hbase : (S q₀).Nonempty :=
    exists_multiplier_of_strict_direction hx (fun i => hslice q₀ i (hg i)) hd
  obtain ⟨L, hL, hoff⟩ := exists_pos_dist_le_stationarity_violation _ _ _ hbase
  obtain ⟨v, hv⟩ := hd
  let e (i : Option ι) : ℝ := i.elim' 1 (fun j =>
    if j ∈ I q₀ then -inner ℝ (A q₀ j) v / 2 else 1)
  have he (i : Option ι) : 0 < e i := by
    cases i with
    | none => exact zero_lt_one
    | some j =>
      by_cases hj : j ∈ I q₀
      · simpa only [e, Option.elim'_some, hj, ite_true] using (half_pos (neg_pos.mpr (hv j hj)))
      · simpa only [e, Option.elim'_some, hj, ite_false] using (zero_lt_one : (0 : ℝ) < 1)
  let hOption : (Finset.univ : Finset (Option ι)).Nonempty := ⟨none, Finset.mem_univ _⟩
  let δ := Finset.univ.inf' hOption e
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ => he i
  have hslack (i : ι) (hi : i ∈ I q₀) : inner ℝ (A q₀ i) v < -δ := by
    have h := Finset.inf'_le e (Finset.mem_univ (some i))
    change δ ≤ e (some i) at h
    simp only [e, Option.elim'_some, hi, ite_true] at h
    linarith only [h, hδ]
  have hneg : ∀ᶠ q in 𝓝 q₀, ∀ i ∈ I q₀, inner ℝ (A q i) v < -δ := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ I q₀
    · exact (((continuousAt_partialGradient (hg i)).inner continuousAt_const).eventually_lt
        continuousAt_const (hslack i hi)).mono fun q h _ => h
    · exact Eventually.of_forall fun _ h => (hi h).elim
  have hact : ∀ᶠ q in 𝓝 q₀, ∀ i ∉ I q₀, g i q < 0 := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ I q₀
    · exact Eventually.of_forall fun _ h => (h hi).elim
    · have hn : g i q₀ < 0 := lt_of_le_of_ne (hx.1 i) hi
      exact ((hg i).continuousAt.eventually_lt continuousAt_const hn).mono fun _ h _ => h
  have hder : ∀ᶠ q in 𝓝 q₀, ∀ i, DifferentiableAt ℝ (fun y => g i (y, q.2)) q.1 := by
    rw [eventually_all]
    intro i
    exact ((hg i).eventually (by norm_num)).mono fun q h => hslice q i h
  let B := (‖F q₀‖ + 1) * ‖v‖
  let R := B / δ + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hR : 1 ≤ R := by dsimp only [R]; linarith [div_nonneg hB hδ.le]
  have hFb : ∀ᶠ q in 𝓝 q₀, ‖F q‖ < ‖F q₀‖ + 1 :=
    hF.norm.eventually_lt continuousAt_const (by linarith)
  refine ⟨L * R, mul_pos hL (zero_lt_one.trans_le hR), ?_⟩
  filter_upwards [hneg, hact, hder, hFb] with q hqn hqa hqd hqf hsol
  have hsub : I q ⊆ I q₀ := fun i hi => by
    by_contra h
    exact (hqa i h).ne hi
  refine ⟨exists_multiplier_of_strict_direction hsol hqd
    ⟨v, fun i hi => (hqn i (hsub hi)).trans (neg_neg_of_pos hδ)⟩, fun ell hell => ?_⟩
  have hzero (i : ι) (hi : i ∉ I q₀) : ell i = 0 := hell.2.1 i (fun h => hi (hsub h))
  have hRad : δ * ∑ i, ell i ≤ inner ℝ (F q) v := by
    have hS := congrArg (fun w : E => inner ℝ w v) hell.2.2
    simp only [inner_add_left, sum_inner, real_inner_smul_left, inner_zero_left] at hS
    calc
      _ = ∑ i, δ * ell i := Finset.mul_sum ..
      _ ≤ ∑ i, -(ell i * inner ℝ (A q i) v) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ I q₀
        · rw [mul_comm δ, ← mul_neg]
          exact mul_le_mul_of_nonneg_left (by linarith only [hqn i hi]) (hell.1 i)
        · rw [hzero i hi, mul_zero, zero_mul, neg_zero]
      _ = _ := by
        rw [Finset.sum_neg_distrib]
        exact (eq_neg_of_add_eq_zero_left hS).symm
  have hRad' : inner ℝ (F q) v ≤ B :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hqf.le (norm_nonneg _)))
  have hellR (i : ι) : ell i ≤ R := by
    have h := mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hell.1 j)
      (Finset.mem_univ i)) hδ.le
    have hp : ell i ≤ B / δ := (le_div_iff₀ hδ).mpr
      (by simpa only [mul_comm (ell i)] using h.trans (hRad.trans hRad'))
    exact hp.trans (le_add_of_nonneg_right zero_le_one)
  have he : F q₀ + ∑ i, ell i • A q₀ i =
      (F q₀ - F q) + ∑ i, ell i • (A q₀ i - A q i) := by
    have hs := hell.2.2
    calc
      _ = (F q₀ + ∑ i, ell i • A q₀ i) - (F q + ∑ i, ell i • A q i) := by rw [hs, sub_zero]
      _ = _ := by simp only [smul_sub, Finset.sum_sub_distrib]; abel
  have herr : ‖F q₀ + ∑ i, ell i • A q₀ i‖ ≤
      R * (‖F q - F q₀‖ + ∑ i with g i q₀ = 0, ‖A q i - A q₀ i‖) := by
    rw [he]
    have hsum : ∑ i, ‖ell i • (A q₀ i - A q i)‖ ≤
        R * ∑ i with g i q₀ = 0, ‖A q i - A q₀ i‖ := by
      rw [Finset.mul_sum]
      have heq : (∑ i with g i q₀ = 0, ‖ell i • (A q₀ i - A q i)‖) =
          ∑ i, ‖ell i • (A q₀ i - A q i)‖ :=
        Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hn => by
          have hi : i ∉ I q₀ := fun hp => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
          rw [hzero i hi, zero_smul, norm_zero])
      rw [← heq]
      exact Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_of_nonneg (hell.1 i), norm_sub_rev]
        exact mul_le_mul_of_nonneg_right (hellR i) (norm_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add le_rfl ((norm_sum_le _ _).trans hsum)).trans ?_)
    rw [norm_sub_rev (F q₀), mul_add]
    exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) hR) le_rfl
  obtain ⟨μ, hμ, hm⟩ := hoff ell hell.1 hzero
  exact ⟨μ, hμ, hm.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left herr hL.le)⟩

end Constrained
