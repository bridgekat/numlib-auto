/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Numlib.Analysis.Convex.Set.Simplicial
import Numlib.Analysis.InnerProductSpace.UniformPositiveCombination

/-!
# Uniform gradient estimates for convex quadratic systems
-/

open ContinuousLinearMap Filter InnerProductSpace Set Topology
open scoped BigOperators

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A quadratic constraint with Hessian `A`, linear coefficient `b`,
and constant term `-c`. -/
noncomputable def quadraticConstraint (A : H →L[ℝ] H) (b : H) (c : ℝ) (x : H) : ℝ :=
  (1 / 2) * inner ℝ (A x) x + inner ℝ b x - c

/-- The gradient of a quadratic with symmetric Hessian is its affine derivative. -/
theorem hasGradientAt_quadraticConstraint [CompleteSpace H] {A : H →L[ℝ] H} (hA : A.IsSymmetric)
    (b : H) (c : ℝ) (x : H) : HasGradientAt (quadraticConstraint A b c) (A x + b) x := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have hA' := HasFDerivAt.inner ℝ (A.hasFDerivAt (x := x)) (hasFDerivAt_id x)
  have hb := ((toDual ℝ H) b).hasFDerivAt (x := x)
  convert ((hA'.const_mul (1 / 2 : ℝ)).add hb).sub_const c using 1
  · exact rfl
  · ext v
    simp only [toDual_apply_apply, add_apply, smul_apply, smul_eq_mul, comp_apply,
      ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.id_apply, id_eq, inner_add_left]
    have he : inner ℝ (A v) x = inner ℝ v (A x) := hA v x
    rw [he, real_inner_comm v (A x)]
    ring

/-- Translating a quadratic changes its linear coefficient to the gradient
at the translation point. -/
theorem quadraticConstraint_translate {A : H →L[ℝ] H} (hA : A.IsSymmetric)
    (b : H) (c : ℝ) (a x : H) :
    quadraticConstraint A b c (a + x) =
      quadraticConstraint A (A a + b) (-quadraticConstraint A b c a) x := by
  simp only [quadraticConstraint, map_add, inner_add_left, inner_add_right]
  have he : inner ℝ (A x) a = inner ℝ x (A a) := hA x a
  rw [he, real_inner_comm x (A a)]
  ring

variable [FiniteDimensional ℝ H] {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ H] in
private theorem exists_seq_small_weighted_gradients
    (A : ι → H →L[ℝ] H) (b : ι → H) (c : ι → ℝ)
    (h : ¬ ∃ ξ > (0 : ℝ), ∀ x, (∀ i, quadraticConstraint (A i) (b i) (c i) x = 0) →
      ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
        ξ * (∑ i, w i) ≤ ‖∑ i, w i • (A i x + b i)‖) :
    ∃ (w : ℕ → ι → ℝ) (x : ℕ → H),
      (∀ n, w n ∈ stdSimplexSet ι) ∧
      (∀ n i, quadraticConstraint (A i) (b i) (c i) (x n) = 0) ∧
      Tendsto (fun n => ∑ i, w n i • (A i (x n) + b i)) atTop (𝓝 0) := by
  classical
  push Not at h
  have hbad (n : ℕ) : ∃ (w : ι → ℝ) (x : H), w ∈ stdSimplexSet ι ∧
      (∀ i, quadraticConstraint (A i) (b i) (c i) x = 0) ∧
      ‖∑ i, w i • (A i x + b i)‖ ≤ 1 / (n + 1 : ℝ) := by
    let r : ℝ := 1 / (n + 1 : ℝ)
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨x, hx, w, hw, hn⟩ := h r hr
    let S := ∑ i, w i
    have hS : 0 < S := (mul_pos_iff_of_pos_left hr).mp ((norm_nonneg _).trans_lt hn)
    let a (i : ι) := w i / S
    refine ⟨a, x, ⟨fun i => div_nonneg (hw i) hS.le, ?_⟩, hx, ?_⟩
    · simp only [a, ← Finset.sum_div]
      change S / S = 1
      exact div_self hS.ne'
    · have he (i : ι) : a i • (A i x + b i) = S⁻¹ • (w i • (A i x + b i)) := by
        simp [a, div_eq_mul_inv, smul_smul, mul_comm]
      rw [show (∑ i, a i • (A i x + b i)) = S⁻¹ • (∑ i, w i • (A i x + b i)) by
          simp only [he, Finset.smul_sum], norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hS), ← div_eq_inv_mul]
      exact (div_le_iff₀ hS).mpr hn.le
  choose w x hw hx hn using hbad
  exact ⟨w, x, hw, hx, squeeze_zero_norm hn tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- On the common zero set of finitely many convex quadratics that are
strictly negative at the origin, active gradient combinations have a
uniform lower norm bound. -/
theorem exists_lower_norm_weighted_gradient_of_quadratic_zero
    (A : ι → H →L[ℝ] H) (b : ι → H) (c : ι → ℝ)
    (hA : ∀ i, (A i).IsPositive) (hc : ∀ i, 0 < c i) :
    ∃ ξ > (0 : ℝ), ∀ x, (∀ i, quadraticConstraint (A i) (b i) (c i) x = 0) →
      ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
        ξ * (∑ i, w i) ≤ ‖∑ i, w i • (A i x + b i)‖ := by
  classical
  by_contra hno
  obtain ⟨w₀, x₀, hw₀, hx₀, hv₀⟩ := exists_seq_small_weighted_gradients A b c hno
  obtain ⟨wlim, hprob, φ, hφ, hwlim⟩ := (isCompact_stdSimplexSet ι).isSeqCompact hw₀
  let w := w₀ ∘ φ
  let x := x₀ ∘ φ
  have hw (n : ℕ) : w n ∈ stdSimplexSet ι := hw₀ (φ n)
  have hx (n : ℕ) (i : ι) : quadraticConstraint (A i) (b i) (c i) (x n) = 0 := hx₀ (φ n) i
  let V (n : ℕ) := ∑ i, w n i • (A i (x n) + b i)
  let U (n : ℕ) := ∑ i, w n i • A i (x n)
  have hv : Tendsto V atTop (𝓝 0) := hv₀.comp hφ.tendsto_atTop
  let I := {i : ι // 0 < wlim i}
  let J := {i : ι // ¬ 0 < wlim i}
  have hsome : ∃ i, 0 < wlim i := by
    by_contra! h
    have hz (i : ι) : wlim i = 0 := le_antisymm (h i) (hprob.1 i)
    have he := hprob.2
    simp only [hz, Finset.sum_const_zero, zero_ne_one] at he
  obtain ⟨i₀, hi₀⟩ := hsome
  let : Nonempty I := ⟨⟨i₀, hi₀⟩⟩
  let t := Finset.univ.inf' (Finset.univ_nonempty (α := I)) fun i => wlim i.1
  let η := t / 2
  have ht : 0 < t := by
    dsimp only [t]
    rw [Finset.lt_inf'_iff]
    exact fun i _ => i.2
  have hη : 0 < η := half_pos ht
  have hwI : ∀ᶠ n in atTop, ∀ i : I, η ≤ w n i.1 := by
    apply Filter.eventually_all.mpr
    intro i
    have hi : η < wlim i.1 := (half_lt_self ht).trans_le (Finset.inf'_le _ (Finset.mem_univ i))
    have hlim : Tendsto (fun n => w n i.1) atTop (𝓝 (wlim i.1)) :=
      tendsto_pi_nhds.mp hwlim i.1
    exact (hlim.eventually (lt_mem_nhds hi)).mono fun _ h => h.le
  have hwJ (j : J) : Tendsto (fun n => w n j.1) atTop (𝓝 0) := by
    have he : wlim j.1 = 0 := le_antisymm (le_of_not_gt j.2) (hprob.1 _)
    simpa only [he] using (tendsto_pi_nhds.mp hwlim j.1)
  have hwBound (n : ℕ) (i : ι) : w n i ≤ 1 := by
    have h := Finset.single_le_sum (s := Finset.univ) (fun j _ => (hw n).1 j) (Finset.mem_univ i)
    rwa [(hw n).2] at h
  let CB := ∑ i, ‖b i‖
  have hCB : 0 ≤ CB := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hU (n : ℕ) : U n = V n - ∑ i, w n i • b i := by
    simp [V, U, smul_add, Finset.sum_add_distrib]
  have hUbound : ∀ᶠ n in atTop, ‖U n‖ ≤ 1 + CB := by
    have hn0 : ∀ᶠ n in atTop, ‖V n‖ < 1 := hv.norm.eventually (gt_mem_nhds (by simp))
    filter_upwards [hn0] with n hn
    rw [hU n]
    apply (norm_sub_le _ _).trans
    apply add_le_add hn.le
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((hw n).1 i)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hwBound n i) (norm_nonneg (b i))
  obtain ⟨C, hC, hCb⟩ := exists_norm_weighted_apply_le_mul_norm_sum_of_positive A hA
  let R := C * (1 + CB) / η
  have hR : 0 < R := div_pos (mul_pos hC (by linarith)) hη
  have hAxb : ∀ᶠ n in atTop, ∀ i : I, ‖A i.1 (x n)‖ ≤ R := by
    filter_upwards [hwI, hUbound] with n hn hUb i
    have hb := (norm_le_pi_norm (fun k => w n k • A k (x n)) i.1).trans
      ((hCb (w n) (hw n).1 (x n)).trans (mul_le_mul_of_nonneg_left hUb hC.le))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((hw n).1 i)] at hb
    apply (le_div_iff₀ hη).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (hn i) (norm_nonneg _)).trans hb
  choose D hD hDb using fun i : I => (hA i.1).exists_inner_le_mul_norm_sq
  let bound := 1 + R + ∑ i : I, (c i.1 + (1 / 2) * (D i * R ^ 2))
  have hbterm (i : I) : 0 ≤ c i.1 + (1 / 2) * (D i * R ^ 2) := by
    positivity [hc i.1, hD i]
  have hbound : 0 < bound := by
    have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ => hbterm i
    dsimp only [bound]
    linarith
  let T (i : I) := (A i.1).prod ((toDual ℝ H) (b i.1))
  have hTx : ∀ᶠ n in atTop, ‖fun i : I => T i (x n)‖ ≤ bound := by
    filter_upwards [hAxb] with n hn
    apply (pi_norm_le_iff_of_nonneg hbound.le).mpr
    intro i
    change max ‖A i.1 (x n)‖ ‖inner ℝ (b i.1) (x n)‖ ≤ bound
    rw [max_le_iff]
    have hs := Finset.sum_nonneg (s := Finset.univ) fun j _ => hbterm j
    refine ⟨(hn i).trans (by dsimp only [bound]; linarith), ?_⟩
    have hE := (hDb i (x n)).trans
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hR.le).mpr (hn i)) (hD i).le)
    have hEn := (hA i.1).inner_nonneg_left (x n)
    have hq := hx n i.1
    unfold quadraticConstraint at hq
    rw [Real.norm_eq_abs, abs_le]
    have hle := Finset.single_le_sum (s := Finset.univ) (fun j _ => hbterm j) (Finset.mem_univ i)
    dsimp only [bound]
    exact ⟨by linarith [hc i.1], by linarith [hc i.1]⟩
  obtain ⟨M, hM, hrep⟩ := exists_norm_le_of_same_apply_family T
  choose y hyEq hy using fun n => hrep (x n)
  have hyBound : ∀ᶠ n in atTop, ‖y n‖ ≤ M * bound :=
    hTx.mono fun n hn => (hy n).trans (mul_le_mul_of_nonneg_left hn hM.le)
  have hyA (n : ℕ) (i : I) : A i.1 (y n) = A i.1 (x n) := congrArg Prod.fst (hyEq n i)
  have hyb (n : ℕ) (i : I) : inner ℝ (b i.1) (y n) = inner ℝ (b i.1) (x n) :=
    congrArg Prod.snd (hyEq n i)
  let K : Submodule ℝ H := ⨅ i : I, (T i).ker
  have hKT (z : K) (i : I) : T i (z : H) = 0 :=
    LinearMap.mem_ker.mp ((Submodule.mem_iInf (fun i : I => (T i).ker)).mp z.2 i)
  let z (n : ℕ) : K := ⟨x n - y n, by
    apply (Submodule.mem_iInf (fun i : I => (T i).ker)).mpr
    intro i
    apply LinearMap.mem_ker.mpr
    change T i (x n - y n) = 0
    rw [map_sub, hyEq, sub_self]⟩
  let P := K.orthogonalProjectionOnto
  have hPA (i : I) (u : H) : P (A i.1 u + b i.1) = 0 := by
    apply K.orthogonalProjectionOnto_eq_zero_iff.mpr
    apply (K.mem_orthogonal' _).mpr
    intro d hd
    have hA0 : A i.1 d = 0 := congrArg Prod.fst (hKT ⟨d, hd⟩ i)
    have hb0 : inner ℝ (b i.1) d = 0 := congrArg Prod.snd (hKT ⟨d, hd⟩ i)
    rw [inner_add_left, (hA i.1).inner_left_eq_inner_right, hA0, inner_zero_right, hb0, zero_add]
  have hyJ (j : J) : Tendsto (fun n => w n j.1 • (A j.1 (y n) + b j.1)) atTop (𝓝 0) :=
    (hwJ j).smul_zero_of_norm_eventually_le (hyBound.mono fun n hn =>
      (norm_add_le _ _).trans (add_le_add (((A j.1).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) le_rfl))
  let B (j : J) := (_root_.compression (A j.1).toLinearMap K).toContinuousLinearMap
  have hsplit (n : ℕ) : V n =
      (∑ i : I, w n i.1 • (A i.1 (x n) + b i.1)) +
        ∑ j : J, w n j.1 • (A j.1 (x n) + b j.1) := by
    simpa only [V, I, J] using
      (Fintype.sum_subtype_add_sum_subtype (fun i => 0 < wlim i)
        (fun i => w n i • (A i (x n) + b i))).symm
  have hproj (n : ℕ) : P (V n) =
      (∑ j : J, w n j.1 • B j (z n)) + (∑ j : J, P (w n j.1 • (A j.1 (y n) + b j.1))) := by
    have hzero : (∑ i : I, P (w n i.1 • (A i.1 (x n) + b i.1))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul, hPA, smul_zero]
    rw [hsplit n, map_add, map_sum, hzero, zero_add, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have he : B j (z n) = P (A j.1 (x n - y n)) := rfl
    rw [he, ← map_smul, ← map_add, ← smul_add, map_sub, ← add_assoc, sub_add_cancel]
  have hPlim : Tendsto (fun n => P (V n)) atTop (𝓝 0) := by
    change Tendsto (P ∘ V) atTop (𝓝 (0 : K))
    rw [← P.map_zero]
    exact (P.continuous.tendsto 0).comp hv
  have hyProj (j : J) : Tendsto (fun n => P (w n j.1 • (A j.1 (y n) + b j.1))) atTop (𝓝 0) := by
    change Tendsto (P ∘ fun n => w n j.1 • (A j.1 (y n) + b j.1)) atTop (𝓝 (0 : K))
    rw [← P.map_zero]
    exact (P.continuous.tendsto 0).comp (hyJ j)
  have hyProjSum : Tendsto (fun n => ∑ j : J, P (w n j.1 • (A j.1 (y n) + b j.1))) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hyProj j)
  have hBsum : Tendsto (fun n => ∑ j : J, w n j.1 • B j (z n)) atTop (𝓝 0) := by
    have h := hPlim.sub hyProjSum
    rw [sub_zero] at h
    exact h.congr' (Eventually.of_forall fun n => by rw [hproj n, add_sub_cancel_right])
  have hAz (j : J) : Tendsto (fun n => w n j.1 • A j.1 (z n : H)) atTop (𝓝 0) :=
    tendsto_weighted_apply_zero_of_compression_sum (fun j : J => A j.1) (fun j => hA j.1) K
      (fun n j => (hw n).1 j.1) hBsum j
  have hxJ (j : J) : Tendsto (fun n => w n j.1 • (A j.1 (x n) + b j.1)) atTop (𝓝 0) := by
    have h := (hAz j).add (hyJ j)
    rw [add_zero] at h
    exact h.congr' (Eventually.of_forall fun n => by
      simp [z, ← smul_add, ← add_assoc, sub_add_cancel])
  have hsumJ : Tendsto (fun n => ∑ j : J, w n j.1 • (A j.1 (x n) + b j.1)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hxJ j)
  have hsumI : Tendsto (fun n => ∑ i : I, w n i.1 • (A i.1 (y n) + b i.1)) atTop (𝓝 0) := by
    have h := hv.sub hsumJ
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    rw [hsplit n, add_sub_cancel_right]
    simp only [hyA]
  have hyq (n : ℕ) (i : I) : quadraticConstraint (A i.1) (b i.1) (c i.1) (y n) = 0 := by
    have hinner : inner ℝ (A i.1 (y n)) (y n) = inner ℝ (A i.1 (x n)) (x n) := calc
      _ = inner ℝ (A i.1 (x n)) (y n) := by rw [hyA]
      _ = inner ℝ (x n) (A i.1 (y n)) := (hA i.1).inner_left_eq_inner_right _ _
      _ = _ := by rw [hyA, real_inner_comm]
    simpa only [quadraticConstraint, hinner, hyb] using
      (show quadraticConstraint (A i.1) (b i.1) (c i.1) (x n) = 0 from hx n i.1)
  obtain ⟨y', _, ψ, hψ, hy'⟩ := (isCompact_closedBall (0 : H) (M * bound)).isSeqCompact
    |>.subseq_of_frequently_in (x := y) ((hyBound.mono fun n hn => by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hn).frequently)
  have hq (i : I) : quadraticConstraint (A i.1) (b i.1) (c i.1) y' = 0 := by
    have hc' : Continuous (quadraticConstraint (A i.1) (b i.1) (c i.1)) := by
      unfold quadraticConstraint
      fun_prop
    exact tendsto_nhds_unique ((hc'.tendsto y').comp hy')
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hyq (ψ n) i).symm))
  have hlim (i : I) : Tendsto (fun n => w (ψ n) i.1 • (A i.1 (y (ψ n)) + b i.1)) atTop
      (𝓝 (wlim i.1 • (A i.1 y' + b i.1))) :=
    ((tendsto_pi_nhds.mp hwlim i.1).comp hψ.tendsto_atTop).smul
      ((((A i.1).continuous.tendsto y').comp hy').add_const (b i.1))
  have hstation : (∑ i : I, wlim i.1 • (A i.1 y' + b i.1)) = 0 :=
    tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun i _ => hlim i))
      (hsumI.comp hψ.tendsto_atTop)
  have hpos (i : I) : 0 < inner ℝ (A i.1 y' + b i.1) y' := by
    have hqi := hq i
    unfold quadraticConstraint at hqi
    rw [inner_add_left]
    linarith [hc i.1, (hA i.1).inner_nonneg_left y']
  have hsumpos : 0 < ∑ i : I, wlim i.1 * inner ℝ (A i.1 y' + b i.1) y' :=
    Finset.sum_pos (fun i _ => mul_pos i.2 (hpos i)) Finset.univ_nonempty
  have he := congrArg (fun z => inner ℝ z y') hstation
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at he
  exact hsumpos.ne' he

/-- A strictly feasible point gives a uniform lower norm bound on any
nonnegative combination of active gradients of a finite convex quadratic system. -/
theorem exists_lower_norm_active_quadratic_gradient_of_strict
    (A : ι → H →L[ℝ] H) (b : ι → H) (c : ι → ℝ)
    (hA : ∀ i, (A i).IsPositive) {a : H} (ha : ∀ i, quadraticConstraint (A i) (b i) (c i) a < 0) :
    ∃ ξ > (0 : ℝ), ∀ x (lam : ι → ℝ), (∀ i, 0 ≤ lam i) →
      let g := fun i => quadraticConstraint (A i) (b i) (c i)
      let I := Finset.univ.filter (fun i => g i x = 0)
      ξ * (∑ i ∈ I, lam i) ≤ ‖∑ i ∈ I, lam i • gradient (g i) x‖ := by
  classical
  let g (i : ι) := quadraticConstraint (A i) (b i) (c i)
  let b' (i : ι) := A i a + b i
  let c' (i : ι) := -g i a
  have hOne (S : Finset ι) := exists_lower_norm_weighted_gradient_of_quadratic_zero
    (fun i : S => A i.1) (fun i => b' i.1) (fun i => c' i.1)
    (fun i => hA i.1) (fun i => neg_pos.mpr (ha i.1))
  choose ρ hρ hBound using hOne
  let ξ := Finset.univ.inf' (Finset.univ_nonempty (α := Finset ι)) ρ
  have hξ : 0 < ξ := by
    dsimp only [ξ]
    rw [Finset.lt_inf'_iff]
    exact fun S _ => hρ S
  refine ⟨ξ, hξ, fun x lam hlam => ?_⟩
  let I := Finset.univ.filter (fun i => g i x = 0)
  have htrans (i : I) : quadraticConstraint (A i.1) (b' i.1) (c' i.1) (x - a) = 0 := by
    have he := quadraticConstraint_translate (hA i.1).isSymmetric (b i.1) (c i.1) a (x - a)
    rw [show a + (x - a) = x by abel] at he
    exact he.symm.trans (Finset.mem_filter.mp i.2).2
  have hgrad (i : ι) : A i (x - a) + b' i = gradient (g i) x := by
    calc
      _ = A i x + b i := by
        rw [map_sub, show b' i = A i a + b i from rfl, ← add_assoc, sub_add_cancel]
      _ = _ := (hasGradientAt_quadraticConstraint (hA i).isSymmetric (b i) (c i) x).gradient.symm
  have h := hBound I (x - a) htrans (fun i => lam i.1) (fun i => hlam i.1)
  simp only [hgrad] at h
  have hsum : (∑ i : I, lam i.1) = ∑ i ∈ I, lam i := Finset.sum_attach I lam
  have hsumV : (∑ i : I, lam i.1 • gradient (g i.1) x) =
      ∑ i ∈ I, lam i • gradient (g i) x :=
    Finset.sum_attach I (fun i => lam i • gradient (g i) x)
  rw [hsum, hsumV] at h
  refine (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => hlam i)).trans h
  exact Finset.inf'_le _ (Finset.mem_univ I)


end ConvexAnalysis
