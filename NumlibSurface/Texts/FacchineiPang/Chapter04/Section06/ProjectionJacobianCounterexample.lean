/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Existence
import Numlib.Analysis.InnerProductSpace.Projection.Box
import Numlib.Analysis.InnerProductSpace.Projection.FeasibleDerivative
import Numlib.Analysis.InnerProductSpace.Projection.FlatInequalities

/-!
# A curved constraint invisible in the tangent projector
-/

open Constrained ConvexAnalysis Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped NNReal Topology

namespace FacchineiPang.Chapter04

local notation "V" => EuclideanSpace ℝ (Fin 3)

private def constraints (j : Fin 3) (q : V) : ℝ :=
  ![-q 1, -q 2, (q 0) ^ 2 - q 1 - q 2] j

private def K : Set V := {q | 0 ≤ q 1 ∧ 0 ≤ q 2 ∧ (q 0) ^ 2 ≤ q 1 + q 2}
private def T : Set V := {q | 0 ≤ q 1 ∧ 0 ≤ q 2}

private noncomputable def coord (i : Fin 3) : V →L[ℝ] ℝ := PiLp.proj 2 _ i

private theorem continuous_coord (i : Fin 3) : Continuous (fun q : V ↦ q i) :=
  (coord i).continuous

private def vec (a b c : ℝ) : V := WithLp.toLp 2 ![a, b, c]

@[simp] private theorem vec_zero (a b c : ℝ) : vec a b c 0 = a := rfl
@[simp] private theorem vec_one (a b c : ℝ) : vec a b c 1 = b := rfl
@[simp] private theorem vec_two (a b c : ℝ) : vec a b c 2 = c := rfl

private theorem continuous_vec {X : Type*} [TopologicalSpace X] {a b c : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun t ↦ vec (a t) (b t) (c t)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact hc

private theorem constraints_feasible : inequalityFeasible constraints = K := by
  ext q
  change (∀ j, constraints j q ≤ 0) ↔ 0 ≤ q 1 ∧ 0 ≤ q 2 ∧ (q 0) ^ 2 ≤ q 1 + q 2
  constructor
  · intro h
    have h₁ : -q 1 ≤ 0 := h 0
    have h₂ : -q 2 ≤ 0 := h 1
    have h₃ : (q 0) ^ 2 - q 1 - q 2 ≤ 0 := h 2
    exact ⟨neg_nonpos.mp h₁, neg_nonpos.mp h₂, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩ j
    fin_cases j
    · exact neg_nonpos.mpr h₁
    · exact neg_nonpos.mpr h₂
    · change (q 0) ^ 2 - q 1 - q 2 ≤ 0
      linarith

private theorem constraints_smooth (j : Fin 3) : ContDiff ℝ 2 (constraints j) := by
  fin_cases j
  · exact (coord 1).contDiff.neg
  · exact (coord 2).contDiff.neg
  · exact (((coord 0).contDiff.pow 2).sub (coord 1).contDiff).sub (coord 2).contDiff

private theorem constraints_convex (j : Fin 3) : ConvexOn ℝ univ (constraints j) := by
  have hlin (i : Fin 3) : ConvexOn ℝ (univ : Set V) (fun q ↦ -q i) :=
    (-(coord i).toLinearMap).convexOn convex_univ
  fin_cases j
  · exact hlin 1
  · exact hlin 2
  · have hsq : ConvexOn ℝ (univ : Set V) (fun q ↦ (q 0) ^ 2) :=
      (Even.convexOn_pow (by decide : Even (2 : ℕ))).comp_linearMap (coord 0).toLinearMap
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have hs := hsq.2 hx hy ha hb hab
    change (a * x 0 + b * y 0) ^ 2 ≤ a * (x 0) ^ 2 + b * (y 0) ^ 2 at hs
    change (a * x 0 + b * y 0) ^ 2 - (a * x 1 + b * y 1) - (a * x 2 + b * y 2) ≤
      a * ((x 0) ^ 2 - x 1 - x 2) + b * ((y 0) ^ 2 - y 1 - y 2)
    linarith only [hs]

private theorem K_zero : (0 : V) ∈ K := by simp [K]

private theorem K_eq_iInter : K = ⋂ j, {q | constraints j q ≤ 0} := by
  rw [← constraints_feasible]
  ext q
  simp [inequalityFeasible]

private theorem K_convex : Convex ℝ K := by
  rw [K_eq_iInter]
  exact convex_iInter fun j ↦ by simpa using (constraints_convex j).convex_le 0

private theorem K_closed : IsClosed K := by
  rw [K_eq_iInter]
  exact isClosed_iInter fun j ↦ isClosed_le (constraints_smooth j).continuous continuous_const

private theorem P_lipschitz : LipschitzWith 1 (bestApprox K) :=
  lipschitzWith_bestApprox ⟨0, K_zero⟩ K_closed K_convex

private theorem P_zero : bestApprox K 0 = 0 := bestApprox_eq_self_of_mem K_convex K_zero

private theorem inner_three (u v : V) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

private theorem tangent_eq : posTangentConeAt K (0 : V) = T := by
  obtain ⟨C, hC, he⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt K_convex K_zero
  refine subset_antisymm (fun d hd ↦ ?_) (fun d hd ↦ ?_)
  · have h (i : Fin 3) (hi : i = 1 ∨ i = 2) : 0 ≤ d i := by
      have h' := inner_nonneg_on_posTangentConeAt (v := EuclideanSpace.single i 1)
        (fun y hy ↦ ?_) hd
      · simpa only [EuclideanSpace.inner_single_left, conj_trivial, one_mul] using h'
      · rw [sub_zero, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
        rcases hi with rfl | rfl
        · exact hy.1
        · exact hy.2.1
    exact ⟨h 1 (Or.inl rfl), h 2 (Or.inr rfl)⟩
  · have hpos (w : V) (hw : w ∈ T) (hsum : 0 < w 1 + w 2) : w ∈ (C : Set V) := by
      let r := (w 1 + w 2) / ((w 0) ^ 2 + 1)
      have hr : 0 < r := div_pos hsum (by positivity)
      have hprod : r * (w 0) ^ 2 ≤ w 1 + w 2 := by
        calc
          _ ≤ r * ((w 0) ^ 2 + 1) := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right zero_le_one) hr.le
          _ = _ := div_mul_cancel₀ _ (by positivity)
      have hK : r • w ∈ K := by
        change 0 ≤ r * w 1 ∧ 0 ≤ r * w 2 ∧ (r * w 0) ^ 2 ≤ r * w 1 + r * w 2
        refine ⟨mul_nonneg hr.le hw.1, mul_nonneg hr.le hw.2, ?_⟩
        rw [← mul_add]
        calc
          _ = r * (r * (w 0) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hprod hr.le
      have hc : r • w ∈ (C : Set V) := by
        rw [← he]
        simpa only [sub_zero] using
          sub_mem_posTangentConeAt_of_segment_subset (K_convex.segment_subset K_zero hK)
      have hscale : r⁻¹ • (r • w) ∈ (C : Set V) :=
        C.smul_mem (inv_nonneg.mpr hr.le) hc
      rwa [inv_smul_smul₀ hr.ne'] at hscale
    rw [he]
    let b : V := EuclideanSpace.single 1 1
    have hlim : Tendsto (fun t : ℝ ↦ d + t • b) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
      have h : ContinuousAt (fun t : ℝ ↦ d + t • b) 0 := by fun_prop
      simpa only [zero_smul, add_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
    apply hC.mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have h1 : (d + t • b) 1 = d 1 + t := by simp [b, PiLp.add_apply, PiLp.smul_apply]
    have h2 : (d + t • b) 2 = d 2 := by simp [b, PiLp.add_apply, PiLp.smul_apply]
    apply hpos
    · exact ⟨by rw [h1]; exact add_nonneg hd.1 ht'.le, by rw [h2]; exact hd.2⟩
    · rw [h1, h2]
      linarith only [hd.1, hd.2, ht']

private theorem T_box :
    T = euclideanBox (![⊥, (0 : EReal), (0 : EReal)] : Fin 3 → EReal) (fun _ ↦ ⊤) := by
  ext q
  change (0 ≤ q 1 ∧ 0 ≤ q 2) ↔
    ∀ i, (![⊥, 0, 0] : Fin 3 → EReal) i ≤ (q i : EReal) ∧ (q i : EReal) ≤ ⊤
  constructor
  · rintro ⟨h₁, h₂⟩ i
    fin_cases i
    · exact ⟨bot_le, le_top⟩
    · change (0 : EReal) ≤ (q 1 : EReal) ∧ (q 1 : EReal) ≤ ⊤
      exact ⟨by exact_mod_cast h₁, le_top⟩
    · change (0 : EReal) ≤ (q 2 : EReal) ∧ (q 2 : EReal) ≤ ⊤
      exact ⟨by exact_mod_cast h₂, le_top⟩
  · intro h
    have h₁ : (0 : EReal) ≤ (q 1 : EReal) := (h 1).1
    have h₂ : (0 : EReal) ≤ (q 2 : EReal) := (h 2).1
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private theorem projection_T_second (q : V) : bestApprox T q 2 = max 0 (q 2) := by
  have hne : T.Nonempty := ⟨0, by simp [T]⟩
  rw [T_box] at hne ⊢
  rw [bestApprox_euclideanBox_apply hne]
  change clipCoordinate 0 ⊤ (q 2) = max 0 (q 2)
  by_cases h : q 2 < 0
  · simp [clipCoordinate, h, max_eq_left h.le]
  · simp [clipCoordinate, h, max_eq_right (le_of_not_gt h)]

private theorem projection_T_jacobian_second {q : V} (hq : DifferentiableAt ℝ (bestApprox T) q) :
    fderiv ℝ (bestApprox T) q (EuclideanSpace.single 1 1) 2 = 0 := by
  let a : V := EuclideanSpace.single 1 1
  have h := (coord 2).hasFDerivAt.comp_hasDerivAt 0 (hq.hasFDerivAt.hasLineDerivAt a)
  have he : (fun t : ℝ ↦ bestApprox T (q + t • a) 2) = fun _ ↦ max 0 (q 2) := by
    funext t
    rw [projection_T_second]
    simp [a, PiLp.add_apply, PiLp.smul_apply]
  have hzero : HasDerivAt (fun t : ℝ ↦ bestApprox T (q + t • a) 2) 0 0 := by
    rw [he]
    exact hasDerivAt_const 0 _
  exact h.unique hzero

private theorem limitingJacobian_T_second {A : V →L[ℝ] V}
    (hA : A ∈ limitingJacobianWithin (bestApprox T) univ 0) :
    A (EuclideanSpace.single 1 1) 2 = 0 := by
  obtain ⟨u, hu, _, hlim⟩ := hA
  let a : V := EuclideanSpace.single 1 1
  have h : Continuous (fun B : V →L[ℝ] V ↦ B a 2) :=
    (continuous_coord 2).comp (ContinuousLinearMap.apply ℝ _ a).continuous
  have ht := h.continuousAt.tendsto.comp hlim
  have hz (k : ℕ) : fderiv ℝ (bestApprox T) (u k) a 2 = 0 :=
    projection_T_jacobian_second (hu k).2
  exact tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hz k).symm))

private def Y : Set V :=
  {q | 0 < bestApprox K q 1 ∧ 0 < bestApprox K q 2 ∧ q 1 + q 2 < (q 0) ^ 2}

private theorem Y_open : IsOpen Y := by
  have hP := P_lipschitz.continuous
  exact (isOpen_lt (f := fun _ : V ↦ (0 : ℝ)) (g := fun q ↦ bestApprox K q 1) continuous_const
      ((continuous_coord 1).comp hP)).inter
    ((isOpen_lt (f := fun _ : V ↦ (0 : ℝ)) (g := fun q ↦ bestApprox K q 2) continuous_const
      ((continuous_coord 2).comp hP)).inter
      (isOpen_lt (f := fun q : V ↦ q 1 + q 2) (g := fun q : V ↦ (q 0) ^ 2)
        ((continuous_coord 1).fun_add (continuous_coord 2))
        ((continuous_coord 0).fun_pow 2)))

private theorem Y_projection_eq (s : ℝ) :
    bestApprox K (vec (s + s ^ 3) 0 0) = vec s (s ^ 2 / 2) (s ^ 2 / 2) := by
  apply (bestApprox_eq_iff ⟨0, K_zero⟩ K_closed K_convex).mpr
  refine ⟨?_, ?_⟩
  · change 0 ≤ s ^ 2 / 2 ∧ 0 ≤ s ^ 2 / 2 ∧ s ^ 2 ≤ s ^ 2 / 2 + s ^ 2 / 2
    exact ⟨by positivity, by positivity, by linarith⟩
  · intro q hq
    rw [inner_three]
    simp only [PiLp.sub_apply, vec_zero, vec_one, vec_two]
    have hle := mul_le_mul_of_nonneg_left hq.2.2 (show 0 ≤ s ^ 2 / 2 by positivity)
    have hsq := mul_nonneg (sq_nonneg s) (sq_nonneg (q 0 - s))
    nlinarith only [hle, hsq]

private theorem origin_closure_Y : (0 : V) ∈ closure Y := by
  let u (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let q (k : ℕ) := vec (u k + (u k) ^ 3) 0 0
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hq : Tendsto q atTop (𝓝 0) := by
    have h : ContinuousAt (fun s : ℝ ↦ vec (s + s ^ 3) 0 0) 0 :=
      (continuous_vec (by fun_prop) continuous_const continuous_const).continuousAt
    have hzero : vec (0 + (0 : ℝ) ^ 3) 0 0 = (0 : V) := by
      ext i
      fin_cases i <;> simp
    simpa only [q, Function.comp_def, hzero] using h.tendsto.comp hu
  apply isClosed_closure.mem_of_tendsto hq
  refine Eventually.of_forall fun k ↦ subset_closure ?_
  have h : 0 < u k := by dsimp [u]; positivity
  change 0 < bestApprox K (q k) 1 ∧ 0 < bestApprox K (q k) 2 ∧
    q k 1 + q k 2 < (q k 0) ^ 2
  simp only [q, Y_projection_eq, vec_one, vec_two, vec_zero, add_zero]
  exact ⟨by positivity, by positivity, sq_pos_of_pos (by positivity)⟩

private theorem projection_Y_diff {q : V} (hq : q ∈ Y) :
    bestApprox K q 1 - bestApprox K q 2 = q 1 - q 2 := by
  let p := bestApprox K q
  let b := vec 0 1 (-1)
  let t := min (p 1) (p 2) / 2
  have hp : p ∈ K := bestApprox_mem ⟨0, K_zero⟩ K_closed K_convex q
  have ht : 0 < t := half_pos (lt_min hq.1 hq.2.1)
  have ht1 : t ≤ p 1 := by dsimp only [t]; linarith only [min_le_left (p 1) (p 2), hq.1]
  have ht2 : t ≤ p 2 := by dsimp only [t]; linarith only [min_le_right (p 1) (p 2), hq.2.1]
  have hbplus : p + t • b ∈ K := by
    simp only [K, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, b, vec_zero, vec_one, vec_two,
      smul_eq_mul, mul_zero, mul_one, mul_neg, add_zero]
    exact ⟨by linarith only [hq.1, ht], by linarith only [ht2], by linarith only [hp.2.2]⟩
  have hbminus : p + (-t) • b ∈ K := by
    simp only [K, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, b, vec_zero, vec_one, vec_two,
      smul_eq_mul, mul_zero, mul_one, mul_neg, add_zero]
    exact ⟨by linarith only [ht1], by linarith only [hq.2.1, ht], by linarith only [hp.2.2]⟩
  have h₁ := inner_sub_bestApprox_le_zero ⟨0, K_zero⟩ K_closed K_convex q _ hbplus
  have h₂ := inner_sub_bestApprox_le_zero ⟨0, K_zero⟩ K_closed K_convex q _ hbminus
  change inner ℝ (q - p) (p + t • b - p) ≤ 0 at h₁
  change inner ℝ (q - p) (p + (-t) • b - p) ≤ 0 at h₂
  rw [add_sub_cancel_left, real_inner_smul_right] at h₁ h₂
  have hb₀ : inner ℝ (q - p) b = 0 := by
    rw [neg_mul, neg_nonpos] at h₂
    exact le_antisymm (nonpos_of_mul_nonpos_right h₁ ht) (nonneg_of_mul_nonneg_right h₂ ht)
  rw [inner_three] at hb₀
  simp only [b, vec_zero, vec_one, vec_two, PiLp.sub_apply, mul_zero, mul_one, mul_neg,
    zero_add] at hb₀
  change p 1 - p 2 = q 1 - q 2
  linarith only [hb₀]

private theorem projection_Y_sum {q : V} (hq : q ∈ Y) :
    bestApprox K q 1 + bestApprox K q 2 = (bestApprox K q 0) ^ 2 := by
  let p := bestApprox K q
  have hp : p ∈ K := bestApprox_mem ⟨0, K_zero⟩ K_closed K_convex q
  apply (le_antisymm ?_ hp.2.2)
  by_contra! hstrict
  let W : Set V := {y | 0 < y 1 ∧ 0 < y 2 ∧ (y 0) ^ 2 < y 1 + y 2}
  have hW : IsOpen W := (isOpen_lt (f := fun _ : V ↦ (0 : ℝ)) continuous_const
      (continuous_coord 1)).inter
    ((isOpen_lt (f := fun _ : V ↦ (0 : ℝ)) continuous_const (continuous_coord 2)).inter
      (isOpen_lt (f := fun y : V ↦ (y 0) ^ 2) (g := fun y : V ↦ y 1 + y 2)
        ((continuous_coord 0).fun_pow 2) ((continuous_coord 1).fun_add (continuous_coord 2))))
  have hpW : p ∈ W := ⟨hq.1, hq.2.1, hstrict⟩
  have hline : ContinuousAt (fun r : ℝ ↦ p + r • (q - p)) 0 := by fun_prop
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), p + r • (q - p) ∈ W := by
    apply hline.tendsto
    simpa only [zero_smul, add_zero] using hW.mem_nhds hpW
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨t, ht, htt⟩ := (hpos.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have ht' : 0 < t := ht
  have htK : p + t • (q - p) ∈ K := ⟨htt.1.le, htt.2.1.le, htt.2.2.le⟩
  have hb := inner_sub_bestApprox_le_zero ⟨0, K_zero⟩ K_closed K_convex q _ htK
  change inner ℝ (q - p) (p + t • (q - p) - p) ≤ 0 at hb
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hb
  have hn : q ≠ p := by
    intro h
    have hl := hq.2.2
    change q 1 + q 2 < (q 0) ^ 2 at hl
    exact (not_lt_of_ge hp.2.2) (h ▸ hl)
  exact (not_lt_of_ge hb) (mul_pos ht' (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))))

private theorem derivative_Y_conditions {q : V} (hq : q ∈ Y)
    (hd : DifferentiableAt ℝ (bestApprox K) q) :
    let d := fderiv ℝ (bestApprox K) q (EuclideanSpace.single 1 1)
    d 1 - d 2 = 1 ∧ d 1 + d 2 = 2 * bestApprox K q 0 * d 0 := by
  let a : V := EuclideanSpace.single 1 1
  have h := hd.hasFDerivAt.hasLineDerivAt a
  have hi (i : Fin 3) : HasDerivAt (fun t : ℝ ↦ bestApprox K (q + t • a) i)
      (fderiv ℝ (bestApprox K) q a i) 0 :=
    (coord i).hasFDerivAt.comp_hasDerivAt 0 h
  have hqnear : ∀ᶠ t : ℝ in 𝓝 0, q + t • a ∈ Y := by
    have hcont : ContinuousAt (fun t : ℝ ↦ q + t • a) 0 := by fun_prop
    apply hcont.tendsto
    simpa only [zero_smul, add_zero] using Y_open.mem_nhds hq
  have hlin : HasDerivAt (fun t : ℝ ↦ (q + t • a) 1 - (q + t • a) 2) 1 0 := by
    have he : (fun t : ℝ ↦ (q + t • a) 1 - (q + t • a) 2) = fun t ↦ q 1 + t - q 2 := by
      funext t
      simp [a, PiLp.add_apply, PiLp.smul_apply]
    rw [he]
    exact ((hasDerivAt_id (0 : ℝ)).const_add (q 1)).sub_const (q 2)
  refine ⟨((hi 1).sub (hi 2)).unique
    (hlin.congr_of_eventuallyEq (hqnear.mono fun _ ht ↦ projection_Y_diff ht)), ?_⟩
  have hs := ((hi 1).add (hi 2)).unique
    (((hi 0).pow 2).congr_of_eventuallyEq (hqnear.mono fun _ ht ↦ projection_Y_sum ht))
  simpa only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, zero_smul, add_zero] using hs

private theorem exists_limitingJacobian_K_second :
    ∃ A ∈ limitingJacobianWithin (bestApprox K) univ 0,
      A (EuclideanSpace.single 1 1) 2 = -(1 / 2 : ℝ) := by
  let _ : MeasurableSpace V := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  let μ := (Basis.ofVectorSpace ℝ V).addHaar
  let D : Set V := {q | DifferentiableAt ℝ (bestApprox K) q}
  have hD : Dense D := Measure.dense_of_ae (P_lipschitz.ae_differentiableAt (μ := μ))
  have hclosure : (0 : V) ∈ closure (D ∩ Y) := by
    rw [inter_comm]
    exact closure_minimal (hD.open_subset_closure_inter Y_open) isClosed_closure origin_closure_Y
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp hclosure
  let B (k : ℕ) := fderiv ℝ (bestApprox K) (v k)
  have hbound (k : ℕ) : B k ∈ closedBall 0 1 := by
    rw [mem_closedBall, dist_zero_right]
    exact norm_fderiv_le_of_lipschitz ℝ P_lipschitz
  obtain ⟨A, -, r, hr, hA⟩ := (isCompact_closedBall _ _).tendsto_subseq hbound
  refine ⟨A, ⟨v ∘ r, fun k ↦ ⟨mem_univ _, (hv (r k)).1⟩,
    hvlim.comp hr.tendsto_atTop, hA⟩, ?_⟩
  let a : V := EuclideanSpace.single 1 1
  have ha (i : Fin 3) : Tendsto (fun k ↦ B (r k) a i) atTop (𝓝 (A a i)) :=
    ((continuous_coord i).comp (ContinuousLinearMap.apply ℝ _ a).continuous).continuousAt.tendsto
      |>.comp hA
  have hp : Tendsto (fun k ↦ bestApprox K (v (r k)) 0) atTop (𝓝 (0 : ℝ)) := by
    have h := ((continuous_coord 0).comp P_lipschitz.continuous).continuousAt.tendsto.comp
      (hvlim.comp hr.tendsto_atTop)
    simpa only [Function.comp_def, P_zero, PiLp.zero_apply] using h
  have hd' (k : ℕ) := derivative_Y_conditions (hv (r k)).2 (hv (r k)).1
  have hdiff : A a 1 - A a 2 = 1 :=
    tendsto_nhds_unique ((ha 1).sub (ha 2))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hd' k).1.symm))
  have hsum : A a 1 + A a 2 = 0 := by
    have h := (hp.const_mul (2 : ℝ)).mul (ha 0)
    have he := h.congr' (Eventually.of_forall fun k ↦ (hd' k).2.symm)
    exact tendsto_nhds_unique ((ha 1).add (ha 2)) (by simpa only [mul_zero, zero_mul] using he)
  linarith only [hdiff, hsum]

/-- The limiting Jacobian inclusion in the printed **Lemma 4.6.6** of
[facchinei2003finite] can fail with the source's feasible-neighborhood CRCQ.
In this example the curved boundary contributes limiting projection Jacobians
that are absent from the projector onto the positive tangent cone at the origin. -/
theorem limitingJacobian_projection_directional_inclusion_fails_under_source_crcq :
    ∃ g : Fin 3 → V → ℝ, (∀ j, ContDiff ℝ 2 (g j)) ∧
      (∀ j, ConvexOn ℝ univ (g j)) ∧ (0 : V) ∈ inequalityFeasible g ∧
      IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) 0) ∧
      ¬ limitingJacobianWithin (bestApprox (inequalityFeasible g)) univ 0 ⊆
        limitingJacobianWithin (bouligandDerivative (bestApprox (inequalityFeasible g)) 0)
          univ 0 := by
  obtain ⟨g, hgK, hg, hcv, hc⟩ :=
    exists_equivalent_convex_inequalities_with_feasible_crcq constraints
      constraints_smooth constraints_convex
  rw [constraints_feasible] at hgK
  have hzero : (0 : V) ∈ inequalityFeasible g := by rw [hgK]; exact K_zero
  refine ⟨g, hg, hcv, hzero, hc _ ?_, ?_⟩
  · rw [hgK]
    exact bestApprox_mem ⟨0, K_zero⟩ K_closed K_convex 0
  rw [hgK]
  have hD := hasBouligandDerivativeAt_bestApprox_of_mem K_closed K_convex K_zero
  rw [tangent_eq] at hD
  rw [hD.bouligandDerivative_eq]
  obtain ⟨A, hA, hval⟩ := exists_limitingJacobian_K_second
  intro hincl
  have he := limitingJacobian_T_second (hincl hA)
  linarith only [he, hval]

end FacchineiPang.Chapter04
