/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ExtremeMultiplierSupport
import Numlib.Optimization.Constrained.MultiplierLimits
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.ProjectionQualification
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.DirectionalStability

/-!
# Extreme critical maps can be R₀ at an unstable VI solution

Source: [facchinei2003finite], Volume I, Theorem 5.3.14(d)–(e).
-/

open AffineVI Constrained ContinuousLinearMap ConvexAnalysis Filter InnerProductSpace
open Metric Optimization Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev I := Fin 3 ⊕ Bool
private abbrev M := EuclideanSpace ℝ I

private noncomputable def e (i : Fin 4) : E := EuclideanSpace.single i 1
private noncomputable def X (i : Fin 4) : E →L[ℝ] ℝ := EuclideanSpace.proj i
private def k : Bool → Fin 4
  | false => 1
  | true => 2

private theorem inner_e (i : Fin 4) (x : E) : ⟪e i, x⟫ = x i := by
  rw [e, real_inner_comm, EuclideanSpace.inner_single_right]
  simp

private noncomputable def S (b : Bool) : E →L[ℝ] ℝ := X 0 + 2 • X (k b)
private noncomputable def a (b : Bool) : E := e 0 + (2 : ℝ) • e (k b)

private theorem S_apply (b : Bool) (x : E) : S b x = x 0 + 2 * x (k b) := by
  simp only [S, add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rfl

private theorem inner_a (b : Bool) (x : E) : ⟪a b, x⟫ = S b x := by
  rw [a, inner_add_left, real_inner_smul_left, inner_e, inner_e, S_apply]

private def h (i : Fin 0) : E →ᵃ[ℝ] ℝ := i.elim0

private noncomputable def g : I → E → ℝ
  | Sum.inl i => fun x => -x i.castSucc
  | Sum.inr b => fun x => (S b x) ^ 2 / 2 - x 3

local notation "K" => feasible (fun i => (h i : E → ℝ)) g

private noncomputable def A : E →L[ℝ] E :=
  ((-X 0 + X 1 + X 2).smulRight (e 0)) +
    ((-X 0 + X 1).smulRight (e 1)) + ((-X 0 + X 2).smulRight (e 2))

private theorem A_apply (x : E) :
    A x = (-x 0 + x 1 + x 2) • e 0 + (-x 0 + x 1) • e 1 + (-x 0 + x 2) • e 2 := rfl

private noncomputable def F (x : E) : E := e 3 + A x

private theorem F_smooth : ContDiff ℝ 1 F := contDiff_const.add A.contDiff

private theorem g_smooth (j : I) : ContDiff ℝ 2 (g j) := by
  cases j with
  | inl i => exact (X i.castSucc).contDiff.neg
  | inr b => exact (((S b).contDiff.pow 2).div_const 2).sub (X 3).contDiff

private theorem g_convex (j : I) : ConvexOn ℝ univ (g j) := by
  cases j with
  | inl i => exact (-(X i.castSucc)).toLinearMap.convexOn convex_univ
  | inr b =>
    refine ⟨convex_univ, fun x _ y _ u v hu hv huv => ?_⟩
    change (S b (u • x + v • y)) ^ 2 / 2 - (X 3) (u • x + v • y) ≤ _
    simp only [map_add, map_smul, smul_eq_mul, g]
    have he := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (S b x - S b y))
    have hquad : (u * S b x + v * S b y) ^ 2 +
        (u * v) * (S b x - S b y) ^ 2 =
        (u + v) * (u * S b x ^ 2 + v * S b y ^ 2) := by ring
    rw [huv, one_mul] at hquad
    change _ ≤ u * ((S b x) ^ 2 / 2 - (X 3) x) + v * ((S b y) ^ 2 / 2 - (X 3) y)
    linarith only [he, hquad]

private theorem g_gradient (j : I) (x : E) :
    gradient (g j) x = Sum.elim (fun i : Fin 3 => -e i.castSucc)
      (fun b => S b x • a b - e 3) j := by
  apply (toDual ℝ E).injective
  ext v
  rw [toDual_gradient, toDual_apply_apply]
  cases j with
  | inl i =>
    have hD := ((X i.castSucc).hasFDerivAt (x := x)).neg
    rw [show g (Sum.inl i) = -⇑(X i.castSucc) from rfl, hD.fderiv]
    simp [inner_neg_left, inner_e, X]
  | inr b =>
    have hD := ((((S b).hasFDerivAt (x := x)).pow 2).mul_const (1 / 2 : ℝ)).sub
      ((X 3).hasFDerivAt (x := x))
    have he : g (Sum.inr b) = fun y => (S b y) ^ 2 * (1 / 2) - (X 3) y := by
      funext y
      change (S b y) ^ 2 / 2 - (X 3) y = _
      ring
    change HasFDerivAt (fun y => (S b y) ^ 2 * (1 / 2) - (X 3) y) _ x at hD
    rw [he, hD.fderiv]
    simp only [Sum.elim_inr, inner_sub_left, real_inner_smul_left, inner_a, inner_e, sub_apply,
      smul_apply, smul_eq_mul, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
    change 1 / 2 * (2 * S b x * S b v) - v 3 = _
    ring

private theorem g_zero (j : I) : g j 0 = 0 := by cases j <;> simp [g]

private theorem zero_feasible : (0 : E) ∈ K :=
  mem_feasible.mpr ⟨fun i => i.elim0, fun j => (g_zero j).le⟩

private noncomputable def strictDirection : E := e 0 + e 1 + e 2 + e 3

private theorem origin_mfcq : IsMFCQPoint (fun i => (h i : E → ℝ)) g 0 := by
  refine isMFCQPoint_iff_direction.mpr
    ⟨zero_feasible, linearIndependent_empty_type, strictDirection, fun i => i.elim0,
      fun j _ => ?_⟩
  rw [← inner_gradient_left, g_gradient]
  cases j with
  | inl i =>
    rw [Sum.elim_inl, inner_neg_left, inner_e]
    fin_cases i <;> simp [strictDirection, e]
  | inr b =>
    simp only [Sum.elim_inr, map_zero, zero_smul, zero_sub, inner_neg_left, inner_e]
    simp [strictDirection, e]

private theorem zero_active : activeSet g (0 : E) = univ := by
  ext j
  simp [mem_activeSet, g_zero]

private noncomputable def curve (s : ℝ) : E := s • e 0 + (s ^ 2 / 2) • e 3
private noncomputable def mix : I → ℝ := Sum.elim (fun _ => 0) (fun _ => 1 / 2)

private theorem curve_coord (s : ℝ) :
    curve s 0 = s ∧ curve s 1 = 0 ∧ curve s 2 = 0 ∧ curve s 3 = s ^ 2 / 2 := by
  simp [curve, e]

private theorem g_curve (s : ℝ) (j : I) :
    g j (curve s) = Sum.elim (fun i : Fin 3 => -curve s i.castSucc) (fun _ => 0) j := by
  cases j with
  | inl i => rfl
  | inr b =>
    obtain ⟨hs0, hs1, hs2, hs3⟩ := curve_coord s
    cases b <;> simp [g, S_apply, k, hs0, hs1, hs2, hs3]

private theorem curve_kkt {s : ℝ} (hs : 0 ≤ s) :
    IsVIKKTPoint F (fun i => (h i : E → ℝ)) g (curve s) (fun i => i.elim0) mix := by
  rw [isVIKKTPoint_iff]
  have hx := curve_coord s
  refine ⟨mem_feasible.mpr ⟨fun i => i.elim0, fun j => ?_⟩, ?_, fun j => ?_, fun j => ?_⟩
  · rw [g_curve]
    rcases j with i | b
    · fin_cases i
      · exact neg_nonpos.mpr (hx.1.symm ▸ hs)
      · change -(curve s 1) ≤ 0
        rw [hx.2.1, neg_zero]
      · change -(curve s 2) ≤ 0
        rw [hx.2.2.1, neg_zero]
    · exact le_rfl
  · obtain ⟨hx0, hx1, hx2, _⟩ := hx
    simp only [vectorLagrangian, F, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero, Fintype.sum_sum_type, mix, Sum.elim_inl, Sum.elim_inr, zero_smul,
      Finset.sum_const_zero, Fintype.sum_bool, g_gradient, S_apply, k, hx0, hx1, hx2, mul_zero,
      A_apply, a]
    module
  · rcases j with i | b <;> norm_num [mix]
  · rw [g_curve]
    cases j <;> simp [mix]

private theorem curve_sol {s : ℝ} (hs : 0 ≤ s) :
    IsVariationalInequalitySolution F 0 0 K (curve s) :=
  (curve_kkt hs).isVariationalInequalitySolution_of_affine
    g_convex (fun j => (g_smooth j).differentiable (by decide) _)

private theorem origin_sol : IsVariationalInequalitySolution F 0 0 K 0 := by
  simpa only [curve, zero_smul, zero_pow two_ne_zero, zero_div, add_zero] using
    (curve_sol (s := 0) le_rfl)

private theorem not_stable : ¬ IsVIStableSolution K F 0 := by
  rintro ⟨⟨_, c, _, R, hR, ε, hε, hpert⟩, _⟩
  have hc : ContinuousAt curve (0 : ℝ) := by unfold curve; fun_prop
  have ht : Tendsto curve (𝓝[>] (0 : ℝ)) (𝓝 (0 : E)) := by
    have hv : curve 0 = 0 := by simp [curve]
    rw [← hv]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hn : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨s, hball, hs⟩ := ((ht.eventually (show ∀ᶠ w in 𝓝 (0 : E), w ∈ ball 0 R
    from ball_mem_nhds 0 hR)).and eventually_mem_nhdsWithin).exists
  have hs' : 0 < s := hs
  have hnorm := hpert F F_smooth.continuous
    (fun _ _ => by simpa only [sub_self, norm_zero] using hε) (curve s) hball (curve_sol hs'.le)
  simp only [sub_zero, sub_self, norm_zero, mul_zero, norm_le_zero_iff] at hnorm
  exact hs'.ne' ((curve_coord s).1.symm.trans (congrArg (fun x : E => x 0) hnorm))

private def C : PointedCone ℝ E where
  carrier := {x | (∀ i : Fin 3, 0 ≤ x i.castSucc) ∧ x 3 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx3⟩ ⟨hy, hy3⟩
    exact ⟨fun i => add_nonneg (hx i) (hy i), by change x 3 + y 3 = 0; rw [hx3, hy3, add_zero]⟩
  smul_mem' r x hx := by
    obtain ⟨hp, hz⟩ := hx
    exact ⟨fun i => mul_nonneg r.2 (hp i), by change (r : ℝ) * x 3 = 0; rw [hz, mul_zero]⟩

private theorem C_closed : IsClosed (C : Set E) := by
  have hC : (C : Set E) =
      (⋂ i : Fin 3, {x : E | 0 ≤ x i.castSucc}) ∩ {x | x 3 = 0} := by
    ext x
    change ((∀ i : Fin 3, 0 ≤ x i.castSucc) ∧ x 3 = 0) ↔ _
    simp
  rw [hC]
  have hnon : IsClosed (⋂ i : Fin 3, {x : E | 0 ≤ x i.castSucc}) :=
    isClosed_iInter fun i : Fin 3 =>
      isClosed_le (continuous_const (y := (0 : ℝ))) (X i.castSucc).continuous
  exact hnon.inter (isClosed_eq (X 3).continuous continuous_const)

private theorem critical_eq : criticalConeAt K 0 (-F 0) = (C : Set E) := by
  have hab := origin_mfcq.isAbadiePoint
    (fun i => i.elim0) (fun j => (g_smooth j).contDiffAt.differentiableAt (by decide))
  have hf : F (0 : E) = e 3 := by simp [F]
  have hp (x : E) : ⟪x, -F 0⟫ = -x 3 := by
    rw [hf, inner_neg_right, real_inner_comm (e 3) x, inner_e]
  have hlin (j : I) (x : E) : fderiv ℝ (g j) 0 x =
      Sum.elim (fun i : Fin 3 => -x i.castSucc) (fun _ => -x 3) j := by
    rw [← inner_gradient_left, g_gradient]
    cases j <;> simp [inner_neg_left, inner_e]
  ext x
  rw [mem_criticalConeAt, hab.2, mem_linearizationCone_iff, hp, neg_eq_zero, zero_active]
  simp only [hlin, mem_univ, forall_true_left]
  change ((_ ∧ _) ∧ x 3 = 0) ↔ (∀ i : Fin 3, 0 ≤ x i.castSucc) ∧ x 3 = 0
  constructor
  · rintro ⟨⟨_, hx⟩, hz⟩
    exact ⟨fun i => neg_nonpos.mp (hx (Sum.inl i)), hz⟩
  · rintro ⟨hx, hz⟩
    refine ⟨⟨fun i => i.elim0, ?_⟩, hz⟩
    rintro (i | b)
    · exact neg_nonpos.mpr (hx i)
    · change -x 3 ≤ 0
      rw [hz, neg_zero]

private abbrev Weight := (Fin 0 → ℝ) × (I → ℝ)

private def baseMultipliers : Set Weight :=
  {l | IsVIKKTPoint F (fun i => (h i : E → ℝ)) g 0 l.1 l.2}

private theorem stationarity_at_zero (q : Weight) :
    vectorLagrangian F (fun i => (h i : E → ℝ)) g 0 q.1 q.2 =
      (1 - q.2 (Sum.inr false) - q.2 (Sum.inr true)) • e 3 -
        (q.2 (Sum.inl 0) • e 0 + q.2 (Sum.inl 1) • e 1 + q.2 (Sum.inl 2) • e 2) := by
  simp only [vectorLagrangian, F, map_zero, add_zero, Finset.univ_eq_empty, Finset.sum_empty,
    Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_bool, g_gradient, Sum.elim_inl,
    Sum.elim_inr, zero_smul, zero_sub]
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [e]
  · simp [e]
  · simp [e]
  · simp [e]
    ring

private theorem mem_baseMultipliers (q : Weight) :
    q ∈ baseMultipliers ↔
      (∀ i : Fin 3, q.2 (Sum.inl i) = 0) ∧ (∀ b : Bool, 0 ≤ q.2 (Sum.inr b)) ∧
        q.2 (Sum.inr false) + q.2 (Sum.inr true) = 1 := by
  change IsVIKKTPoint F (fun i => (h i : E → ℝ)) g 0 q.1 q.2 ↔ _
  rw [isVIKKTPoint_iff, and_iff_right zero_feasible, stationarity_at_zero]
  constructor
  · rintro ⟨hq, hn, _⟩
    refine ⟨fun i => ?_, fun b => hn (Sum.inr b), ?_⟩
    · have he := congrArg (fun x : E => x i.castSucc) hq
      fin_cases i <;> simpa [e] using he
    · have he := congrArg (fun x : E => x 3) hq
      simp [e] at he
      linarith
  · rintro ⟨hq, hn, he⟩
    refine ⟨?_, fun j => ?_, fun j => by simp only [g_zero, mul_zero]⟩
    · rw [hq 0, hq 1, hq 2, show 1 - q.2 (Sum.inr false) - q.2 (Sum.inr true) = 0 by
        linarith only [he]]
      simp
    · cases j with
      | inl i => rw [hq i]
      | inr b => exact hn b

private noncomputable def endpoint (b : Bool) : Weight :=
  (fun i => i.elim0, Sum.elim (fun _ => 0) (fun j => if j = b then 1 else 0))

private theorem endpoint_mem (b : Bool) : endpoint b ∈ baseMultipliers := by
  apply (mem_baseMultipliers _).mpr
  cases b <;> simp [endpoint]

private theorem mem_extreme_iff (q : Weight) :
    q ∈ baseMultipliers.extremePoints ℝ ↔ ∃ b : Bool, q = endpoint b := by
  constructor
  · intro hq
    obtain ⟨hl, _, hs⟩ := (mem_baseMultipliers q).mp hq.1
    have hcase (b : Bool) (h1 : q.2 (Sum.inr b) = 1) : q = endpoint b := by
      apply Prod.ext
      · funext i
        exact i.elim0
      · funext j
        rcases j with j | j
        · exact hl j
        · cases b <;> cases j <;> simp [endpoint] <;> linarith only [h1, hs]
    have hb (b : Bool) : 0 ≤ q.2 (Sum.inr b) := ((mem_baseMultipliers q).mp hq.1).2.1 b
    by_cases h₀ : q.2 (Sum.inr false) = 1
    · exact ⟨false, hcase false h₀⟩
    by_cases h₁ : q.2 (Sum.inr true) = 1
    · exact ⟨true, hcase true h₁⟩
    have hp₀ : 0 < q.2 (Sum.inr false) := by
      exact (hb false).lt_of_ne (fun he => h₁ (by linarith only [he, hs]))
    have hp₁ : 0 < q.2 (Sum.inr true) := by
      exact (hb true).lt_of_ne (fun he => h₀ (by linarith only [he, hs]))
    have hseg : q ∈ openSegment ℝ (endpoint false) (endpoint true) := by
      refine ⟨q.2 (Sum.inr false), q.2 (Sum.inr true), hp₀, hp₁, hs, ?_⟩
      apply Prod.ext
      · funext i
        exact i.elim0
      · funext j
        rcases j with i | b
        · simp [endpoint, hl]
        · cases b <;> simp [endpoint]
    exact ⟨false, (hq.2 (endpoint_mem false) (endpoint_mem true) hseg).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨endpoint_mem b, fun u hu v hv hseg => ?_⟩
    obtain ⟨s, t, hs, ht, hst, he⟩ := hseg
    obtain ⟨hul, hupos, hus⟩ := (mem_baseMultipliers u).mp hu
    obtain ⟨hvl, hvpos, hvs⟩ := (mem_baseMultipliers v).mp hv
    have hn : u.2 (Sum.inr (!b)) = 0 := by
      have hc := congrArg (fun l : Weight => l.2 (Sum.inr (!b))) he
      have hb : (endpoint b).2 (Sum.inr (!b)) = 0 := by cases b <;> simp [endpoint]
      change s * u.2 (Sum.inr (!b)) + t * v.2 (Sum.inr (!b)) = _ at hc
      rw [hb] at hc
      have hp := mul_nonneg ht.le (hvpos (!b))
      have hnon := mul_nonneg hs.le (hupos (!b))
      exact (mul_eq_zero.mp (show s * u.2 (Sum.inr (!b)) = 0 by
        linarith only [hc, hp, hnon])).resolve_left hs.ne'
    apply Prod.ext
    · funext i
      exact i.elim0
    · funext j
      rcases j with j | j
      · exact hul j
      · cases b <;> cases j <;> simp [endpoint] <;>
          simp only [Bool.not_false, Bool.not_true] at hn <;> linarith only [hn, hus]

private noncomputable def B (b : Bool) : E →L[ℝ] E := A + (S b).smulRight (a b)

private theorem endpoint_jacobian (b : Bool) :
    fderiv ℝ (fun x => vectorLagrangian F (fun i => (h i : E → ℝ)) g x
      (endpoint b).1 (endpoint b).2) 0 = B b := by
  have he : (fun x => vectorLagrangian F (fun i => (h i : E → ℝ)) g x
      (endpoint b).1 (endpoint b).2) = B b := by
    funext x
    cases b <;>
      simp [vectorLagrangian, F, endpoint, Fintype.sum_sum_type, g_gradient, B] <;> abel
  rw [he, (B b).hasFDerivAt.fderiv]

private theorem B_quadratic (b : Bool) (x : E) :
    ⟪B b x, x⟫ =
      x 1 ^ 2 + x 2 ^ 2 + 4 * x 0 * x (k b) + 4 * x (k b) ^ 2 := by
  simp only [B, add_apply, smulRight_apply, A_apply, inner_add_left, real_inner_smul_left, inner_a,
    inner_e, S_apply]
  ring

private theorem C_nonnegative {x : E} (hx : x ∈ C) (j : Fin 3) : 0 ≤ x j.castSucc :=
  hx.1 j

private theorem B_copositive (b : Bool) : (B b).toLinearMap.IsCopositiveOn (C : Set E) := by
  intro x hx
  change 0 ≤ ⟪B b x, x⟫
  rw [B_quadratic]
  have hx0 : 0 ≤ x 0 := C_nonnegative hx 0
  have hk : 0 ≤ x (k b) := by
    cases b
    · exact C_nonnegative hx 1
    · exact C_nonnegative hx 2
  positivity

private theorem axis_mem (i : Fin 3) : e i.castSucc ∈ C := by
  change (∀ j : Fin 3, 0 ≤ e i.castSucc j.castSucc) ∧ e i.castSucc 3 = 0
  fin_cases i <;> simp only [e] <;> constructor <;> first | (intro j; fin_cases j <;> simp) | simp

private theorem B_RZero (b : Bool) : IsRZero (C : Set E) (B b).toLinearMap := by
  rw [IsRZero, kernel_eq_cpKernel C C_closed]
  ext x
  constructor
  · intro hx
    obtain ⟨hxC, hxdual, hzero⟩ := Complementarity.isSolution_iff.mp hx
    have hx0 : 0 ≤ x 0 := C_nonnegative hxC 0
    have hx3 : x 3 = 0 := hxC.2
    have hk : 0 ≤ x (k b) := by
      cases b
      · exact C_nonnegative hxC 1
      · exact C_nonnegative hxC 2
    change ⟪x, B b x⟫ = 0 at hzero
    rw [real_inner_comm (B b x) x, B_quadratic] at hzero
    have hcross := mul_nonneg hx0 hk
    have hx1 : x 1 = 0 := by nlinarith only [hzero, hcross, sq_nonneg (x 2), sq_nonneg (x (k b))]
    have hx2 : x 2 = 0 := by nlinarith only [hzero, hcross, sq_nonneg (x 1), sq_nonneg (x (k b))]
    have hle : x 0 ≤ 0 := by
      cases b
      · have hb := PointedCone.mem_dual.mp hxdual (axis_mem 2)
        change 0 ≤ ⟪e 2, B false x⟫ at hb
        rw [inner_e] at hb
        simpa [B, A_apply, S_apply, a, k, e, hx1, hx2, neg_nonneg] using hb
      · have hb := PointedCone.mem_dual.mp hxdual (axis_mem 1)
        change 0 ≤ ⟪e 1, B true x⟫ at hb
        rw [inner_e] at hb
        simpa [B, A_apply, S_apply, a, k, e, hx1, hx2, neg_nonneg] using hb
    have hx0' := le_antisymm hle hx0
    rw [mem_singleton_iff]
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hx0'
    · exact hx1
    · exact hx2
    · exact hx3
  · rintro rfl
    exact Complementarity.isSolution_iff.mpr ⟨C.zero_mem, by simp, by simp⟩

private theorem g_near_smooth (j : I) : ContDiffAt ℝ 1 (g j) 0 :=
  ((g_smooth j).of_le (by decide)).contDiffAt

private theorem K_eq : K = ⋂ j, {x | g j x ≤ 0} := by
  ext x
  rw [mem_feasible]
  simp

private theorem projection_zero : bestApprox K (-F 0) = 0 := by
  have hcl : IsClosed K := by
    rw [K_eq]
    exact isClosed_iInter fun j => isClosed_le (g_smooth j).continuous continuous_const
  have hcv : Convex ℝ K := by
    rw [K_eq]
    exact convex_iInter fun j => by simpa using (g_convex j).convex_le 0
  refine (bestApprox_eq_iff ⟨0, zero_feasible⟩ hcl hcv).mpr ⟨zero_feasible, fun y hy => ?_⟩
  have hs := (isVariationalInequalitySolution_zero_zero_iff.mp origin_sol).2 y hy
  simpa only [sub_zero, inner_neg_left, neg_nonpos] using hs

private theorem origin_projection_sbcq :
    FacchineiPang.Chapter04.HasProjectionSBCQAt h g (-F 0) := by
  have hcl : IsClosed K := by
    rw [K_eq]
    exact isClosed_iInter fun j => isClosed_le (g_smooth j).continuous continuous_const
  have hcv : Convex ℝ K := by
    rw [K_eq]
    exact convex_iInter fun j => by simpa using (g_convex j).convex_le 0
  apply FacchineiPang.Chapter04.hasProjectionSBCQAt_of_mfcq ⟨0, zero_feasible⟩ hcl hcv
  · rw [projection_zero]
    exact origin_mfcq
  · exact fun i => i.elim0
  · rw [projection_zero]
    exact g_near_smooth

/-- The implication (d) to (e) in **Theorem 5.3.14** of [facchinei2003finite]
fails for a smooth convex epigraph VI. The two extreme critical maps are
copositive and R₀, while a curve of exact solutions passes through the base. -/
theorem theorem_5_3_14_d_implies_e_counterexample :
    ∃ (G : I → E → ℝ) (f : E → E) (H : Fin 0 → E →ᵃ[ℝ] ℝ),
      (∀ j, ContDiff ℝ 2 (G j) ∧ ConvexOn ℝ univ (G j)) ∧ ContDiff ℝ 1 f ∧
      IsMFCQPoint (fun i => (H i : E → ℝ)) G 0 ∧
      HasFixedVISBCQAt f (fun i => (H i : E → ℝ)) G 0 ∧
      FacchineiPang.Chapter04.HasProjectionSBCQAt H G (-f 0) ∧
      let K₀ := feasible (fun i => (H i : E → ℝ)) G
      let W : Set Weight := {l | IsVIKKTPoint f (fun i => (H i : E → ℝ)) G 0 l.1 l.2}
      let C₀ := criticalConeAt K₀ 0 (-f 0)
      (W.extremePoints ℝ).Nonempty ∧
        (∀ l ∈ W.extremePoints ℝ,
          let L := (fderiv ℝ (fun x =>
            vectorLagrangian f (fun i => (H i : E → ℝ)) G x l.1 l.2) 0).toLinearMap
          L.IsCopositiveOn C₀ ∧ IsRZero C₀ L) ∧
        ¬ IsVIStableSolution K₀ f 0 := by
  refine ⟨g, F, h, fun j => ⟨g_smooth j, g_convex j⟩, F_smooth, origin_mfcq,
    origin_mfcq.hasFixedVISBCQAt origin_sol (fun i => i.elim0) g_near_smooth
      F_smooth.continuous.continuousWithinAt, origin_projection_sbcq,
    ⟨endpoint false, (mem_extreme_iff _).mpr ⟨false, rfl⟩⟩, ?_, not_stable⟩
  intro l hl
  obtain ⟨b, rfl⟩ := (mem_extreme_iff l).mp hl
  dsimp only
  rw [endpoint_jacobian, critical_eq]
  exact ⟨B_copositive b, B_RZero b⟩

end FacchineiPang.Chapter05
