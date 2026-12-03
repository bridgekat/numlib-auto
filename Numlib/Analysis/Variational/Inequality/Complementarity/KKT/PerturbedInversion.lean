/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Inverse
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.ClarkeStability
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability

/-!
# Inverting shifted mixed complementarity systems
-/

open Metric Numlib.Optimization Set Topology

namespace Complementarity.KKT

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

local notation "X" => EuclideanSpace ℝ (κ ⊕ ι)
local notation "U" => EuclideanSpace ℝ κ
local notation "V" => EuclideanSpace ℝ ι
local notation "L" => (κ ⊕ (κ ⊕ ι))
local notation "Y" => EuclideanSpace ℝ (L ⊕ ι)
local notation "Z" => EuclideanSpace ℝ L

private noncomputable def vectorRows {j E : Type*} [Fintype j]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (B : j → E →L[ℝ] ℝ) :
    E →L[ℝ] EuclideanSpace ℝ j :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : j => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi B)

private noncomputable def state : Y →L[ℝ] X :=
  vectorRows (Sum.elim (fun i => EuclideanSpace.proj (Sum.inl (Sum.inl i)))
    (fun i => EuclideanSpace.proj (Sum.inr i)))

private noncomputable def shift : Y →L[ℝ] X :=
  vectorRows (fun i => EuclideanSpace.proj (Sum.inl (Sum.inr i)))

private noncomputable def packed : (X × X) →L[ℝ] Y :=
  vectorRows (Sum.elim (Sum.elim
    (fun i => (EuclideanSpace.proj (Sum.inl i)).comp (ContinuousLinearMap.fst ℝ X X))
    (fun i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ X X)))
    (fun i => (EuclideanSpace.proj (Sum.inr i)).comp (ContinuousLinearMap.fst ℝ X X)))

private theorem state_packed (x q : X) : state (packed (x, q)) = x := by
  ext i
  cases i <;> rfl

private theorem shift_packed (x q : X) : shift (packed (x, q)) = q := rfl

private theorem eq_of_state_eq_of_shift_eq {y y' : Y}
    (hs : state y = state y') (hq : shift y = shift y') : y = y' := by
  ext j
  rcases j with (i | i)
  · rcases i with (i | i)
    · exact congrArg (fun v : X => v (Sum.inl i)) hs
    · exact congrArg (fun v : X => v i) hq
  · exact congrArg (fun v : X => v (Sum.inr i)) hs

/-- Add the free coordinates of a constant field perturbation to the free equations. -/
noncomputable def shiftFree (G : X → U) (q : X) (x : X) : U :=
  G x + WithLp.toLp 2 (fun i => q (Sum.inl i))

/-- Add the constrained coordinates of a constant field perturbation to the slacks. -/
noncomputable def shiftSlack (H : X → V) (q : X) (x : X) : V :=
  H x + WithLp.toLp 2 (fun i => q (Sum.inr i))

private noncomputable def liftedFree (G : X → U) (y : Y) : Z :=
  WithLp.toLp 2 (Sum.elim (fun i => shiftFree G (shift y) (state y) i) (fun i => shift y i))

private noncomputable def liftedSlack (H : X → V) (y : Y) : V :=
  shiftSlack H (shift y) (state y)

private theorem contDiff_liftedFree {G : X → U} (hG : ContDiff ℝ 1 G) :
    ContDiff ℝ 1 (liftedFree G) := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  cases i with
  | inl i =>
      exact ((EuclideanSpace.proj i).contDiff.comp (hG.comp state.contDiff)).add
        ((EuclideanSpace.proj (Sum.inl i) : X →L[ℝ] ℝ).contDiff.comp
          (shift : Y →L[ℝ] X).contDiff)
  | inr i =>
      exact (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp (shift : Y →L[ℝ] X).contDiff

private theorem contDiff_liftedSlack {H : X → V} (hH : ContDiff ℝ 1 H) :
    ContDiff ℝ 1 (liftedSlack H) := by
  apply ContDiff.add (hH.comp state.contDiff)
  exact (vectorRows (fun i => (EuclideanSpace.proj (Sum.inr i)).comp shift) : Y →L[ℝ] V).contDiff

private theorem liftedFree_fderiv {G : X → U} (hG : ContDiff ℝ 1 G) (y v : Y) (i : L) :
    fderiv ℝ (liftedFree G) y v i =
      Sum.elim (fun j => fderiv ℝ G (state y) (state v) j + shift v (Sum.inl j))
        (fun j => shift v j) i := by
  have hA := ((EuclideanSpace.proj i).hasFDerivAt.comp y
    ((contDiff_liftedFree hG).differentiable one_ne_zero y).hasFDerivAt).fderiv
  change (EuclideanSpace.proj i ∘L fderiv ℝ (liftedFree G) y) v = _
  rw [← hA]
  cases i with
  | inl j =>
      have h₁ := ((EuclideanSpace.proj j).hasFDerivAt.comp y
        ((hG.differentiable one_ne_zero (state y)).hasFDerivAt.comp y state.hasFDerivAt))
      have h₂ := ((EuclideanSpace.proj (Sum.inl j)).comp (shift : Y →L[ℝ] X)).hasFDerivAt
        (x := y)
      exact congrArg (fun A : Y →L[ℝ] ℝ => A v) (h₁.add h₂).fderiv
  | inr j =>
      exact congrArg (fun A : Y →L[ℝ] ℝ => A v)
        (((EuclideanSpace.proj j).comp (shift : Y →L[ℝ] X)).hasFDerivAt (x := y)).fderiv

private theorem liftedSlack_fderiv {H : X → V} (hH : ContDiff ℝ 1 H) (y v : Y) (i : ι) :
    fderiv ℝ (liftedSlack H) y v i =
      fderiv ℝ H (state y) (state v) i + shift v (Sum.inr i) := by
  have h := ((hH.differentiable one_ne_zero (state y)).hasFDerivAt.comp y state.hasFDerivAt).add
    ((vectorRows (fun i => (EuclideanSpace.proj (Sum.inr i)).comp shift) :
      Y →L[ℝ] V).hasFDerivAt (x := y))
  exact congrArg (fun A : Y →L[ℝ] V => A v i) h.fderiv

private theorem injective_of_model_isUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (hA : IsUnit A) :
    Function.Injective A :=
  LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp
    (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mp hA))

private theorem injective_lifted_model {G : X → U} {H : X → V}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) (x : X)
    (hUnits : ∀ A ∈ fischerBurmeisterModels G H x, IsUnit A)
    {J : Y →L[ℝ] Y}
    (hJ : J ∈ fischerBurmeisterModels (liftedFree G) (liftedSlack H) (packed (x, 0))) :
    Function.Injective J := by
  set y : Y := packed (x, 0)
  have hxy : state y = x := state_packed x 0
  have hqy : shift y = 0 := shift_packed x 0
  obtain ⟨w, hw, hFree, hSlack⟩ := hJ
  let A := weightedJacobian G H x w
  have hModel : A ∈ fischerBurmeisterModels G H x := by
    refine ⟨w, fun i => ?_, fun i v => rfl, fun i v => rfl⟩
    have he : (y (Sum.inr i), liftedSlack H y i) = (x (Sum.inr i), H x i) := by
      change (state y (Sum.inr i), H (state y) i + shift y (Sum.inr i)) = _
      rw [hxy, hqy]
      simp
    exact he ▸ hw i
  intro v u huv
  have hq : shift v = shift u := by
    ext i
    have he := congrArg (fun z : Y => z (Sum.inl (Sum.inr i))) huv
    simpa only [hFree, liftedFree_fderiv hG, Sum.elim_inr] using he
  refine eq_of_state_eq_of_shift_eq ((injective_of_model_isUnit A (hUnits A hModel)) ?_) hq
  ext i
  cases i with
  | inl i =>
    have he := congrArg (fun z : Y => z (Sum.inl (Sum.inl i))) huv
    simp only [hFree, liftedFree_fderiv hG, Sum.elim_inl, hxy, hq, add_left_inj] at he
    exact he
  | inr i =>
    have he := congrArg (fun z : Y => z (Sum.inr i)) huv
    simp only [hSlack, liftedSlack_fderiv hH, hxy, hq] at he
    change (w i).1 * v (Sum.inr i) + (w i).2 * fderiv ℝ H x (state v) i =
      (w i).1 * u (Sum.inr i) + (w i).2 * fderiv ℝ H x (state u) i
    linarith only [he]

private theorem liftedResidual_packed_eq_iff (G : X → U) (H : X → V) (x q : X) :
    mixedFischerBurmeisterResidual (liftedFree G) (liftedSlack H) (packed (x, q)) =
      packed (0, q) ↔ mixedFischerBurmeisterResidual (shiftFree G q) (shiftSlack H q) x = 0 := by
  have hState : state (mixedFischerBurmeisterResidual (liftedFree G) (liftedSlack H)
      (packed (x, q))) = mixedFischerBurmeisterResidual (shiftFree G q) (shiftSlack H q) x := by
    ext i
    cases i with
    | inl i =>
      change shiftFree G (shift (packed (x, q))) (state (packed (x, q))) i = _
      rw [state_packed, shift_packed]
      rfl
    | inr i =>
      change fischerBurmeister (state (packed (x, q)) (Sum.inr i))
        (shiftSlack H (shift (packed (x, q))) (state (packed (x, q))) i) = _
      rw [state_packed, shift_packed]
      rfl
  constructor
  · intro h
    exact hState.symm.trans ((congrArg state h).trans (state_packed 0 q))
  · intro h
    apply eq_of_state_eq_of_shift_eq
    · exact hState.trans (h.trans (state_packed 0 q).symm)
    · change shift (packed (x, q)) = shift (packed (0, q))
      rw [shift_packed, shift_packed]

/-- Nonsingularity of the model at a zero of the mixed residual gives
nearby solutions under all small constant field shifts, with a pairwise
Lipschitz estimate in the shifts. -/
theorem exists_local_mixed_shift_solutions_of_model_units {G : X → U} {H : X → V}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) (a : X)
    (ha : mixedFischerBurmeisterResidual G H a = 0)
    (hUnits : ∀ A ∈ fischerBurmeisterModels G H a, IsUnit A) :
    ∃ R > 0, ∃ ε > 0, ∃ K > 0,
      (∀ q : X, ‖q‖ < ε → ∃ x ∈ ball a R,
        mixedFischerBurmeisterResidual (shiftFree G q) (shiftSlack H q) x = 0) ∧
      ∀ q q' : X, ‖q‖ < ε → ‖q'‖ < ε → ∀ x ∈ ball a R, ∀ x' ∈ ball a R,
        mixedFischerBurmeisterResidual (shiftFree G q) (shiftSlack H q) x = 0 →
        mixedFischerBurmeisterResidual (shiftFree G q') (shiftSlack H q') x' = 0 →
        ‖x - x'‖ ≤ K * ‖q - q'‖ := by
  let y : Y := packed (a, 0)
  let R₀ := mixedFischerBurmeisterResidual (liftedFree G) (liftedSlack H)
  have hG₀ := contDiff_liftedFree hG
  have hH₀ := contDiff_liftedSlack hH
  have hzero : R₀ y = packed (0, 0) := by
    apply (liftedResidual_packed_eq_iff G H a 0).mpr
    have hz₁ : shiftFree G (0 : X) = G := by
      funext x
      ext i
      change G x i + 0 = G x i
      exact add_zero _
    have hz₂ : shiftSlack H (0 : X) = H := by
      funext x
      ext i
      change H x i + 0 = H x i
      exact add_zero _
    rwa [hz₁, hz₂]
  obtain ⟨_, ⟨_, W, hW, hLip⟩, _⟩ :=
    (isSemismoothAt_mixedFischerBurmeisterResidual hG₀ hH₀ y).1.self_of_nhds
  have hinv (A : Y →L[ℝ] Y) (hA : A ∈ clarkeJacobianWithin R₀ univ y) :
      Function.Injective A :=
    injective_lifted_model hG hH a hUnits
      (clarkeJacobianWithin_subset_fischerBurmeisterModels hG₀ hH₀ (mem_univ y) hA)
  obtain ⟨r, hr, C, hC, _, hDist, hImage⟩ :=
    exists_lipschitz_inverse_ball_of_clarkeJacobianWithin isOpen_univ (mem_univ y) hW hLip hinv
  let P := ‖(packed : (X × X) →L[ℝ] Y)‖ + 1
  let S := ‖(state : Y →L[ℝ] X)‖ + 1
  have hP : 0 < P := by positivity
  have hS : 0 < S := by positivity
  let R := r / (2 * P)
  have hR : 0 < R := div_pos hr (by positivity)
  let s := min (r / 2) (R / (2 * S))
  have hs : s ∈ Ioo 0 r :=
    ⟨lt_min (half_pos hr) (div_pos hR (by positivity)),
      (min_le_left _ _).trans_lt (half_lt_self hr)⟩
  let ε := min R (s / (C * P))
  have hε : 0 < ε := lt_min hR (div_pos hs.1 (mul_pos hC hP))
  have hPack (x x' q q' : X) :
      ‖packed (x, q) - packed (x', q')‖ ≤ P * max ‖x - x'‖ ‖q - q'‖ := by
    rw [← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hUnpack (v v' : Y) : ‖state v - state v'‖ ≤ S * ‖v - v'‖ := by
    rw [← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hdom (x q : X) (hx : x ∈ ball a R) (hq : ‖q‖ < ε) :
      packed (x, q) ∈ ball y r := by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have hlt : max ‖x - a‖ ‖q - 0‖ < R := max_lt hx
      (by simpa only [sub_zero] using hq.trans_le (min_le_left _ _))
    have hpr : P * R = r / 2 := by dsimp [R]; field_simp
    exact (hPack x a q 0).trans_lt
      ((mul_lt_mul_of_pos_left hlt hP).trans_le (by rw [hpr]; exact (half_lt_self hr).le))
  refine ⟨R, hR, ε, hε, S * C * P, by positivity, ?_, ?_⟩
  · intro q hq
    have htarget : packed (0, q) ∈ ball (R₀ y) (s / C) := by
      rw [mem_ball, dist_eq_norm, hzero]
      have hlt : P * ‖q‖ < s / C := by
        apply (lt_div_iff₀ hC).mpr
        have hq' := (lt_div_iff₀ (mul_pos hC hP)).mp (hq.trans_le (min_le_right _ _))
        convert hq' using 1; ring
      exact (hPack 0 0 q 0).trans_lt (by simpa using hlt)
    obtain ⟨w, hw, he⟩ := hImage s hs htarget
    have hqw : shift w = q := congrArg shift he
    have hpw : packed (state w, q) = w :=
      eq_of_state_eq_of_shift_eq (state_packed _ _) ((shift_packed _ _).trans hqw.symm)
    refine ⟨state w, ?_, (liftedResidual_packed_eq_iff G H _ _).mp (hpw.symm ▸ he)⟩
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have hSa : state y = a := state_packed a 0
    rw [← hSa]
    have hSR : S * s ≤ R / 2 := by
      calc
        _ ≤ S * (R / (2 * S)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hS.le
        _ = _ := by field_simp
    exact (hUnpack w y).trans_lt ((mul_lt_mul_of_pos_left hw hS).trans_le
      (hSR.trans (half_lt_self hR).le))
  · intro q q' hq hq' x hx x' hx' hz hz'
    have h := hDist _ (hdom x q hx hq) _ (hdom x' q' hx' hq')
    rw [(liftedResidual_packed_eq_iff G H _ _).mpr hz,
      (liftedResidual_packed_eq_iff G H _ _).mpr hz', dist_eq_norm, dist_eq_norm] at h
    have hu := hUnpack (packed (x, q)) (packed (x', q'))
    rw [state_packed, state_packed] at hu
    have hp : ‖packed ((0 : X), q) - packed ((0 : X), q')‖ ≤ P * ‖q - q'‖ := by
      simpa using hPack 0 0 q q'
    calc
      _ ≤ S * (C * (P * ‖q - q'‖)) := hu.trans
        (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hp hC.le)) hS.le)
      _ = _ := by ring

/-- The product of free Euclidean coordinates and the nonnegative orthant. -/
def mixedComplementarityOrthant : Set X := {x | ∀ i, 0 ≤ x (Sum.inr i)}

/-- Stack the free equations and the constrained slack field. -/
noncomputable def mixedComplementarityField (G : X → U) (H : X → V) (x : X) : X :=
  WithLp.toLp 2 (Sum.elim (fun i => G x i) (fun i => H x i))

/-- The mixed Fischer–Burmeister zero equations are equivalent to a VI on
the product orthant with the free and slack fields as its coordinates. -/
theorem mixedFischerBurmeisterResidual_eq_zero_iff_isSolution
    (G : X → U) (H : X → V) (x : X) :
    mixedFischerBurmeisterResidual G H x = 0 ↔
      IsVariationalInequalitySolution (mixedComplementarityField G H) 0 0
        mixedComplementarityOrthant x := by
  classical
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · intro h
    have hfree (i : κ) : G x i = 0 :=
      congrArg (fun z : X => z (Sum.inl i)) h
    have hcomp (i : ι) := fischerBurmeister_eq_zero_iff.mp
      (congrArg (fun z : X => z (Sum.inr i)) h)
    refine ⟨fun i => (hcomp i).1, fun y hy => ?_⟩
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro i _
      change 0 ≤ (y (Sum.inl i) - x (Sum.inl i)) * G x i
      rw [hfree, mul_zero]
    · apply Finset.sum_nonneg
      intro i _
      change 0 ≤ (y (Sum.inr i) - x (Sum.inr i)) * H x i
      rw [sub_mul, (hcomp i).2.2, sub_zero]
      exact mul_nonneg (hy i) (hcomp i).2.1
  · rintro ⟨hx, hVI⟩
    have hsingle (i : κ ⊕ ι) (t : ℝ) (ht : x + EuclideanSpace.single i t ∈
        (mixedComplementarityOrthant : Set X)) : 0 ≤ t * mixedComplementarityField G H x i := by
      have he := hVI _ ht
      rw [add_sub_cancel_left, EuclideanSpace.inner_single_right] at he
      exact he
    have hfree (i : κ) (t : ℝ) :
        x + EuclideanSpace.single (Sum.inl i) t ∈ (mixedComplementarityOrthant : Set X) := by
      intro j
      change 0 ≤ x (Sum.inr j) + EuclideanSpace.single (Sum.inl i) t (Sum.inr j)
      simpa [PiLp.single_apply] using hx j
    ext i
    cases i with
    | inl i =>
      change G x i = 0
      have h₁ := hsingle (Sum.inl i) 1 (hfree i 1)
      have h₂ := hsingle (Sum.inl i) (-1) (hfree i (-1))
      change 0 ≤ 1 * G x i at h₁
      change 0 ≤ (-1) * G x i at h₂
      linarith only [h₁, h₂]
    | inr i =>
      have hpos : x + EuclideanSpace.single (Sum.inr i) 1 ∈
          (mixedComplementarityOrthant : Set X) := by
        intro j
        change 0 ≤ x (Sum.inr j) + EuclideanSpace.single (Sum.inr i) 1 (Sum.inr j)
        by_cases hij : i = j
        · subst j
          simpa only [PiLp.single_eq_same] using add_nonneg (hx i) zero_le_one
        · simpa [PiLp.single_apply, Ne.symm hij] using hx j
      have hsub : x + EuclideanSpace.single (Sum.inr i) (-x (Sum.inr i)) ∈
          (mixedComplementarityOrthant : Set X) := by
        intro j
        change 0 ≤ x (Sum.inr j) + EuclideanSpace.single (Sum.inr i) (-x (Sum.inr i)) (Sum.inr j)
        by_cases hij : i = j
        · subst j
          simp
        · simpa [PiLp.single_apply, Ne.symm hij] using hx j
      have hp := hsingle (Sum.inr i) 1 hpos
      have hs := hsingle (Sum.inr i) (-x (Sum.inr i)) hsub
      change 0 ≤ 1 * H x i at hp
      rw [one_mul] at hp
      change 0 ≤ -x (Sum.inr i) * H x i at hs
      change fischerBurmeister (x (Sum.inr i)) (H x i) = 0
      exact fischerBurmeister_eq_zero_iff.mpr
        ⟨hx i, hp, le_antisymm (by linarith only [hs]) (mul_nonneg (hx i) hp)⟩

omit [Fintype κ] [Fintype ι] in
private theorem mixedComplementarityField_shift (G : X → U) (H : X → V) (q : X) :
    mixedComplementarityField (shiftFree G q) (shiftSlack H q) =
      fun z => q + mixedComplementarityField G H z := by
  funext z
  ext i
  cases i with
  | inl i => exact add_comm (G z i) (q (Sum.inl i))
  | inr i => exact add_comm (H z i) (q (Sum.inr i))

/-- If the mixed Fischer–Burmeister row models are nonsingular at a mixed
complementarity solution, the product-orthant VI solution is strongly stable. -/
theorem isVIStronglyStableSolution_of_fischerBurmeisterModels_isUnit
    {G : X → U} {H : X → V} (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) (a : X)
    (ha : mixedFischerBurmeisterResidual G H a = 0)
    (hUnits : ∀ A ∈ fischerBurmeisterModels G H a, IsUnit A) :
    IsVIStronglyStableSolution mixedComplementarityOrthant (mixedComplementarityField G H) a := by
  have hCont : Continuous (mixedComplementarityField G H) := by
    apply ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ⊕ ι => ℝ)).symm.continuous.comp)
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (EuclideanSpace.proj i).continuous.comp hG.continuous
    | inr i => exact (EuclideanSpace.proj i).continuous.comp hH.continuous
  have he (q x : X) : mixedFischerBurmeisterResidual (shiftFree G q) (shiftSlack H q) x = 0 ↔
      IsVariationalInequalitySolution (fun y => q + mixedComplementarityField G H y)
        0 0 mixedComplementarityOrthant x := by
    rw [mixedFischerBurmeisterResidual_eq_zero_iff_isSolution, mixedComplementarityField_shift]
  obtain ⟨R, hR, ε, hε, K, hK, hex, hp⟩ :=
    exists_local_mixed_shift_solutions_of_model_units hG hH a ha hUnits
  apply IsVIStronglyRegularSolution.isVIStronglyStableSolution hCont
  refine ⟨(mixedFischerBurmeisterResidual_eq_zero_iff_isSolution G H a).mp ha,
    K, hK, R, hR, ε, hε, ?_, ?_⟩
  · intro q hq
    obtain ⟨x, hx, hf⟩ := hex q hq
    exact ⟨x, hx, (he q x).mp hf⟩
  · intro q hq q' hq' x hx x' hx' hsol hsol'
    exact hp q q' hq hq' x hx x' hx' ((he q x).mpr hsol) ((he q' x').mpr hsol')

end Complementarity.KKT
