/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ParametricChartInverse
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.ClarkeStability

/-!
# Smooth charts for a parametric mixed complementarity equation
-/

open Filter Numlib.Optimization Set Topology

namespace Complementarity.KKT

variable {κ ι P : Type*} [Fintype κ] [Fintype ι]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "X" => EuclideanSpace ℝ (κ ⊕ ι)
local notation "U" => EuclideanSpace ℝ κ
local notation "V" => EuclideanSpace ℝ ι

/-- The active-set choices whose selected rows vanish at the base point. -/
abbrev AdmissibleActiveSetChart (H : X → V) (a : X) :=
  {b : ι → Bool // ∀ i, if b i then H a i = 0 else a (Sum.inr i) = 0}

private def chartEquation (G : X → U) (H : X → V) (b : ι → Bool) (x : X) : X :=
  WithLp.toLp 2 (Sum.elim (fun i => G x i)
    (fun i => if b i then -H x i else -x (Sum.inr i)))

private theorem contDiff_chartEquation {G : X → U} {H : X → V} (hG : ContDiff ℝ 1 G)
    (hH : ContDiff ℝ 1 H) (b : ι → Bool) : ContDiff ℝ 1 (chartEquation G H b) := by
  apply (contDiff_piLp 2).mpr
  rintro (i | i)
  · exact (EuclideanSpace.proj i).contDiff.comp hG
  · change ContDiff ℝ 1 (fun x : X => if b i then -H x i else -x (Sum.inr i))
    by_cases hi : b i = true
    · simp only [ite_eq_left hi]
      exact ((EuclideanSpace.proj i).contDiff.comp hH).neg
    · simp only [ite_eq_right hi]
      exact ((EuclideanSpace.proj (Sum.inr i) : X →L[ℝ] ℝ).contDiff).neg

private theorem chart_model {G : X → U} {H : X → V} (hG : ContDiff ℝ 1 G)
    (hH : ContDiff ℝ 1 H) {a : X} (b : AdmissibleActiveSetChart H a)
    (hbase : ∀ i, fischerBurmeister (a (Sum.inr i)) (H a i) = 0) :
    fderiv ℝ (chartEquation G H b.val) a ∈ fischerBurmeisterModels G H a := by
  let w (i : ι) : ℝ × ℝ := if b.val i then (0, -1) else (-1, 0)
  have hG' := (hG.differentiable one_ne_zero a).hasFDerivAt
  have hH' := (hH.differentiable one_ne_zero a).hasFDerivAt
  have hQ := ((contDiff_chartEquation hG hH b.val).differentiable one_ne_zero a).hasFDerivAt
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hl, hs, _⟩ := fischerBurmeister_eq_zero_iff.mp (hbase i)
    have h := b.property i
    by_cases hi : b.val i = true
    · simp only [ite_eq_left hi] at h
      rw [show w i = (0, -1) by simp [w, hi], h]
      refine ⟨by norm_num, fun hn => ?_⟩
      have hpos : 0 < a (Sum.inr i) := lt_of_le_of_ne hl fun he => hn (Prod.ext he.symm rfl)
      simp [fischerBurmeisterWeights, fischerBurmeisterRadius, Real.sqrt_sq_eq_abs,
        abs_of_pos hpos, hpos.ne']
    · simp only [ite_eq_right hi] at h
      rw [show w i = (-1, 0) by simp [w, hi], h]
      refine ⟨by norm_num, fun hn => ?_⟩
      have hpos : 0 < H a i := lt_of_le_of_ne hs fun he => hn (Prod.ext rfl he.symm)
      simp [fischerBurmeisterWeights, fischerBurmeisterRadius, Real.sqrt_sq_eq_abs,
        abs_of_pos hpos, hpos.ne']
  · intro i v
    let p : X →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inl i)
    let q : U →L[ℝ] ℝ := EuclideanSpace.proj i
    exact congrArg (fun A : X →L[ℝ] ℝ => A v)
      ((p.hasFDerivAt.comp a hQ).unique (q.hasFDerivAt.comp a hG'))
  · intro i v
    let p : X →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr i)
    let q : V →L[ℝ] ℝ := EuclideanSpace.proj i
    have hp := p.hasFDerivAt.comp a hQ
    change HasFDerivAt (fun x : X => if b.val i then -H x i else -x (Sum.inr i))
      (p.comp (fderiv ℝ (chartEquation G H b.val) a)) a at hp
    by_cases hi : b.val i = true
    · simp only [ite_eq_left hi] at hp
      have hh := congrArg (fun A : X →L[ℝ] ℝ => A v)
        (hp.unique (q.hasFDerivAt.comp a hH').neg)
      simpa [w, hi, p, q] using hh
    · simp only [ite_eq_right hi] at hp
      have hh := congrArg (fun A : X →L[ℝ] ℝ => A v) (hp.unique p.hasFDerivAt.neg)
      simpa [w, hi, p] using hh

variable [DecidableEq κ] [DecidableEq ι]

/-- A smooth target in the free rows of a mixed complementarity equation
admits a locally unique PC¹ branch under extended strong stability.
The smooth pieces come from the admissible active-set equations. -/
theorem exists_piecewiseC1_branch_of_extendedStrongStability
    {G : X → U} {H : X → V} {a : X} {p₀ : P} {target : P → X}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (hstable : hasExtendedStrongStabilityAt G H a)
    (htarget : ContDiffAt ℝ 1 target p₀)
    (ht₀ : target p₀ = mixedFischerBurmeisterResidual G H a)
    (hfree : ∀ p i, target p (Sum.inr i) = 0) :
    ∃ (u : P → X) (S : Set P) (B : AdmissibleActiveSetChart H a → P → X),
      IsOpen S ∧ p₀ ∈ S ∧ u p₀ = a ∧ IsPiecewiseC1WithOn u B S ∧
      (∀ᶠ p in 𝓝 p₀, mixedFischerBurmeisterResidual G H (u p) = target p) ∧
      ∀ᶠ q : P × X in 𝓝 (p₀, a),
        mixedFischerBurmeisterResidual G H q.2 = target q.1 ↔ q.2 = u q.1 := by
  classical
  let R := mixedFischerBurmeisterResidual G H
  have hbase (i : ι) : fischerBurmeister (a (Sum.inr i)) (H a i) = 0 :=
    (congrArg (fun x : X => x (Sum.inr i)) ht₀.symm).trans (hfree p₀ i)
  obtain ⟨_, ⟨K, W, hW, hLip⟩, _⟩ :=
    (isSemismoothAt_mixedFischerBurmeisterResidual hG hH a).1.self_of_nhds
  have hInv (A : X →L[ℝ] X) (hA : A ∈ clarkeJacobianWithin R univ a) : Function.Injective A :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp
      (isUnit_clarke_of_extendedStrongStabilityAt hG hH hstable (mem_univ _) hA)).1
  let Q (b : AdmissibleActiveSetChart H a) := chartEquation G H b.val
  have hQ₀ (b : AdmissibleActiveSetChart H a) : Q b a = R a := by
    ext j
    rcases j with i | i
    · rfl
    · change (if b.val i then -H a i else -a (Sum.inr i)) =
        fischerBurmeister (a (Sum.inr i)) (H a i)
      rw [hbase i]
      have h := b.property i
      by_cases hi : b.val i = true <;> simp_all
  have hD (b : AdmissibleActiveSetChart H a) : Function.Injective (fderiv ℝ (Q b) a) :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp
      (isUnit_model_of_extendedStrongStabilityAt hstable (chart_model hG hH b hbase))).1
  have hnear : ∀ᶠ x in 𝓝 a, ∀ i, (H x i = 0 → H a i = 0) ∧
      (x (Sum.inr i) = 0 → a (Sum.inr i) = 0) := by
    rw [eventually_all]
    intro i
    have hcont : ContinuousAt (fun x : X => H x i) a :=
      ((EuclideanSpace.proj i).continuous.comp hH.continuous).continuousAt
    have hconl : ContinuousAt (fun x : X => x (Sum.inr i)) a :=
      ((EuclideanSpace.proj (Sum.inr i) : X →L[ℝ] ℝ).continuous).continuousAt
    have h₁ : ∀ᶠ x in 𝓝 a, H x i = 0 → H a i = 0 := by
      by_cases h : H a i = 0
      · exact Eventually.of_forall fun _ _ => h
      · exact (hcont.eventually_ne h).mono fun _ h' he => (h' he).elim
    have h₂ : ∀ᶠ x : X in 𝓝 a, x (Sum.inr i) = 0 → a (Sum.inr i) = 0 := by
      by_cases h : a (Sum.inr i) = 0
      · exact Eventually.of_forall fun _ _ => h
      · exact (hconl.eventually_ne h).mono fun _ h' he => (h' he).elim
    exact h₁.and h₂
  refine exists_piecewiseC1_branch_of_clarke_of_charts htarget ht₀ hW hLip hInv Q
    (fun b => (contDiff_chartEquation hG hH b.val).contDiffAt) hQ₀ hD ?_
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually hnear] with q hq he
  have hComp (i : ι) : q.2 (Sum.inr i) = 0 ∨ H q.2 i = 0 := by
    have hz : fischerBurmeister (q.2 (Sum.inr i)) (H q.2 i) = 0 :=
      (congrArg (fun x : X => x (Sum.inr i)) he).trans (hfree q.1 i)
    exact mul_eq_zero.mp (fischerBurmeister_eq_zero_iff.mp hz).2.2
  let b (i : ι) := decide (H q.2 i = 0)
  have hb (i : ι) : if b i then H q.2 i = 0 else q.2 (Sum.inr i) = 0 := by
    by_cases hi : H q.2 i = 0
    · simp [b, hi]
    · simpa only [b, decide_eq_false_iff_not.mpr hi, Bool.false_eq_true, ite_false]
        using (hComp i).resolve_right hi
  let β : AdmissibleActiveSetChart H a := ⟨b, fun i => by
    have hh := hb i
    by_cases hi : b i = true
    · rw [ite_eq_left hi] at hh ⊢
      exact (hq i).1 hh
    · rw [ite_eq_right hi] at hh ⊢
      exact (hq i).2 hh⟩
  refine ⟨β, ?_⟩
  ext j
  rcases j with i | i
  · change G q.2 i = target q.1 (Sum.inl i)
    exact congrArg (fun x : X => x (Sum.inl i)) he
  · rw [hfree q.1 i]
    change (if b i then -H q.2 i else -q.2 (Sum.inr i)) = 0
    have hh := hb i
    by_cases hi : b i = true <;> simp_all

end Complementarity.KKT
