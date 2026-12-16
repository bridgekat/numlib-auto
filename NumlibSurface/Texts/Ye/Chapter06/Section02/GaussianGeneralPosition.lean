/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Prod
import NumlibSurface.Texts.Ye.Chapter06.Section02.BasicFeasiblePartition

/-!
# Ye, Section 6.2.2: General position of independent Gaussian columns

This module proves Theorem 6.13 of [ye1997interior]. A standard Gaussian vector avoids every proper
subspace almost surely, so at most $m$ independent Gaussian columns are linearly independent
almost surely. Under this column general position, exactly one of (6.5) and (6.11) is empty and the
other has a strictly positive solution.

## Main definitions

* `Ye.IsColumnGeneralPosition`: every set of $m$ columns is linearly independent.
* `Ye.gaussianColumnMatrixLaw`: the law of a matrix with independent standard Gaussian columns.

## Main results

* Theorem 6.13, `Ye.theorem_6_13`: almost surely exactly one alternative is empty and the other is
  strictly feasible.
-/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix ProbabilityTheory RealInnerProductSpace Topology

namespace Ye

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A nonzero linear functional of a standard Gaussian is nonzero almost surely. -/
theorem stdGaussian_ae_dual_ne_zero (L : StrongDual ℝ E) (hL : L ≠ 0) :
    ∀ᵐ x ∂stdGaussian E, L x ≠ 0 := by
  have hm : (stdGaussian E).map L = gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have hv : (‖L‖ ^ 2).toNNReal ≠ 0 := by
    have hh : 0 < ‖L‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hL)
    exact (Real.toNNReal_pos.mpr hh).ne'
  have hS : MeasurableSet {y : ℝ | y ≠ 0} := (measurableSet_singleton (0 : ℝ)).compl
  apply (ae_map_iff L.continuous.aemeasurable hS).mp
  rw [hm, ae_iff]
  simp only [not_ne_iff, ofPred_eq_eq_singleton]
  exact gaussianReal_absolutelyContinuous 0 hv (by simp)

/-- A standard Gaussian vector avoids every proper linear subspace almost surely. -/
theorem stdGaussian_ae_not_mem_submodule (S : Submodule ℝ E) (hS : S ≠ ⊤) :
    ∀ᵐ x ∂stdGaussian E, x ∉ S := by
  have hbot : Sᗮ ≠ ⊥ := fun h ↦ hS (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let L := innerSL ℝ w
  have hL : L ≠ 0 := by
    intro h
    have hh : ‖L‖ = ‖w‖ := innerSL_apply_norm _ _
    rw [h, norm_zero] at hh
    exact hw₀ (norm_eq_zero.mp hh.symm)
  filter_upwards [stdGaussian_ae_dual_ne_zero L hL] with x hx
  intro hxS
  apply hx
  change ⟪w, x⟫ = 0
  rw [real_inner_comm]
  exact (S.mem_orthogonal w).mp hw x hxS

private theorem measurableSet_linearIndependent_fin {k : ℕ} :
    MeasurableSet {u : Fin k → E | LinearIndependent ℝ u} := by
  have he : {u : Fin k → E | LinearIndependent ℝ u} =
      {u : Fin k → E | (Matrix.gram ℝ u).det ≠ 0} := by
    ext u
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.symm
  rw [he]
  have hc : Continuous (fun u : Fin k → E ↦ (Matrix.gram ℝ u).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    change Continuous (fun u : Fin k → E ↦ ⟪u i, u j⟫)
    exact (continuous_apply _).inner (continuous_apply _)
  exact hc.measurable (measurableSet_singleton (0 : ℝ)).compl

/-- A collection of at most the ambient dimension many independent standard
Gaussian vectors is linearly independent almost surely. -/
theorem stdGaussian_pi_ae_linearIndependent {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    ∀ᵐ u ∂Measure.pi (fun _ : Fin k ↦ stdGaussian E), LinearIndependent ℝ u := by
  induction k with
  | zero =>
      exact Filter.Eventually.of_forall (fun _ ↦ linearIndependent_empty_type)
  | succ k ih =>
      let μ := stdGaussian E
      let ν := Measure.pi (fun _ : Fin k ↦ μ)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ E) 0
      have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (k + 1) ↦ μ)) (μ.prod ν) :=
        measurePreserving_piFinSuccAbove _ _
      let f : E × (Fin k → E) → (Fin (k + 1) → E) := fun p ↦ Fin.cons p.1 p.2
      have hm : Measurable f := by
        apply Measurable.of_eval
        intro i
        cases i using Fin.cases with
        | zero => exact measurable_fst
        | succ i => exact (measurable_pi_apply i).comp measurable_snd
      have hset : MeasurableSet {p : E × (Fin k → E) | LinearIndependent ℝ (f p)} :=
        hm measurableSet_linearIndependent_fin
      have htail := ih (Nat.le_of_succ_le hk)
      have ha : ∀ᵐ v ∂ν, ∀ᵐ x ∂μ, LinearIndependent ℝ (f (x, v)) := by
        filter_upwards [htail] with v hv
        have hS : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
          intro htop
          have he := finrank_span_eq_card hv
          rw [htop, finrank_top, Fintype.card_fin] at he
          omega
        filter_upwards [stdGaussian_ae_not_mem_submodule _ hS] with x hx
        exact hv.finCons hx
      have hp : ∀ᵐ p ∂μ.prod ν, LinearIndependent ℝ (f p) := by
        apply (Measure.ae_prod_iff_ae_ae hset).2
        exact (Measure.ae_ae_comm hset).mpr ha
      have hpre : ∀ᵐ u ∂Measure.pi (fun _ : Fin (k + 1) ↦ μ),
          LinearIndependent ℝ (f (e u)) :=
        (ae_map_iff hmp.measurable.aemeasurable hset).1 (by rw [hmp.map_eq]; exact hp)
      filter_upwards [hpre] with u hu
      have he : f (e u) = u := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
            change u ((0 : Fin (k + 1)).succAbove i) = u i.succ
            rw [Fin.succAbove_zero]
      rwa [he] at hu

end Gaussian

section Alternative

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A matrix is in column general position when each set of as many
columns as there are rows is linearly independent. -/
def IsColumnGeneralPosition (A : Matrix m n ℝ) : Prop :=
  ∀ B : Finset n, B.card = Fintype.card m →
    LinearIndependent ℝ (fun j : B ↦ Aᵀ j)

/-- Under column general position, weak homogeneous feasibility can be
strengthened to feasibility with every coordinate strictly positive. -/
theorem homogeneous_positive_of_column_generalPosition
    {A : Matrix m n ℝ} (hmn : Fintype.card m ≤ Fintype.card n)
    (hGP : IsColumnGeneralPosition A) (h : homogeneousLinearFeasibility A) :
    ∃ x : n → ℝ, A *ᵥ x = 0 ∧ ∀ i, 0 < x i := by
  classical
  obtain ⟨x, hx, hx₀, hxne⟩ := h
  let S := Finset.univ.filter (fun i ↦ 0 < x i)
  have hS : Fintype.card m < S.card := by
    by_contra! hsmall
    obtain ⟨B, hSB, _, hcard⟩ := Finset.exists_subsuperset_card_eq S.subset_univ hsmall
      (by simpa only [Finset.card_univ] using hmn)
    have hz (i : n) (hi : i ∉ B) : x i = 0 := by
      apply le_antisymm _ (hx₀ i)
      by_contra! hp
      exact hi (hSB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩))
    have hc : lpColumnBlock A Bᶜ *ᵥ (fun i : ↥(Bᶜ) ↦ x i) = 0 := by
      have he : (fun i : ↥(Bᶜ) ↦ x i) = 0 :=
        funext (fun i ↦ hz i (Finset.mem_compl.mp i.property))
      rw [he, mulVec_zero]
    have hd := lpColumnBlock_mulVec_add_compl A B x
    rw [hc, add_zero, hx] at hd
    have hinj : Function.Injective (fun u : B → ℝ ↦ lpColumnBlock A B *ᵥ u) :=
      Matrix.mulVec_injective_iff.2 (hGP B hcard)
    have hb : (fun i : B ↦ x i) = 0 := by
      apply hinj
      change (lpColumnBlock A B) *ᵥ (fun i : B ↦ x i) = (lpColumnBlock A B) *ᵥ 0
      rw [hd, mulVec_zero]
    apply hxne
    funext i
    by_cases hi : i ∈ B
    · exact congrFun hb ⟨i, hi⟩
    · exact hz i hi
  obtain ⟨B, hBS, hcard⟩ := Finset.exists_subset_card_eq hS.le
  have hspan₀ := (hGP B hcard).span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_coe, hcard, Module.finrank_fintype_fun_eq_card])
  have hrange : (Aᵀ '' (↑B : Set n)) = Set.range (fun j : B ↦ Aᵀ j) := by
    ext y
    exact ⟨fun ⟨i, hi, hiy⟩ ↦ ⟨⟨i, hi⟩, hiy⟩,
      fun ⟨i, hiy⟩ ↦ ⟨i, i.property, hiy⟩⟩
  have hspan : Submodule.span ℝ (Aᵀ '' (↑B : Set n)) = ⊤ := by
    rw [hrange]
    exact hspan₀
  let e : n → ℝ := fun _ ↦ 1
  have hmem : -(A *ᵥ e) ∈ Submodule.span ℝ (Aᵀ '' (↑B : Set n)) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨z, hz, hzsum⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hmem
  have hz₀ : ∀ i ∉ B, z i = 0 := (Finsupp.mem_supported' ℝ z).mp hz
  have hAz : A *ᵥ (z : n → ℝ) = -(A *ᵥ e) := by
    let v (j : n) : m → ℝ := Aᵀ j
    change Finsupp.linearCombination ℝ v z = -(A *ᵥ e) at hzsum
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_fintype z (fun j (a : ℝ) ↦ a • v j)
        (fun j ↦ zero_smul ℝ (v j))] at hzsum
    have he : (∑ j, z j • Aᵀ j) = A *ᵥ (z : n → ℝ) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    exact he.symm.trans hzsum
  let d := e + (z : n → ℝ)
  have hdA : A *ᵥ d = 0 := by
    rw [show d = e + (z : n → ℝ) from rfl, mulVec_add, hAz, add_neg_cancel]
  have hd (i : n) (hi : i ∉ B) : d i = 1 := by
    change 1 + z i = 1
    rw [hz₀ i hi, add_zero]
  have hxB (i : B) : 0 < x i := (Finset.mem_filter.mp (hBS i.property)).2
  have hlocal (i : B) : ∀ᶠ t : ℝ in 𝓝 0, 0 < x i + t * d i := by
    have hc : Continuous fun t : ℝ ↦ x i + t * d i :=
      continuous_const.add (continuous_id.mul continuous_const)
    have h0 : (0 : ℝ) < x i + 0 * d i := by rw [zero_mul, add_zero]; exact hxB i
    exact hc.continuousAt.eventually (lt_mem_nhds h0)
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : B, 0 < x i + t * d i := Filter.eventually_all.2 hlocal
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ∀ i : B, 0 < x i + t * d i :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (hall.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, hpos, hBpos⟩ := ht.exists
  refine ⟨x + t • d, by rw [mulVec_add, mulVec_smul, hx, hdA, smul_zero, add_zero], ?_⟩
  intro i
  change 0 < x i + t * d i
  by_cases hi : i ∈ B
  · exact hBpos ⟨i, hi⟩
  · rw [hd i hi, mul_one]
    exact add_pos_of_nonneg_of_pos (hx₀ i) hpos

/-- The two homogeneous alternatives are strict under column general position. -/
theorem homogeneous_strict_alternative_of_column_generalPosition
    {A : Matrix m n ℝ} (hmn : Fintype.card m ≤ Fintype.card n)
    (hGP : IsColumnGeneralPosition A) :
    ((∃ x : n → ℝ, A *ᵥ x = 0 ∧ ∀ i, 0 < x i) ∧ ¬ dualHomogeneousFeasibility A) ∨
      ((∃ y : m → ℝ, ∀ i, 0 < (Aᵀ *ᵥ y) i) ∧ ¬ homogeneousLinearFeasibility A) := by
  classical
  by_cases h : homogeneousLinearFeasibility A
  · obtain ⟨x, hx, hpos⟩ := homogeneous_positive_of_column_generalPosition hmn hGP h
    left
    refine ⟨⟨x, hx, hpos⟩, ?_⟩
    rintro ⟨y, hy, hne⟩
    have hd : x ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [dotProduct_transpose_mulVec, hx, dotProduct_zero]
    have hi : ∃ j, 0 < (Aᵀ *ᵥ y) j := by
      by_contra! hh
      exact hne (funext (fun j ↦ le_antisymm (hh j) (hy j)))
    obtain ⟨j, hj⟩ := hi
    have ht : 0 < x ⬝ᵥ (Aᵀ *ᵥ y) := by
      unfold dotProduct
      exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hpos i).le (hy i))
        ⟨j, Finset.mem_univ j, mul_pos (hpos j) hj⟩
    rw [hd] at ht
    exact (lt_irrefl 0) ht
  · exact Or.inr ⟨(not_homogeneousLinearFeasibility_iff_positive_dual A).1 h, h⟩

end Alternative

/-- The probability law of a matrix with independent standard Gaussian columns. -/
noncomputable def gaussianColumnMatrixLaw (m n : Type*) [Fintype m] [Fintype n] :
    Measure (Matrix m n ℝ) :=
  (Measure.pi (fun _ : n ↦ stdGaussian (EuclideanSpace ℝ m))).map
    (fun u ↦ Matrix.of (fun i j ↦ u j i))

private theorem measurable_gaussianColumnMatrix (m n : Type*) :
    Measurable (fun u : n → EuclideanSpace ℝ m ↦ Matrix.of (fun i j ↦ u j i)) :=
  Measurable.of_eval_matrix _ (fun i j ↦
    (measurable_pi_apply i).comp
      ((MeasurableEquiv.toLp 2 (m → ℝ)).symm.measurable.comp (measurable_pi_apply j)))

/-- The independent Gaussian columns give a probability measure on matrices. -/
instance gaussianColumnMatrixLaw_probability (m n : Type*) [Fintype m] [Fintype n] :
    IsProbabilityMeasure (gaussianColumnMatrixLaw m n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_gaussianColumnMatrix m n).aemeasurable).2
    inferInstance

/-- The Gaussian column law is the matrix law with independent standard scalar entries. -/
theorem gaussianColumnMatrixLaw_eq_independent_entries (m n : Type*) [Fintype m] [Fintype n] :
    gaussianColumnMatrixLaw m n =
      (Measure.pi (fun _ : n ↦ Measure.pi (fun _ : m ↦ gaussianReal 0 1))).map
        (fun u ↦ Matrix.of (fun i j ↦ u j i)) := by
  let E := EuclideanSpace ℝ m
  let μ := Measure.pi (fun _ : m ↦ gaussianReal 0 1)
  let g : (n → m → ℝ) → (n → E) := fun u j ↦ WithLp.toLp 2 (u j)
  have h₀ : MeasurePreserving (WithLp.toLp 2 : (m → ℝ) → E) μ (stdGaussian E) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  have hg : MeasurePreserving g (Measure.pi (fun _ : n ↦ μ))
      (Measure.pi (fun _ : n ↦ stdGaussian E)) := measurePreserving_pi _ _ (fun _ ↦ h₀)
  let f : (n → E) → Matrix m n ℝ := fun u ↦ Matrix.of (fun i j ↦ u j i)
  change (Measure.pi (fun _ : n ↦ stdGaussian E)).map f = _
  rw [← hg.map_eq, Measure.map_map (measurable_gaussianColumnMatrix m n) hg.measurable]
  rfl

/-- A standard Gaussian matrix is in column general position almost surely. -/
theorem gaussianColumnMatrixLaw_ae_generalPosition (m n : Type*) [Fintype m] [Fintype n] :
    ∀ᵐ A ∂gaussianColumnMatrixLaw m n, IsColumnGeneralPosition A := by
  classical
  let E := EuclideanSpace ℝ m
  let μ := stdGaussian E
  let ν := Measure.pi (fun _ : n ↦ μ)
  let f := fun u : n → E ↦ Matrix.of (fun i j ↦ u j i)
  have hf : Measurable f := measurable_gaussianColumnMatrix m n
  have hm (B : Finset n) :
      MeasurableSet {A : Matrix m n ℝ | LinearIndependent ℝ (fun j : B ↦ Aᵀ j)} := by
    have he : {A : Matrix m n ℝ | LinearIndependent ℝ (fun j : B ↦ Aᵀ j)} =
        {A : Matrix m n ℝ | (Matrix.gram ℝ
          (fun j : B ↦ (WithLp.toLp 2 (Aᵀ j) : E))).det ≠ 0} := by
      ext A
      rw [Set.mem_ofPred, Set.mem_ofPred, Matrix.det_gram_ne_zero_iff_linearIndependent]
      let e := (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm
      exact (e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)).symm
    rw [he]
    have hc : Continuous (fun A : Matrix m n ℝ ↦ (Matrix.gram ℝ
        (fun j : B ↦ (WithLp.toLp 2 (Aᵀ j) : E))).det) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      have hv (k : B) : Continuous (fun A : Matrix m n ℝ ↦ (WithLp.toLp 2 (Aᵀ k) : E)) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun l ↦
          (continuous_apply k.val).comp (continuous_apply l)))
      exact (hv i).inner (hv j)
    exact hc.measurable (measurableSet_singleton (0 : ℝ)).compl
  change ∀ᵐ A ∂ν.map f, IsColumnGeneralPosition A
  unfold IsColumnGeneralPosition
  apply Filter.eventually_all.2
  intro B
  by_cases hcard : B.card = Fintype.card m
  · refine ((ae_map_iff hf.aemeasurable (hm B)).2 ?_).mono (fun _ h _ ↦ h)
    let e := (Fintype.equivFin B).symm
    let g := MeasurableEquiv.piCongrLeft (fun _ : B ↦ E) e
    have hg : MeasurePreserving g (Measure.pi (fun _ : Fin (Fintype.card B) ↦ μ))
        (Measure.pi (fun _ : B ↦ μ)) :=
      measurePreserving_piCongrLeft (α := fun _ : B ↦ E) (fun _ ↦ μ) e
    have hgauss : ∀ᵐ v ∂Measure.pi (fun _ : B ↦ μ), LinearIndependent ℝ v := by
      have hFin : Fintype.card B ≤ Module.finrank ℝ E := by
        rw [Fintype.card_coe, hcard, finrank_euclideanSpace]
      have hpre := (hg.symm g).quasiMeasurePreserving.ae
        (stdGaussian_pi_ae_linearIndependent hFin)
      filter_upwards [hpre] with v hv
      change LinearIndependent ℝ (v ∘ e) at hv
      exact (linearIndependent_equiv e).1 hv
    let hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : n ↦ μ) (fun i ↦ i ∈ B)
    have hQ : QuasiMeasurePreserving (fun u : n → E ↦ fun i : B ↦ u i)
        ν (Measure.pi (fun _ : B ↦ μ)) := by
      have h₀ := Measure.quasiMeasurePreserving_fst.comp hsplit.quasiMeasurePreserving
      have hinst : (Subtype.fintype (fun i : n ↦ i ∈ B)) = Finset.Subtype.fintype B :=
        Subsingleton.elim _ _
      rw [hinst] at h₀
      exact h₀
    filter_upwards [hQ.ae hgauss] with u hu
    change LinearIndependent ℝ (fun j : B ↦ WithLp.ofLp (u j))
    let e := WithLp.linearEquiv 2 ℝ (m → ℝ)
    exact hu.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  · exact Filter.Eventually.of_forall (fun _ hn ↦ False.elim (hcard hn))

/-- **Theorem 6.13.** Almost surely the Gaussian homogeneous system or
its transposed-range alternative has a strictly positive solution and
the other system has no nonzero nonnegative solution. -/
theorem theorem_6_13 {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    (hmn : Fintype.card m ≤ Fintype.card n) :
    ∀ᵐ A ∂gaussianColumnMatrixLaw m n,
      ((∃ x : n → ℝ, A *ᵥ x = 0 ∧ ∀ i, 0 < x i) ∧ ¬ dualHomogeneousFeasibility A) ∨
        ((∃ y : m → ℝ, ∀ i, 0 < (Aᵀ *ᵥ y) i) ∧ ¬ homogeneousLinearFeasibility A) :=
  (gaussianColumnMatrixLaw_ae_generalPosition m n).mono
    (fun _ hA ↦ homogeneous_strict_alternative_of_column_generalPosition hmn hA)

end Ye
