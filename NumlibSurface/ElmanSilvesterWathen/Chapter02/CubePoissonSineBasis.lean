/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Pi
import NumlibSurface.ElmanSilvesterWathen.Chapter02.KuhnTetrahedralPoisson
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquarePoissonRegularity

/-! # The physical trigonometric basis of the Dirichlet cube -/

namespace ElmanSilvesterWathen.Chapter02.KuhnTetrahedra

open Chapter01 Chapter07 Chapter11 EuclideanSpace Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "μU" => volume.restrict (unitCube : Set V)
local notation "μG" => volume.restrict (G : Set W)
local notation "μI" => volume.restrict (Ioo (0 : ℝ) 1)

private theorem moment_memLp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {k : X × Y → ℝ} (hk : MemLp k 2 (μ.prod ν)) {v : Y → ℝ} (hv : MemLp v 2 ν) :
    MemLp (fun x => ∫ y, k (x, y) * v y ∂ν) 2 μ := by
  have hm := (hk.aestronglyMeasurable.mul hv.aestronglyMeasurable.comp_snd).integral_prod_right'
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  refine Integrable.mono' (hk.integrable_sq.integral_prod_left.mul_const (∫ y, v y ^ 2 ∂ν))
    (hm.pow 2) ?_
  filter_upwards [hk.aestronglyMeasurable.prodMk_left, hk.integrable_sq.prod_right_ae]
    with x hmeas hi
  have hr := (memLp_two_iff_integrable_sq hmeas).2 hi
  have he := MeasureTheory.abs_integral_mul_le_sqrt_mul_sqrt hr hv
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    _ = |∫ y, k (x, y) * v y ∂ν| ^ 2 := (sq_abs _).symm
    _ ≤ (√(∫ y, k (x, y) ^ 2 ∂ν) * √(∫ y, v y ^ 2 ∂ν)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) he 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem ae_eq_zero_of_product_basis {X Y ι κ : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] [Countable κ] {k : X × Y → ℝ} (hk : MemLp k 2 (μ.prod ν))
    (a : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (b : HilbertBasis κ ℝ (Lp ℝ 2 ν))
    (h : ∀ i j, (∫ p, k p * (a i p.1 * b j p.2) ∂(μ.prod ν)) = 0) :
    k =ᵐ[μ.prod ν] 0 := by
  have hzero (j : κ) : (fun x => ∫ y, k (x, y) * b j y ∂ν) =ᵐ[μ] 0 := by
    let g (x : X) := ∫ y, k (x, y) * b j y ∂ν
    have hg : MemLp g 2 μ := moment_memLp hk (Lp.memLp (b j))
    have hg0 : hg.toLp g = 0 := by
      apply a.repr.injective
      ext i
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_zero_right,
        L2.inner_eq_integral_mul]
      have hp : MemLp (fun p : X × Y => a i p.1 * b j p.2) 2 (μ.prod ν) := by
        apply (memLp_two_iff_integrable_sq
          ((Lp.aestronglyMeasurable (a i)).comp_fst.mul
            (Lp.aestronglyMeasurable (b j)).comp_snd)).2
        exact (((Lp.memLp (a i)).integrable_sq.mul_prod (Lp.memLp (b j)).integrable_sq)).congr
          (Eventually.of_forall fun p => by simp only [Pi.mul_apply, mul_pow])
      have hi : Integrable (Function.uncurry (fun x y => k (x, y) * (a i x * b j y)))
          (μ.prod ν) := hk.integrable_mul hp
      rw [← h i j, ← integral_integral hi]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    exact (hg.coeFn_toLp.symm.trans (hg0 ▸ Lp.coeFn_zero ℝ 2 μ))
  have hrow : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, k (x, y) = 0 := by
    filter_upwards [hk.aestronglyMeasurable.prodMk_left, hk.integrable_sq.prod_right_ae,
      ae_all_iff.2 hzero] with x hmeas hi hz
    have hr : MemLp (fun y => k (x, y)) 2 ν := (memLp_two_iff_integrable_sq hmeas).2 hi
    have hr0 : hr.toLp _ = 0 := by
      apply b.repr.injective
      ext j
      have hJ : (∫ y, k (x, y) * b j y ∂ν) = 0 := hz j
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_zero_right,
        L2.inner_eq_integral_mul, ← hJ]
      refine integral_congr_ae (hr.coeFn_toLp.mono fun y hy => ?_)
      change b j y * (hr.toLp _) y = k (x, y) * b j y
      rw [hy, mul_comm]
    exact (hr.coeFn_toLp.symm.trans (hr0 ▸ Lp.coeFn_zero ℝ 2 ν))
  obtain ⟨k₀, hkm, hkk⟩ := hk.aestronglyMeasurable
  have hmeas : MeasurableSet {p : X × Y | k₀ p = 0} :=
    hkm.measurableSet_eq_fun stronglyMeasurable_const
  have he : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, k₀ (x, y) = 0 := by
    filter_upwards [hrow, Measure.ae_ae_of_ae_prod hkk] with x h1 h2
    change (fun y => k (x, y)) =ᵐ[ν] (fun y => k₀ (x, y)) at h2
    exact h2.symm.trans h1
  exact hkk.trans ((Measure.ae_prod_iff_ae_ae hmeas).2 he)

private def splitCube : V ≃ᵐ (ℝ × W) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem splitCube_fst (x : V) : (splitCube x).1 = x 0 := rfl

private theorem splitCube_snd (x : V) (k : Fin 2) : (splitCube x).2 k = x k.succ := by
  change x ((0 : Fin 3).succAbove k) = _
  rw [Fin.zero_succAbove]

private theorem splitCube_measurePreserving : MeasurePreserving splitCube μU ((μI).prod μG) := by
  have h0 : MeasurePreserving splitCube (volume : Measure V) volume := by
    rw [Measure.volume_eq_prod]
    exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (PiLp.volume_preserving_toLp (Fin 2))).comp
        ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
          (PiLp.volume_preserving_ofLp (Fin 3)))
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hs : splitCube ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ (G : Set W)) = (unitCube : Set V) := by
    ext x
    rw [mem_preimage, mem_prod, splitCube_fst]
    change x 0 ∈ Ioo (0 : ℝ) 1 ∧ (splitCube x).2 ∈ G ↔
      x ∈ axisBox (fun _ => 0) (fun _ => 1)
    rw [mem_axisBox]
    constructor
    · rintro ⟨h0, hy⟩ k
      have h1 := hy.1
      have h2 := hy.2
      rw [splitCube_snd] at h1 h2
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    · intro h
      refine ⟨h 0, ?_⟩
      change (splitCube x).2 0 ∈ Ioo (0 : ℝ) 1 ∧ (splitCube x).2 1 ∈ Ioo (0 : ℝ) 1
      rw [splitCube_snd, splitCube_snd]
      exact ⟨h 1, h 2⟩
  rw [← hs]
  exact h0.restrict_preimage (measurableSet_Ioo.prod (G).isOpen.measurableSet)

/-- An arbitrary sine/cosine product has the expected tensor integral. -/
theorem unitCube_integral_prod (f : Fin 3 → ℝ → ℝ) :
    (∫ x, ∏ k, f k (x k) ∂μU) = ∏ k, ∫ t, f k t ∂μI := by
  let e : V ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hm : MeasurePreserving e μU (Measure.pi fun _ : Fin 3 => μI) := by
    have hr := (PiLp.volume_preserving_ofLp (Fin 3)).restrict_preimage
      (MeasurableSet.pi (to_countable (univ : Set (Fin 3)))
        (fun _ _ => measurableSet_Ioo (a := (0 : ℝ)) (b := 1)))
    have hs : (WithLp.ofLp : V → Fin 3 → ℝ) ⁻¹' (univ.pi (fun _ => Ioo (0 : ℝ) 1)) =
        (unitCube : Set V) := by
      ext x
      change x.ofLp ∈ univ.pi (fun _ => Ioo (0 : ℝ) 1) ↔ x ∈ axisBox (fun _ => 0) (fun _ => 1)
      rw [mem_axisBox]
      simp [Set.mem_pi, mem_Ioo]
    rw [volume_pi, hs] at hr
    change MeasurePreserving e μU ((Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict
      (univ.pi (fun _ => Ioo (0 : ℝ) 1))) at hr
    rwa [Measure.restrict_pi_pi] at hr
  rw [← integral_fintype_prod_eq_prod]
  exact hm.integral_comp' (fun x => ∏ k, f k (x k))


/-- Normalized sine/cosine tensor modes in the three cube coordinates. -/
def cubeMode (a : Fin 3 → Bool) (j : Fin 3 → ℕ) (x : V) : ℝ :=
  ∏ k, poissonSquareAxisMode (a k) (j k) (x k)

/-- The physical cube tensor modes are smooth. -/
theorem cubeMode_contDiff {q : ℕ∞} (a : Fin 3 → Bool) (j : Fin 3 → ℕ) :
    ContDiff ℝ q (cubeMode a j) := by
  have ha (b : Bool) (n : ℕ) : ContDiff ℝ q (poissonSquareAxisMode b n) := by
    have hk : ContDiff ℝ q (fun t : ℝ => poissonSquareFrequency n * t) :=
      contDiff_const.mul contDiff_id
    cases b
    · change ContDiff ℝ q (fun t : ℝ => Real.sqrt 2 * Real.sin (poissonSquareFrequency n * t))
      exact contDiff_const.mul (Real.contDiff_sin.comp hk)
    · change ContDiff ℝ q (fun t : ℝ => Real.sqrt 2 * Real.cos (poissonSquareFrequency n * t))
      exact contDiff_const.mul (Real.contDiff_cos.comp hk)
  have h (k : Fin 3) := (ha (a k) (j k)).comp (EuclideanSpace.proj k).contDiff
  have he : cubeMode a j = fun x =>
      poissonSquareAxisMode (a 0) (j 0) (x 0) * poissonSquareAxisMode (a 1) (j 1) (x 1) *
        poissonSquareAxisMode (a 2) (j 2) (x 2) := by
    funext x
    rw [cubeMode, Fin.prod_univ_three]
  rw [he]
  exact ((h 0).mul (h 1)).mul (h 2)

private theorem cubeMode_memLp (a : Fin 3 → Bool) (j : Fin 3 → ℕ) :
    MemLp (cubeMode a j) 2 μU := by
  let : IsFiniteMeasure μU := cubeBoundaryData.isFiniteMeasure_volume_restrict
  refine MemLp.of_bound (cubeMode_contDiff (q := 0) a j).continuous.aestronglyMeasurable
    ((Real.sqrt 2) ^ 3) (Eventually.of_forall fun x => ?_)
  rw [cubeMode, Fin.prod_univ_three, norm_mul, norm_mul, pow_succ, pow_two]
  have h (k : Fin 3) := poissonSquareAxisMode_bound (a k) (j k) (x k)
  exact mul_le_mul (mul_le_mul (h 0) (h 1) (norm_nonneg _) (Real.sqrt_nonneg _))
    (h 2) (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Tensor modes as physical cube volume classes. -/
def cubeModeLp (a : Fin 3 → Bool) (j : Fin 3 → ℕ) : poissonL2 unitCube :=
  (cubeMode_memLp a j).toLp (cubeMode a j)

/-- The volume class equals its displayed tensor representative almost everywhere. -/
theorem cubeModeLp_ae_eq (a : Fin 3 → Bool) (j : Fin 3 → ℕ) :
    (cubeModeLp a j : V → ℝ) =ᵐ[μU] cubeMode a j :=
  (cubeMode_memLp a j).coeFn_toLp

/-- For a fixed choice of sine or cosine along each axis, the
normalized tensor modes form an orthonormal family on the cube. -/
theorem orthonormal_cubeModeLp (a : Fin 3 → Bool) : Orthonormal ℝ (cubeModeLp a) := by
  classical
  apply orthonormal_iff_ite.2
  intro j k
  rw [L2.inner_eq_integral_mul]
  calc
    _ = ∫ x : V, ∏ i, poissonSquareAxisMode (a i) (j i) (x i) *
        poissonSquareAxisMode (a i) (k i) (x i) ∂μU := by
      apply integral_congr_ae
      filter_upwards [cubeModeLp_ae_eq a j, cubeModeLp_ae_eq a k] with x hj hk
      rw [hj, hk, cubeMode, cubeMode, Finset.prod_mul_distrib]
    _ = _ := by
      let f (i : Fin 3) (t : ℝ) :=
        poissonSquareAxisMode (a i) (j i) t * poissonSquareAxisMode (a i) (k i) t
      change (∫ x, ∏ i, f i (x i) ∂μU) = _
      rw [unitCube_integral_prod]
      dsimp only [f]
      simp only [poissonSquareAxisMode_mul_integral]
      by_cases h : j = k
      · simp [h]
      · obtain ⟨i, hi⟩ : ∃ i, j i ≠ k i := by
          by_contra! he
          exact h (funext he)
        rw [ite_eq_right h]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem cubeSine_separates {f : V → ℝ} (hf : MemLp f 2 μU)
    (h : ∀ j, (∫ x, f x * cubeMode (fun _ => false) j x ∂μU) = 0) :
    f =ᵐ[μU] 0 := by
  let k := f ∘ splitCube.symm
  have hk : MemLp k 2 ((μI).prod μG) := hf.comp_measurePreserving
    (splitCube_measurePreserving.symm splitCube)
  have ho (i : ℕ) (j : ℕ × ℕ) :
      (∫ p, k p * (sinBasisUnit i p.1 * Chapter07.poissonSquareSineBasis j p.2)
        ∂(μI).prod μG) = 0 := by
    let v (p : ℝ × W) := k p * (sinUnitFun i p.1 * poissonSquareMode false false j p.2)
    rw [Chapter07.poissonSquareSineBasis_apply]
    calc
      _ = ∫ p, v p ∂(μI).prod μG := by
        apply integral_congr_ae
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (coeFn_sinBasisUnit i),
          Measure.quasiMeasurePreserving_snd.ae_eq_comp (poissonSquareModeLp_ae_eq false false j)]
          with p hi hj
        change sinBasisUnit i p.1 = sinUnitFun i p.1 at hi
        change poissonSquareModeLp false false j p.2 = poissonSquareMode false false j p.2 at hj
        simp only [v, hi, hj]
      _ = ∫ x, v (splitCube x) ∂μU := (splitCube_measurePreserving.integral_comp' v).symm
      _ = 0 := by
        convert h (![i, j.1, j.2] : Fin 3 → ℕ) using 1
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          have h₁ : (splitCube x).2 0 = x 1 := splitCube_snd x 0
          have h₂ : (splitCube x).2 1 = x 2 := splitCube_snd x 1
          simp only [v, k, Function.comp_apply, MeasurableEquiv.symm_apply_apply, splitCube_fst,
            poissonSquareMode, h₁, h₂, cubeMode, Fin.prod_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, poissonSquareAxisMode,
            Bool.false_eq_true, ite_false]
          change f x * (sinUnitFun i (x 0) * (sinUnitFun j.1 (x 1) * sinUnitFun j.2 (x 2))) =
            f x * (sinUnitFun i (x 0) * sinUnitFun j.1 (x 1) * sinUnitFun j.2 (x 2))
          ring
  filter_upwards [splitCube_measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (ae_eq_zero_of_product_basis hk sinBasisUnit Chapter07.poissonSquareSineBasis ho)] with x hx
  change k (splitCube x) = 0 at hx
  change f x = 0
  simpa only [k, Function.comp_apply, MeasurableEquiv.symm_apply_apply] using hx

private theorem orthogonal_span_cubeSine_eq_bot :
    (Submodule.span ℝ (range (cubeModeLp (fun _ => false))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  apply Lp.ext
  refine (cubeSine_separates (Lp.memLp f) (fun j => ?_)).trans (Lp.coeFn_zero ℝ 2 μU).symm
  have hi : inner ℝ f (cubeModeLp (fun _ => false) j) = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hf _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [L2.inner_eq_integral_mul] at hi
  exact (integral_congr_ae ((EventuallyEq.refl _ _).mul
    (cubeModeLp_ae_eq (fun _ => false) j).symm)).trans hi

/-- The physical triple sine modes form a Hilbert basis on the unit cube. -/
def cubeSineBasis : HilbertBasis (Fin 3 → ℕ) ℝ (poissonL2 unitCube) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_cubeModeLp (fun _ => false))
    orthogonal_span_cubeSine_eq_bot

/-- The Hilbert basis is the displayed sine family. -/
theorem cubeSineBasis_apply (j : Fin 3 → ℕ) :
    cubeSineBasis j = cubeModeLp (fun _ => false) j :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_cubeModeLp (fun _ => false))
    orthogonal_span_cubeSine_eq_bot) j

end
end ElmanSilvesterWathen.Chapter02.KuhnTetrahedra
