/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Numlib.MeasureTheory.Constructions.HaarToSphere
import NumlibSurface.Texts.Ye.Chapter09.Section05.SignCorrelation

/-!
# Ye, Section 9.5.2: Spherical sign correlation

An orthogonal decomposition reduces the ball integral to planar radial
integrals. The sphere law follows from radial integration. The formulas at
parallel and antiparallel directions use exact endpoint values.
-/

open MeasureTheory Set Metric Module
open scoped Real InnerProductSpace Pointwise

namespace Ye

private theorem sign_measurable : Measurable quadraticBoxSign :=
  measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const

private theorem sign_norm (x : ℝ) : ‖quadraticBoxSign x‖ = 1 := by
  unfold quadraticBoxSign
  split_ifs <;> norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 900000 in
-- Elaborating the product integrals requires volume instances on the orthogonal
-- subspace and its complement and on their two equivalent product spaces.
/-- The ball integral of the product of signs of two projections separated
by angle $α$ is its planar angular average times the volume of the ball. -/
theorem integral_unitBall_quadraticBox_signCorrelation {a b : E}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) {α : ℝ}
    (hα₀ : 0 ≤ α) (hαπ : α ≤ π) :
    (∫ x in ball (0 : E) 1,
      quadraticBoxSign ⟪a, x⟫_ℝ *
        quadraticBoxSign (Real.cos α * ⟪a, x⟫_ℝ + Real.sin α * ⟪b, x⟫_ℝ)) =
      (1 - 2 * α / π) * (volume : Measure E).real (ball 0 1) := by
  classical
  let v : Fin 2 → E := ![a, b]
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, ha, hb, hab, hba]
  let K := Submodule.span ℝ (range v)
  let B₀ : Basis (Fin 2) ℝ K := Basis.span hv.linearIndependent
  have hB₀ : (fun i ↦ B₀ i) = fun i ↦ (⟨v i, Submodule.subset_span (mem_range_self i)⟩ : K) :=
    funext (Basis.span_apply hv.linearIndependent)
  have hBon : Orthonormal ℝ B₀ := by
    change Orthonormal ℝ (fun i ↦ B₀ i)
    rw [hB₀]
    exact orthonormal_span hv
  let B := B₀.toOrthonormalBasis hBon
  have hB (i : Fin 2) : (B i : E) = v i := by
    simpa only [B, Basis.coe_toOrthonormalBasis] using
      congrArg Subtype.val (congrFun hB₀ i)
  let φ : K → ℝ × ℝ := fun w ↦ ((B.repr w) 0, (B.repr w) 1)
  have hφ : MeasurePreserving φ :=
    (volume_preserving_finTwoArrow ℝ).comp ((PiLp.volume_preserving_ofLp (Fin 2)).comp
      B.measurePreserving_repr)
  have hφe : MeasurableEmbedding φ :=
    ((MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding).comp <|
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding).comp <|
        B.measurableEquiv.measurableEmbedding
  have hφnorm (w : K) : ‖w‖ ^ 2 = (φ w).1 ^ 2 + (φ w).2 ^ 2 := by
    rw [← B.repr.norm_map w, EuclideanSpace.norm_sq_eq]
    simp [φ, Fin.sum_univ_two]
  let ψ : K × Kᗮ → E := fun p ↦ K.orthogonalDecomposition.symm (WithLp.toLp 2 p)
  have hψ : MeasurePreserving ψ :=
    K.orthogonalDecomposition.symm.measurePreserving.comp (WithLp.volume_preserving_toLp K Kᗮ)
  have hψe : MeasurableEmbedding ψ :=
    K.orthogonalDecomposition.symm.toMeasurableEquiv.measurableEmbedding.comp <|
      (MeasurableEquiv.toLp 2 (K × Kᗮ)).measurableEmbedding
  have hψnorm (p : K × Kᗮ) : ‖ψ p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    simp only [ψ, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hinner (p : K × Kᗮ) (i : Fin 2) : ⟪v i, ψ p⟫_ℝ = (B.repr p.1) i := by
    have hm : v i ∈ K := Submodule.subset_span (mem_range_self i)
    have hzero := (K.mem_orthogonal (p.2 : E)).mp p.2.property (v i) hm
    rw [OrthonormalBasis.repr_apply_apply]
    change ⟪v i, ψ p⟫_ℝ = ⟪(B i : E), (p.1 : E)⟫_ℝ
    simp [ψ, Submodule.orthogonalDecomposition_symm_apply, inner_add_right, hB, hzero]
  let C : Set (K × Kᗮ) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1}
  have hC : ψ ⁻¹' ball 0 1 = C := by
    ext p
    change dist (ψ p) 0 < 1 ↔ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1
    rw [dist_zero_right, ← hψnorm]
    constructor <;> intro hp <;> nlinarith [norm_nonneg (ψ p)]
  let F (x : E) := quadraticBoxSign ⟪a, x⟫_ℝ *
    quadraticBoxSign (Real.cos α * ⟪a, x⟫_ℝ + Real.sin α * ⟪b, x⟫_ℝ)
  let G (p : K × Kᗮ) := quadraticBoxSign (φ p.1).1 *
    quadraticBoxSign (Real.cos α * (φ p.1).1 + Real.sin α * (φ p.1).2)
  have hG (p : K × Kᗮ) : F (ψ p) = G p := by
    have h₀ : ⟪a, ψ p⟫_ℝ = (φ p.1).1 := hinner p 0
    have h₁ : ⟪b, ψ p⟫_ℝ = (φ p.1).2 := hinner p 1
    simp [F, G, h₀, h₁]
  have htrans (f : E → ℝ) : (∫ x in ball (0 : E) 1, f x) = ∫ p in C, f (ψ p) := by
    rw [← hC]
    exact (hψ.setIntegral_preimage_emb hψe f _).symm
  have hCm : MeasurableSet C := hC ▸ hψ.measurable measurableSet_ball
  have hGm : Measurable G := by
    have hfst : Measurable (fun p : K × Kᗮ ↦ (φ p.1).1) :=
      measurable_fst.comp (hφ.measurable.comp measurable_fst)
    have hsnd : Measurable (fun p : K × Kᗮ ↦ (φ p.1).2) :=
      measurable_snd.comp (hφ.measurable.comp measurable_fst)
    exact (sign_measurable.comp hfst).mul (sign_measurable.comp
      ((measurable_const.mul hfst).add (measurable_const.mul hsnd)))
  have hmeasureC : (volume : Measure (K × Kᗮ)) C = (volume : Measure E) (ball 0 1) := by
    rw [← hC]
    exact hψ.measure_preimage measurableSet_ball.nullMeasurableSet
  let _ : IsFiniteMeasure ((volume : Measure (K × Kᗮ)).restrict C) :=
    isFiniteMeasure_restrict.mpr (by rw [hmeasureC]; exact measure_ball_lt_top.ne)
  have hGI : Integrable (C.indicator G) := (integrable_indicator_iff hCm).mpr <|
    Integrable.of_bound hGm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ by
      simp only [G, norm_mul, sign_norm, mul_one, le_refl])
  have h1I : Integrable (C.indicator (fun _ ↦ (1 : ℝ))) :=
    (integrable_indicator_iff hCm).mpr (integrable_const _)
  have hplanar (w : Kᗮ) :
      (∫ z : K, C.indicator G (z, w)) =
        (1 - 2 * α / π) * ∫ z : K, C.indicator (fun _ ↦ (1 : ℝ)) (z, w) := by
    let h (r : ℝ) := if r ^ 2 + ‖w‖ ^ 2 < 1 then (1 : ℝ) else 0
    have hx (z : K) : h (Real.sqrt ((φ z).1 ^ 2 + (φ z).2 ^ 2)) =
        if ‖z‖ ^ 2 + ‖w‖ ^ 2 < 1 then 1 else 0 := by
      rw [← hφnorm, Real.sqrt_sq (norm_nonneg z)]
    have hL (z : K) : C.indicator G (z, w) =
        h (Real.sqrt ((φ z).1 ^ 2 + (φ z).2 ^ 2)) *
          (quadraticBoxSign (φ z).1 *
            quadraticBoxSign (Real.cos α * (φ z).1 + Real.sin α * (φ z).2)) := by
      rw [hx]
      change (if ‖z‖ ^ 2 + ‖w‖ ^ 2 < 1 then G (z, w) else 0) = _
      split_ifs <;> simp [G]
    have hR (z : K) : C.indicator (fun _ ↦ (1 : ℝ)) (z, w) =
        h (Real.sqrt ((φ z).1 ^ 2 + (φ z).2 ^ 2)) := by
      rw [hx]
      rfl
    simp_rw [hL, hR]
    rw [hφ.integral_comp hφe (fun p : ℝ × ℝ ↦ h (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) *
        (quadraticBoxSign p.1 * quadraticBoxSign (Real.cos α * p.1 + Real.sin α * p.2))),
      hφ.integral_comp hφe (fun p : ℝ × ℝ ↦ h (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))]
    exact quadraticBox_signCorrelation_radialPlanar h hα₀ hαπ
  change (∫ x in ball (0 : E) 1, F x) = _
  rw [htrans F]
  simp_rw [hG]
  have hvol : (∫ _ : E in ball (0 : E) 1, (1 : ℝ)) = (volume : Measure E).real (ball 0 1) := by
    simp [smul_eq_mul]
  rw [← hvol, htrans (fun _ ↦ (1 : ℝ)), ← integral_indicator hCm, ← integral_indicator hCm,
    Measure.volume_eq_prod, integral_prod_symm _ hGI, integral_prod_symm _ h1I]
  simp_rw [hplanar]
  rw [integral_const_mul]

section Sphere

variable {n : Type*} [Fintype n] [Nonempty n]

omit [Nonempty n] in
private theorem sphere_inner_ae_ne_zero {a : EuclideanSpace ℝ n} (ha : ‖a‖ = 1) :
    ∀ᵐ x ∂quadraticBoxSphericalLaw n, ⟪a, x.val⟫_ℝ ≠ 0 := by
  let E := EuclideanSpace ℝ n
  let K := LinearMap.ker (innerSL ℝ a).toLinearMap
  let S : Set (sphere (0 : E) 1) := {x | ⟪a, x.val⟫_ℝ = 0}
  have hm : MeasurableSet S :=
    measurableSet_eq_fun ((innerSL ℝ a).continuous.measurable.comp measurable_subtypeVal)
      measurable_const
  have hK : K ≠ ⊤ := by
    intro h
    have hmem : a ∈ K := h ▸ Submodule.mem_top
    change ⟪a, a⟫_ℝ = 0 at hmem
    simp [ha] at hmem
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' S) ⊆ (K : Set E) := by
    rintro _ ⟨r, _, _, ⟨x, hx, rfl⟩, rfl⟩
    change ⟪a, r • x.val⟫_ℝ = 0
    rw [real_inner_smul_right, show ⟪a, x.val⟫_ℝ = 0 from hx, mul_zero]
  have hzero : (volume : Measure E).toSphere S = 0 := by
    rw [Measure.toSphere_apply' _ hm]
    have h := measure_mono (μ := (volume : Measure E)) hsub
    rw [Measure.addHaar_submodule volume K hK] at h
    rw [nonpos_iff_eq_zero.mp h, mul_zero]
  rw [ae_iff]
  change quadraticBoxSphericalLaw n {x | ¬ ⟪a, x.val⟫_ℝ ≠ 0} = 0
  simp only [not_not]
  change quadraticBoxSphericalLaw n S = 0
  rw [quadraticBoxSphericalLaw, Measure.smul_apply, hzero, smul_zero]

private theorem sphere_sign_of_orthonormal_plane {a b : EuclideanSpace ℝ n}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) {α : ℝ}
    (hα₀ : 0 ≤ α) (hαπ : α ≤ π) :
    (∫ x, quadraticBoxSign ⟪a, x.val⟫_ℝ *
      quadraticBoxSign (Real.cos α * ⟪a, x.val⟫_ℝ + Real.sin α * ⟪b, x.val⟫_ℝ)
        ∂quadraticBoxSphericalLaw n) = 1 - 2 * α / π := by
  let E := EuclideanSpace ℝ n
  let μ := (volume : Measure E)
  let k := 1 - 2 * α / π
  let F (x : E) := quadraticBoxSign ⟪a, x⟫_ℝ *
    quadraticBoxSign (Real.cos α * ⟪a, x⟫_ℝ + Real.sin α * ⟪b, x⟫_ℝ)
  have hF (r : ℝ) (hr : 0 < r) (x : E) : F (r • x) = F x := by
    dsimp only [F]
    simp only [real_inner_smul_right]
    rw [show Real.cos α * (r * ⟪a, x⟫_ℝ) + Real.sin α * (r * ⟪b, x⟫_ℝ) =
      r * (Real.cos α * ⟪a, x⟫_ℝ + Real.sin α * ⟪b, x⟫_ℝ) by ring]
    simp [quadraticBoxSign, mul_nonneg_iff_of_pos_left hr]
  have hrad := integral_unitBall_eq_radialMass_mul_toSphere μ hF
  have hradc := integral_unitBall_eq_radialMass_mul_toSphere μ
    (f := fun _ ↦ k) (fun _ _ _ ↦ rfl)
  have hBall : (∫ x in ball (0 : E) 1, F x ∂μ) = k * μ.real (ball 0 1) :=
    integral_unitBall_quadraticBox_signCorrelation ha hb hab hα₀ hαπ
  have hVol : (∫ _ : E in ball (0 : E) 1, k ∂μ) = k * μ.real (ball 0 1) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hS : (∫ x : sphere (0 : E) 1, F x.val ∂μ.toSphere) =
      ∫ _ : sphere (0 : E) 1, k ∂μ.toSphere := by
    have hdim : 0 < Module.finrank ℝ E := Module.finrank_pos
    refine mul_left_cancel₀ (one_div_ne_zero (Nat.cast_ne_zero.mpr hdim.ne')) ?_
    rw [← hrad, ← hradc, hBall, hVol]
  change (∫ x, F x.val ∂quadraticBoxSphericalLaw n) = k
  calc
    _ = ∫ _ : sphere (0 : E) 1, k ∂quadraticBoxSphericalLaw n := by
      simp only [quadraticBoxSphericalLaw, integral_smul_measure]
      exact congrArg (fun t : ℝ ↦ _ • t) hS
    _ = _ := by simp

/-- **Theorem 9.32** of [ye1997interior], spherical sign correlation.
For two unit vectors, the expected product of the signs of their projections
onto a uniformly drawn direction equals $(2/π)$ times the arcsine of their
inner product. -/
theorem quadraticBoxSphericalLaw_signCorrelation_unit {a b : EuclideanSpace ℝ n}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (∫ x, quadraticBoxSign ⟪a, x.val⟫_ℝ * quadraticBoxSign ⟪b, x.val⟫_ℝ
      ∂quadraticBoxSphericalLaw n) = (2 / π) * Real.arcsin ⟪a, b⟫_ℝ := by
  let c := ⟪a, b⟫_ℝ
  have habs : |c| ≤ 1 := by simpa [c, ha, hb] using abs_real_inner_le_norm a b
  have hs : ⟪b, a⟫_ℝ = c := real_inner_comm a b
  have hk (x : ℝ) : (2 / π) * (π / 2 - Real.arccos x) = 1 - 2 * Real.arccos x / π := by
    field_simp
  have hc (x : ℝ) : (2 / π) * Real.arcsin x = 1 - 2 * Real.arccos x / π := by
    rw [Real.arcsin_eq_pi_div_two_sub_arccos]
    exact hk x
  by_cases h₁ : c = 1
  · have he : a = b := by
      have hn : ‖a - b‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, ha, hb, show ⟪a,b⟫_ℝ = 1 from h₁]
        norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hn))
    change _ = (2 / π) * Real.arcsin c
    simp_rw [← he, ← pow_two, quadraticBoxSign_sq]
    rw [hc c, h₁, Real.arccos_one]
    simp
  by_cases h₂ : c = -1
  · have he : b = -a := by
      have hn : ‖b + a‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, ha, hb, hs, h₂]
        norm_num
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hn))
    have hneg₁ (x : ℝ) (hx : x ≠ 0) : quadraticBoxSign x * quadraticBoxSign (-x) = -1 := by
      rcases lt_or_gt_of_ne hx with hx | hx
      · simp [quadraticBoxSign, hx.not_ge, (neg_pos.mpr hx).le]
      · simp [quadraticBoxSign, hx.le, (neg_neg_of_pos hx).not_ge]
    change _ = (2 / π) * Real.arcsin c
    calc
      _ = ∫ _ : sphere (0 : EuclideanSpace ℝ n) 1, (-1 : ℝ) ∂quadraticBoxSphericalLaw n := by
        apply integral_congr_ae
        filter_upwards [sphere_inner_ae_ne_zero ha] with x hx
        rw [he, inner_neg_left]
        exact hneg₁ _ hx
      _ = _ := by
        rw [hc c, h₂, Real.arccos_neg_one]
        norm_num [Real.pi_ne_zero]
  have hc' : |c| < 1 := abs_lt.mpr
    ⟨lt_of_le_of_ne (abs_le.mp habs).1 (Ne.symm h₂), lt_of_le_of_ne (abs_le.mp habs).2 h₁⟩
  let s := Real.sqrt (1 - c ^ 2)
  let d := s⁻¹ • (b - c • a)
  have hsq : c ^ 2 < 1 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hc'
    nlinarith only [mul_pos (sub_pos.mpr hu) (show 0 < 1 + c by linarith)]
  have hspos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hsq)
  have hnorm : ‖b - c • a‖ = s := by
    rw [← Real.sqrt_sq (norm_nonneg (b - c • a)), norm_sub_sq_real]
    congr 1
    rw [norm_smul, hb, ha, Real.norm_eq_abs, real_inner_smul_right, hs, mul_one, sq_abs]
    ring
  have hd : ‖d‖ = 1 := by
    rw [norm_smul, hnorm, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le), inv_mul_cancel₀ hspos.ne']
  have had : ⟪a, d⟫_ℝ = 0 := by
    simp [d, inner_sub_right, real_inner_smul_right, ha, c]
  have hrepr : b = c • a + s • d := by
    rw [show s • d = b - c • a by rw [smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]]
    abel
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2
  have hsin : Real.sin (Real.arccos c) = s := Real.sin_arccos c
  have h := sphere_sign_of_orthonormal_plane ha hd had
    (Real.arccos_nonneg c) (Real.arccos_le_pi c)
  simp only [hcos, hsin] at h
  change _ = (2 / π) * Real.arcsin c
  rw [hc]
  convert h using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    have he : ⟪b, x.val⟫_ℝ = c * ⟪a, x.val⟫_ℝ + s * ⟪d, x.val⟫_ℝ := by
      conv_lhs => rw [hrepr]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    dsimp only
    rw [he]

/-- **Theorem 9.32** of [ye1997interior]. For two nonzero vectors, spherical
sign correlation is $(2/π)$ times the arcsine of their normalized inner
product. -/
theorem quadraticBoxSphericalLaw_signCorrelation {a b : EuclideanSpace ℝ n}
    (ha : ‖a‖ ≠ 0) (hb : ‖b‖ ≠ 0) :
    (∫ x, quadraticBoxSign ⟪a, x.val⟫_ℝ * quadraticBoxSign ⟪b, x.val⟫_ℝ
      ∂quadraticBoxSphericalLaw n) = (2 / π) * Real.arcsin (⟪a, b⟫_ℝ / (‖a‖ * ‖b‖)) := by
  have hap : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg _) ha.symm
  have hbp : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg _) hb.symm
  have hunit (v : EuclideanSpace ℝ n) (hv : 0 < ‖v‖) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']
  have h := quadraticBoxSphericalLaw_signCorrelation_unit (hunit a hap) (hunit b hbp)
  simp only [real_inner_smul_left, real_inner_smul_right] at h
  have ha' (x : ℝ) : quadraticBoxSign (‖a‖⁻¹ * x) = quadraticBoxSign x := by
    simp [quadraticBoxSign, mul_nonneg_iff_of_pos_left (inv_pos.mpr hap)]
  have hb' (x : ℝ) : quadraticBoxSign (‖b‖⁻¹ * x) = quadraticBoxSign x := by
    simp [quadraticBoxSign, mul_nonneg_iff_of_pos_left (inv_pos.mpr hbp)]
  simp only [ha', hb'] at h
  convert h using 3
  field_simp

end Sphere

end Ye
