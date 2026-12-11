/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearGalerkinError
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearLocalDensity

/-!
# Elman, Silvester and Wathen, Chapter 1: Weak $H^2$ interpolation on bilinear quadrilaterals

The local nodal interpolant depends continuously on its four vertex values. Cellwise smooth
approximation passes the physical gradient estimate to weak $H^2$ data. This material accompanies
Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" D "]" => SobolevEuclidean 2 1 2 D
local notation "H₂[" D "]" => SobolevEuclidean 2 2 2 D
local notation "K[" v "]" => quadrilateralOpenCell v
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "Basis2" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)
local notation "Nodes" => Fin 2 → Fin 2

private def physicalQ1Node (v : Fin 4 → V) (b : Nodes) : V :=
  quadrilateralElementMap v (poissonReferenceTensorNode q1Axis b)

private theorem physicalQ1Node_mem (v : Fin 4 → V) (b : Nodes) :
    physicalQ1Node v b ∈ quadrilateralCell v := by
  refine ⟨_, fun i => ?_, rfl⟩
  change q1Axis (b i) ∈ Icc (-1 : ℝ) 1
  generalize b i = j
  fin_cases j <;> norm_num [q1Axis]

/-- Prescribing the four physical Q₁ nodal values defines a bounded linear map
into the physical $H^1$ space of the open cell. -/
theorem exists_bilinearCell_q1NodalL {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) :
    ∃ J : (Nodes → ℝ) →L[ℝ] H₁[K[v]], ∀ g : V → ℝ,
      fn (J (fun b => g (quadrilateralElementMap v (poissonReferenceTensorNode q1Axis b))))
        =ᵐ[μ[K[v]]] bilinearQ1Interpolate hv g := by
  obtain ⟨G, hG, he⟩ := exists_contDiff_quadrilateralReferenceCoords hv
  let φ (b : Nodes) (x : V) := TensorLagrange.shape q1Axis b (fun i => G x i)
  have hb : Bornology.IsBounded (K[v] : Set V) :=
    (compact_quadrilateralCell v).isBounded.subset interior_subset
  have hφ (b : Nodes) : MemSobolevMultiIndex Basis2 (φ b) 1 2 K[v] volume :=
    MemSobolev.memSobolevMultiIndex
      (((referenceTensorShape_contDiff q1Axis b 1).comp hG).memSobolev_of_isBounded hb 2)
  choose z hz using fun b => (hφ b).exists_sobolevMultiIndex
  let A : (Nodes → ℝ) →ₗ[ℝ] H₁[K[v]] :=
    { toFun := fun d => ∑ b, d b • z b
      map_add' := fun d e => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c d => by
        simp only [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨A.toContinuousLinearMap, fun g => ?_⟩
  have hA : ∀ d : Nodes → ℝ, fn (A d) =ᵐ[μ[K[v]]] ∑ b, d b • fn (z b) := by
    intro d
    change ((weakDerivL ℝ Basis2 1 2 K[v] volume 0) (∑ b, d b • z b) : V → ℝ) =ᵐ[_] _
    rw [map_sum]
    refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun b _ => ?_)
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  have hz' : ∀ᵐ x ∂μ[K[v]], ∀ b, fn (z b) x = φ b x :=
    ae_all_iff.2 hz
  filter_upwards [hA (g ∘ physicalQ1Node v), hz', ae_restrict_mem (K[v]).isOpen.measurableSet]
    with x hx hzx hxK
  change fn (A (g ∘ physicalQ1Node v)) x = _
  rw [hx, bilinearQ1Interpolate, Function.comp_apply, poissonReferenceTensor, nodalInterp_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Pi.smul_apply, hzx b]
  simp only [φ, he (interior_subset hxK), physicalQ1Node, Function.comp_apply, smul_eq_mul]
  exact mul_comm _ _

private theorem continuous_tensorSeminorm_toReal {D : Opens V} (m : ℕ) :
    Continuous (fun u : SobolevEuclidean 2 m 2 D =>
      (sobolevSeminorm (fn u) m 2 D volume).toReal) := by
  let Q (u : SobolevEuclidean 2 m 2 D) := sobolevSeminorm (fn u) m 2 D volume
  let C : ℝ≥0 := ∑ a : Fin m → Fin 2, ‖basisCoordProd Basis2 a‖₊
  have hQ (u w : SobolevEuclidean 2 m 2 D) :
      (Q u).toReal ≤ (Q (u - w)).toReal + (Q w).toReal := by
    have he : fn u =ᵐ[μ[D]] fn (u - w) + fn w := by
      simpa only [sub_add_cancel] using fn_add (u - w) w
    have h := sobolevSeminorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (memSobolev_fn (u - w)) (memSobolev_fn w)
    rw [← sobolevSeminorm_congr_ae (k := m) (p := 2) he] at h
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨(memSobolev_fn (u - w)).sobolevSeminorm_ne_top, (memSobolev_fn w).sobolevSeminorm_ne_top⟩) h
    rwa [ENNReal.toReal_add (memSobolev_fn (u - w)).sobolevSeminorm_ne_top
      (memSobolev_fn w).sobolevSeminorm_ne_top] at hh
  have hC (u : SobolevEuclidean 2 m 2 D) : (Q u).toReal ≤ (C : ℝ) * ‖u‖ := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (sobolevSeminorm_fn_le u le_rfl)
    simpa only [Q, C, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ENNReal.toReal_ofReal (norm_nonneg _), NNReal.coe_sum, coe_nnnorm] using h
  refine (LipschitzWith.of_dist_le_mul (K := C) (fun u w => ?_)).continuous
  change dist (Q u).toReal (Q w).toReal ≤ (C : ℝ) * dist u w
  rw [Real.dist_eq, dist_eq_norm]
  apply abs_le.mpr
  constructor
  · have h := (hQ w u).trans (add_le_add_left (hC (w - u)) _)
    rw [norm_sub_rev] at h
    linarith
  · have h := (hQ u w).trans (add_le_add_left (hC (u - w)) _)
    linarith

/-- **Remark 1.20** of [elman2014finite], weak local bilinear branch.
The physical gradient error for nodal interpolation of a continuous closed-cell
representative of $u$ is controlled by the physical weak Hessian of $u$. -/
theorem poissonBilinearQ1_interpolation_gradient_le_of_h2 {α β γ A B : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
      {h : ℝ}, 0 < h → BilinearCellScaling v h α β γ A B →
      ∀ (u : H₂[K[v]]) (g : V → ℝ), ContinuousOn g (quadrilateralCell v) →
        fn u =ᵐ[μ[K[v]]] g →
        poissonTriangleDerivativeSq K[v] 1 (fn u - bilinearQ1Interpolate hv g) ≤
          (C * h) ^ 2 * poissonTriangleDerivativeSq K[v] 2 (fn u) := by
  obtain ⟨C, hC, hsmooth⟩ := poissonBilinearQ1_interpolation_gradient_le hα hβ hγ hA hB
  refine ⟨C, hC, fun {v} hv {h} hh hscale u g hgc hgu => ?_⟩
  obtain ⟨f, p, w, hfc, huf, hps, _, hwp, hwu, hp, _⟩ :=
    quadrilateralCell_h2_smoothDensity hv u
  have hfg : EqOn f g (quadrilateralCell v) := by
    rw [← closure_quadrilateralOpenCell hv] at hfc hgc ⊢
    exact hfc.eqOn_closure_of_ae_eq (K[v]).isOpen hgc (huf.symm.trans hgu)
  obtain ⟨J, hJ⟩ := exists_bilinearCell_q1NodalL hv
  have hd : Tendsto (fun n => p n ∘ physicalQ1Node v) atTop (𝓝 (g ∘ physicalQ1Node v)) := by
    apply tendsto_pi_nhds.mpr
    intro b
    have hb := physicalQ1Node_mem v b
    simpa only [Function.comp_apply, hfg hb] using hp.tendsto_at hb
  let R : H₂[K[v]] →L[ℝ] H₁[K[v]] := toLowerOrderL ℝ Basis2 2 K[v] volume (by decide)
  let e (z : H₂[K[v]]) (ξ : Nodes → ℝ) : H₁[K[v]] := R z - J ξ
  have he (z : H₂[K[v]]) (q : V → ℝ) (hq : fn z =ᵐ[μ[K[v]]] q) :
      fn (e z (q ∘ physicalQ1Node v)) =ᵐ[μ[K[v]]] q - bilinearQ1Interpolate hv q :=
    (fn_sub _ _).trans (hq.sub (hJ q))
  have hET : Tendsto (fun n => e (w n) (p n ∘ physicalQ1Node v)) atTop
      (𝓝 (e u (g ∘ physicalQ1Node v))) :=
    ((R.continuous.tendsto u).comp hwu).sub ((J.continuous.tendsto _).comp hd)
  have hlim₁ := ((continuous_tensorSeminorm_toReal 1).tendsto _).comp hET
  have hlim₂ : Tendsto (fun n => (C * h) *
      (sobolevSeminorm (fn (w n)) 2 2 K[v] volume).toReal) atTop
      (𝓝 ((C * h) * (sobolevSeminorm (fn u) 2 2 K[v] volume).toReal)) :=
    tendsto_const_nhds.mul (((continuous_tensorSeminorm_toReal 2).tendsto u).comp hwu)
  have hbound (n : ℕ) :
      (sobolevSeminorm (fn (e (w n) (p n ∘ physicalQ1Node v))) 1 2 K[v] volume).toReal ≤
        (C * h) * (sobolevSeminorm (fn (w n)) 2 2 K[v] volume).toReal := by
    have hs := hsmooth hv hh hscale ((hps n).of_le (by simp))
    rw [← sobolevSeminorm_congr_ae (he (w n) (p n) (hwp n)),
      ← sobolevSeminorm_congr_ae (hwp n)] at hs
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (memSobolev_fn (w n)).sobolevSeminorm_ne_top) hs
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC hh.le)] using hr
  have hpass := le_of_tendsto_of_tendsto' hlim₁ hlim₂ hbound
  change (sobolevSeminorm (fn (e u (g ∘ physicalQ1Node v))) 1 2 K[v] volume).toReal ≤
    (C * h) * (sobolevSeminorm (fn u) 2 2 K[v] volume).toReal at hpass
  have hfinal : fn (e u (g ∘ physicalQ1Node v)) =ᵐ[μ[K[v]]] fn u -
      bilinearQ1Interpolate hv g :=
    (fn_sub _ _).trans ((EventuallyEq.refl _ (fn u)).sub (hJ g))
  rw [sobolevSeminorm_congr_ae hfinal] at hpass
  rw [poissonTriangleDerivativeSq, poissonTriangleDerivativeSq, ← mul_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hpass 2


/-- The physical weak interpolation estimates sum over the common mapped Q₁
assembly, once the exact solution has a representative continuous on the
closed domain. -/
theorem poissonBilinearQ1Interpolation_gradNorm_le_of_cellDensity {α β γ A B : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Finite I]
      (M : PoissonConvexQuadrilateralMesh Ω I) {h : ℝ}, M.BilinearBounds h α β γ A B →
      ∀ (u : H₂[Ω]) (g : V → ℝ), fn u =ᵐ[μ[Ω]] g →
        ContinuousOn g (closure (Ω : Set V)) →
        gradNorm (poissonH2ToH1 u - M.q1SobolevInterpolate g) ≤
          C * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hlocal⟩ := poissonBilinearQ1_interpolation_gradient_le_of_h2 hα hβ hγ hA hB
  obtain ⟨L, hL, hbook⟩ := poissonHessian_tensorSq_le
  refine ⟨C * Real.sqrt L, by positivity, ?_⟩
  intro Ω I _ M h hM u g hgu hgc
  classical
  let P := M.partition
  let : Fintype I := Fintype.ofFinite I
  let iv := M.q1SobolevInterpolate g
  let e := poissonH2ToH1 u - iv
  have hiv : fn iv =ᵐ[μ[Ω]] M.q1Assembly.interpolate g :=
    M.q1Assembly.fn_sobolevInterpolate (by decide) 2 g
  have htotal : poissonTriangleDerivativeSq Ω 1 (fn e) ≤
      (C * h) ^ 2 * poissonTriangleDerivativeSq Ω 2 (fn u) := by
    rw [poissonPartitionDerivativeSq_eq_sum P (memSobolev_fn e),
      poissonPartitionDerivativeSq_eq_sum P (memSobolev_fn u), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hᵢ, hhᵢ, hbound, hscale⟩ := hM.cellBounds i
    let K := K[M.vertex i]
    let uᵢ : H₂[K] := restrictL ℝ Basis2 2 2 volume (M.cell_le i) u
    have huᵢ : fn uᵢ =ᵐ[μ[K]] fn u := fn_restrictL (M.cell_le i) u
    have hgᵢ : fn uᵢ =ᵐ[μ[K]] g :=
      huᵢ.trans (ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hgu)
    have hclosure : quadrilateralCell (M.vertex i) ⊆ closure (Ω : Set V) := by
      rw [← closure_quadrilateralOpenCell (M.strictConvex i)]
      exact closure_mono (M.cell_le i)
    have hloc := hlocal (M.strictConvex i) hhᵢ hscale uᵢ g (hgc.mono hclosure) hgᵢ
    have hi' : fn iv =ᵐ[μ[K]] M.q1Assembly.interpolate g :=
      ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hiv
    have hi : fn iv =ᵐ[μ[K]] bilinearQ1Interpolate (M.strictConvex i) g :=
      hi'.trans
        ((ae_restrict_mem K.isOpen.measurableSet).mono fun x hx =>
          M.q1Interpolate_eqOn_bilinear i g (interior_subset hx))
    have he' : fn e =ᵐ[μ[K]] fn (poissonH2ToH1 u) - fn iv :=
      ae_restrict_of_ae_restrict_of_subset (M.cell_le i) (fn_sub (poissonH2ToH1 u) iv)
    have he : fn e =ᵐ[μ[K]] fn uᵢ - bilinearQ1Interpolate (M.strictConvex i) g :=
      he'.trans (huᵢ.symm.sub hi)
    change poissonTriangleDerivativeSq K 1 (fn e) ≤
      (C * h) ^ 2 * poissonTriangleDerivativeSq K 2 (fn u)
    rw [triangleDerivativeSq_ae_eq he, ← triangleDerivativeSq_ae_eq huᵢ]
    refine hloc.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact pow_le_pow_left₀ (mul_nonneg hC hhᵢ.le) (mul_le_mul_of_nonneg_left hbound hC) 2
  rw [poissonTriangleDerivativeSq_one] at htotal
  have hH₀ : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero
  · exact mul_nonneg (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg L)) hM.size_nonneg)
      (Real.sqrt_nonneg _)
  · calc
      _ ≤ (C * h) ^ 2 * (L * poissonHessianSq u) :=
        htotal.trans (mul_le_mul_of_nonneg_left (hbook u) (sq_nonneg _))
      _ = _ := by
        simp only [mul_pow, Real.sq_sqrt hL, Real.sq_sqrt hH₀]
        ring

end
end ElmanSilvesterWathen.Chapter01
