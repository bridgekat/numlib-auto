/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearInterpolationError
import NumlibSurface.ElmanSilvesterWathen.Chapter01.MixedParallelogramError
import Numlib.Analysis.Sobolev.Extension.ExtensionHigher

/-!
# Elman, Silvester and Wathen, Chapter 1: First-order mapped Q₁ convergence in the physical energy norm

The local bilinear estimates sum over the mesh using the cellwise chart scales. Smooth approximation
and bounded nodal evaluation extend the estimates to weak $H^2$ data, and Galerkin best
approximation gives the mixed-boundary convergence estimate of Remark 1.20. This material
accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)

/-- A fitted bilinear mesh with common scaled chart bounds. The cell
scales are bounded by the chosen global edge scale. -/
structure PoissonConvexQuadrilateralMesh.BilinearBounds
    {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)
    (h α β γ A B : ℝ) : Prop where
  size_nonneg : 0 ≤ h
  cellBounds : ∀ i, ∃ hᵢ : ℝ, 0 < hᵢ ∧ hᵢ ≤ h ∧ BilinearCellScaling (M.vertex i) hᵢ α β γ A B

/-- Summing the physical bilinear interpolation estimates gives the mesh
gradient bound in the book's mixed-once Hessian convention. -/
theorem poissonBilinearQ1Interpolation_gradNorm_le_of_contDiff {α β γ A B : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonConvexQuadrilateralMesh Ω I) {h : ℝ}, M.BilinearBounds h α β γ A B →
      ∀ (u : SobolevEuclidean 2 2 2 Ω) (v : V → ℝ),
        fn u =ᵐ[μ[Ω]] v → ContDiff ℝ 2 v →
        ∀ iv : H[Ω], fn iv =ᵐ[μ[Ω]] M.q1Assembly.interpolate v →
          gradNorm (poissonH2ToH1 u - iv) ≤ C * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨K, hK, hlocal⟩ := poissonBilinearQ1_assembled_cell_gradient_le hα hβ hγ hA hB
  obtain ⟨L, hL, hbook⟩ := poissonHessian_tensorSq_le
  refine ⟨K * Real.sqrt L, by positivity, ?_⟩
  intro Ω I _ M h hM u v hv hcv iv hiv
  let P := M.partition
  let e := poissonH2ToH1 u - iv
  have hh := hM.size_nonneg
  have hu := (memSobolev_fn u).congr_ae hv
  have heu : fn (poissonH2ToH1 u) =ᵐ[μ[Ω]] v := hv
  have htotal : poissonTriangleDerivativeSq Ω 1 (fn e) ≤
      (K * h) ^ 2 * poissonTriangleDerivativeSq Ω 2 v := by
    rw [poissonPartitionDerivativeSq_eq_sum P (memSobolev_fn e),
      poissonPartitionDerivativeSq_eq_sum P hu, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hᵢ, hhᵢ, hbound, hscale⟩ := hM.cellBounds i
    have hlocal' := hlocal M i hhᵢ hscale hcv
    have hloc := hlocal'.trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbound hK)) le_rfl)
    have hfin := (hu.mono_set (M.cell_le i)).sobolevSeminorm_ne_top
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hloc
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    have hle : μ[P.cell i] ≤ μ[Ω] := Measure.restrict_mono (P.cell_le i) le_rfl
    have hrepe := ((fn_sub (poissonH2ToH1 u) iv).filter_mono (ae_mono hle)).trans
      ((heu.filter_mono (ae_mono hle)).sub (hiv.filter_mono (ae_mono hle)))
    rw [triangleDerivativeSq_ae_eq hrepe, poissonTriangleDerivativeSq, poissonTriangleDerivativeSq,
      ← mul_pow, show P.cell i = quadrilateralOpenCell (M.vertex i) from rfl]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
  rw [poissonTriangleDerivativeSq_one] at htotal
  have hH := hbook u
  rw [triangleDerivativeSq_ae_eq hv] at hH
  have hH₀ : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
  calc
    _ ≤ (K * h) ^ 2 * (L * poissonHessianSq u) :=
      htotal.trans (mul_le_mul_of_nonneg_left hH (sq_nonneg _))
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt hL, Real.sq_sqrt hH₀]
      ring

/-- **Remark 1.20** of [elman2014finite] with smooth exact solution and
mixed essential and natural data. The physical mapped Q₁ Galerkin
error has first-order energy convergence under uniform chart bounds. -/
theorem remark_1_20_bilinear_mixed_of_contDiff {α β γ A B : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Finite I]
      (M : PoissonConvexQuadrilateralMesh Ω I) {h : ℝ}, M.BilinearBounds h α β γ A B →
      ∀ (D : M.EssentialBoundarySides) {Bd : BoundaryData Ω} (tr : Bd.TraceFamily)
        {σN : Measure V} (traceN : H[Ω] →L[ℝ] Lp ℝ 2 σN)
        (u : SobolevEuclidean 2 2 2 Ω) (v g : V → ℝ),
      fn u =ᵐ[μ[Ω]] v → ContDiff ℝ 2 v → EqOn v g D.vertices →
      ∀ {gD : Lp ℝ 2 (Bd.σ.restrict D.carrier)} {gN : Lp ℝ 2 σN}
        {f : poissonL2 Ω} {uh : H[Ω]},
      isWeakPoissonSolution Ω (poissonBoundaryTrace tr D.carrier)
        traceN gD gN f (poissonH2ToH1 u) →
      isPoissonGalerkinSolution (M.q1EssentialTestSpace D) (M.q1EssentialLift D g)
        (poissonLoad traceN f gN) uh →
      gradNorm (poissonH2ToH1 u - uh) ≤ C * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hrate⟩ := poissonBilinearQ1Interpolation_gradNorm_le_of_contDiff hα hβ hγ hA hB
  refine ⟨C, hC, fun {Ω I} _ M h hM D {Bd} tr {σN} traceN u v g hv hcv hg
    {gD gN f uh} hweak hdisc => ?_⟩
  let _ := Fintype.ofFinite I
  have htrial := M.q1SobolevInterpolate_mem_trial D hg
  have hbest := (theorem_1_3 (M.q1EssentialTestSpace_le_traceKer tr D) hweak hdisc).2
    ⟨M.q1SobolevInterpolate v, htrial, rfl⟩
  exact hbest.trans (hrate M hM u v hv hcv _ (M.q1Assembly.fn_sobolevInterpolate (by decide) 2 v))

private theorem continuous_poissonHessianSq {Ω : Opens V} :
    Continuous (poissonHessianSq (D := Ω)) := by
  unfold poissonHessianSq
  exact continuous_finsetSum _ fun a _ =>
    ((weakDerivL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 2 Ω volume
      a.val).continuous.norm.pow 2)

/-- The physical interpolation estimate extends to weak H² data, using
smooth density in H² and bounded evaluation on the closure. -/
theorem poissonBilinearQ1Interpolation_gradNorm_le {α β γ A B : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Finite I]
      (M : PoissonConvexQuadrilateralMesh Ω I) {h : ℝ}, M.BilinearBounds h α β γ A B →
      IsSobolevExtensionDomainAll 2 Ω → IsSobolevExtensionDomainOfOrder 2 2 2 Ω →
      ∀ (u : SobolevEuclidean 2 2 2 Ω) (v : V → ℝ),
        fn u =ᵐ[μ[Ω]] v → ContinuousOn v (closure (Ω : Set V)) →
        gradNorm (poissonH2ToH1 u - M.q1SobolevInterpolate v) ≤
          C * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hRate⟩ := poissonBilinearQ1Interpolation_gradNorm_le_of_contDiff hα hβ hγ hA hB
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M h hM hExt hExt₂ u v hv hvc
  classical
  let E := M.q1Assembly
  let K := closure (Ω : Set V)
  let : CompactSpace K := isCompact_iff_compactSpace.mp M.partition.bounded.isCompact_closure
  let : Fintype I := Fintype.ofFinite I
  let : Fintype E.nodes :=
    (Set.finite_range (fun ij : I × (Fin 2 → Fin 2) => E.node ij.1 ij.2)).fintype
  obtain ⟨T, hRepr, _⟩ :=
    SobolevEuclidean.exists_isCompactEmbedding_toContinuousMap_of_order (p := (2 : NNReal))
      1 hExt (Or.inl le_rfl) (by norm_num) (K := K) subset_closure
  obtain ⟨f, hf, _, w, hw, hwu⟩ :=
    SobolevEuclidean.exists_seq_contDiff_hasCompactSupport_tendsto_of_order
      ENNReal.ofNat_ne_top hExt₂ u
  let embedNode (x : E.nodes) : K := ⟨x.val, by
    obtain ⟨⟨i, j⟩, hx⟩ := x.property
    change E.node i j = x.val at hx
    rw [← hx]
    exact closure_mono (M.partition.cell_le i) (E.node_mem i j)⟩
  let N (z : SobolevEuclidean 2 2 2 Ω) (x : E.nodes) : ℝ := T z (embedNode x)
  let G : (E.nodes → ℝ) →L[ℝ] H[Ω] :=
    LinearMap.toContinuousLinearMap ((E.sobolevInterpolate (by decide) 2).comp E.nodeData)
  have hN : Continuous N :=
    continuous_pi fun x => (ContinuousMap.evalCLM ℝ (embedNode x)).continuous.comp T.continuous
  have heval (z : SobolevEuclidean 2 2 2 Ω) (g : V → ℝ) (hg : fn z =ᵐ[μ[Ω]] g)
      (hgc : ContinuousOn g K) (x : E.nodes) : N z x = g x.val := by
    obtain ⟨F, hF, hFz, hTF⟩ := hRepr z
    have heq := hF.continuousOn.eqOn_closure_of_ae_eq Ω.isOpen hgc (hFz.symm.trans hg)
    exact (hTF (embedNode x)).trans (heq (embedNode x).property)
  have hG (z : SobolevEuclidean 2 2 2 Ω) (g : V → ℝ) (hg : fn z =ᵐ[μ[Ω]] g)
      (hgc : ContinuousOn g K) : G (N z) = M.q1SobolevInterpolate g := by
    apply E.sobolevInterpolate_eq_of_node_eq
    intro x hx
    exact (E.nodeData_at _ ⟨x, hx⟩).trans (heval z g hg hgc ⟨x, hx⟩)
  have hLower : Continuous (poissonH2ToH1 (D := Ω)) :=
    (toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      2 Ω volume (by decide : 1 ≤ 2)).continuous
  have hgrad : Continuous (fun z : SobolevEuclidean 2 2 2 Ω =>
      gradNorm (poissonH2ToH1 z - G (N z))) :=
    SobolevEuclidean.continuous_gradNorm.comp (hLower.sub (G.continuous.comp hN))
  have hess : Continuous (fun z : SobolevEuclidean 2 2 2 Ω =>
      C * h * Real.sqrt (poissonHessianSq z)) :=
    continuous_const.mul (Real.continuous_sqrt.comp continuous_poissonHessianSq)
  rw [← hG u v hv hvc]
  apply le_of_tendsto_of_tendsto' ((hgrad.tendsto u).comp hwu) ((hess.tendsto u).comp hwu)
  intro n
  rw [Function.comp_apply, Function.comp_apply,
    hG (w n) (f n) (hw n) (hf n).continuous.continuousOn]
  exact hRate M hM (w n) (f n) (hw n) ((hf n).of_le (by simp)) _
    (E.fn_sobolevInterpolate (by decide) 2 (f n))

/-- **Remark 1.20** of [elman2014finite], for mixed Poisson data on
a fitted bilinear mesh with uniform chart bounds. The estimate uses
the physical weak Hessian of the exact solution and the physical
nodal interpolation of the essential data. -/
theorem remark_1_20_bilinear_mixed {α β γ A B : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Finite I]
      (M : PoissonConvexQuadrilateralMesh Ω I) {h : ℝ}, M.BilinearBounds h α β γ A B →
      ∀ (D : M.EssentialBoundarySides) {B : BoundaryData Ω} (tr : B.TraceFamily),
        D.vertices ⊆ (B.σ.restrict D.carrier).support →
        IsSobolevExtensionDomainAll 2 Ω → IsSobolevExtensionDomainOfOrder 2 2 2 Ω →
        ∀ (u : SobolevEuclidean 2 2 2 Ω) (g : V → ℝ), ContinuousOn g D.carrier →
        ∀ {gD : Lp ℝ 2 (B.σ.restrict D.carrier)} {gN : Lp ℝ 2 (B.σ.restrict D.carrierᶜ)}
          {f : poissonL2 Ω} {uh : SobolevEuclidean 2 1 2 Ω},
          (gD : V → ℝ) =ᵐ[B.σ.restrict D.carrier] g →
          isWeakPoissonSolution Ω (poissonBoundaryTrace tr D.carrier)
            (poissonBoundaryTrace tr D.carrierᶜ) gD gN f (poissonH2ToH1 u) →
          isPoissonGalerkinSolution (M.q1EssentialTestSpace D) (M.q1EssentialLift D g)
            (poissonLoad (poissonBoundaryTrace tr D.carrierᶜ) f gN) uh →
          gradNorm (poissonH2ToH1 u - uh) ≤ C * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hrate⟩ := poissonBilinearQ1Interpolation_gradNorm_le hα hβ hγ hA hB
  refine ⟨C, hC, fun {Ω I} _ M h hM D {Bd} tr hσ hExt hExt₂ u g hg {gD gN f uh} hgD hu huh => ?_⟩
  obtain ⟨v, hv, hc⟩ := exists_poissonH2_continuous_representative hExt M.partition.bounded u
  have htrace : poissonBoundaryTrace tr D.carrier (poissonH2ToH1 u) = gD :=
    (mem_poissonEssentialTraceSpaces Ω).mp hu.1
  have hnodes := M.agreeOn_essentialVertices_of_trace tr D hσ (poissonH2ToH1 u)
    hv hc hg (htrace.symm ▸ hgD)
  have htrial := M.q1SobolevInterpolate_mem_trial D hnodes
  have hbest := (theorem_1_3 (M.q1EssentialTestSpace_le_traceKer tr D) hu huh).2
    ⟨M.q1SobolevInterpolate v, htrial, rfl⟩
  exact hbest.trans (hrate M hM hExt hExt₂ u v hv hc)

end
end ElmanSilvesterWathen.Chapter01
