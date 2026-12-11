/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.KKTAlgorithm
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.PositiveDefiniteness
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.DoubleBarrier

/-!
# Modified potential reduction for affine-equality KKT systems
-/

open Set Filter Bornology InteriorPoint InnerProductSpace
open Complementarity Complementarity.InteriorPoint
open scoped Topology RealInnerProductSpace Gradient

namespace FacchineiPang.Chapter11

variable {ι X U : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

local notation "V" => EuclideanSpace ℝ ι
local notation "Z" => WithLp 2 (X × U)
local notation "W" => WithLp 2 (V × Z)
local notation "T" => WithLp 2 (EuclideanSpace ℝ (ι ⊕ ι) × Z)
local notation "P" => V × V × Z
local notation "D" => domain ι Z

omit [Fintype ι] [Nonempty ι] [FiniteDimensional ℝ X] in
private theorem fderiv_kktInequalityVector [Finite ι] {g : ι → X → ℝ} {x : X}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) :
    (fderiv ℝ (kktInequalityVector g) x).toLinearMap = kktInequalityJacobian g x := by
  let := Fintype.ofFinite ι
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap
  have h := L.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun i => (hg i).hasFDerivAt)
  change HasFDerivAt (kktInequalityVector g) _ x at h
  rw [h.fderiv]
  rfl

omit [Nonempty ι] in
private theorem nonlinearKKTStationarity_affine {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (l : V) (x : X) (μ : U)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) :
    nonlinearKKTStationarity F g (fun y => A y + b) l x μ = lagrangianField F g A l x μ := by
  have hA : fderiv ℝ (fun y => A y + b) x = A.toContinuousLinearMap :=
    (A.toContinuousLinearMap.hasFDerivAt.add_const b).fderiv
  have heq : (fderiv ℝ (kktInequalityVector g) x).adjoint l =
      ∑ i, l i • ∇ (g i) x := by
    apply ext_inner_right ℝ
    intro d
    rw [ContinuousLinearMap.adjoint_inner_left, inner_eq_sum_coordProduct, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left, inner_gradient_left]
    have hi := congrArg (fun L : X →ₗ[ℝ] V => L d i) (fderiv_kktInequalityVector hg)
    exact congrArg (fun r : ℝ => l i * r) hi
  rw [nonlinearKKTStationarity, hA, heq, lagrangianField, LinearMap.adjoint_eq_toCLM_adjoint]
  rfl

private noncomputable def kktOrdinaryCoordinates : P ≃L[ℝ] V × V × X × U :=
  (ContinuousLinearEquiv.refl ℝ V).prodCongr
    ((ContinuousLinearEquiv.refl ℝ V).prodCongr (WithLp.prodContinuousLinearEquiv 2 ℝ X U))

set_option maxHeartbeats 550000 in
-- The equality output is the last projection of a regrouped Hilbert product.
omit [Nonempty ι] in
private theorem modifiedKKT_eq_preserved {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U)
    {ζ γ : ℝ} {σ : ℕ → ℝ} {x d : ℕ → T} {i : ℕ → ℕ}
    (halg : modifiedPotentialReduction (nonlinearKKTField F g (fun y => A y + b)) ζ γ σ x d i)
    (hG : ContDiffOn ℝ 1 (doubleBarrierIPMap (nonlinearKKTField F g (fun y => A y + b)))
      (modifiedIPDomain (nonlinearKKTField F g (fun y => A y + b))))
    (hopen : IsOpen (modifiedIPDomain (nonlinearKKTField F g (fun y => A y + b))))
    (he : A (doubleBarrierTriple (x 0)).2.2.fst + b = 0) :
    ∀ k, A (doubleBarrierTriple (x k)).2.2.fst + b = 0 := by
  let G := doubleBarrierIPMap (nonlinearKKTField F g (fun y => A y + b))
  let e : T ≃L[ℝ] V × V × X × U := doubleBarrierTriple.trans kktOrdinaryCoordinates
  let xproj : T →L[ℝ] X := (ContinuousLinearMap.fst ℝ X U).comp
    ((ContinuousLinearMap.snd ℝ V (X × U)).comp
      ((ContinuousLinearMap.snd ℝ V (V × X × U)).comp e.toContinuousLinearMap))
  let Y := A.toContinuousLinearMap.comp xproj
  let Q : T →L[ℝ] U := (WithLp.sndL 2 ℝ X U).comp
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (ι ⊕ ι)) Z)
  have hQ (t : T) : Q (G t) = Y t + b := rfl
  intro k
  induction k with
  | zero => exact he
  | succ k hk =>
    obtain ⟨hp, _, _, hs, _, hn⟩ := halg.2.2 k
    have hd := ((hG.contDiffAt (hopen.mem_nhds hp)).differentiableAt_one).hasFDerivAt
    have hr : HasFDerivAt (Q ∘ G) (Q.comp (fderiv ℝ G (x k))) (x k) :=
      Q.hasFDerivAt.comp _ hd
    have ht : HasFDerivAt (Q ∘ G) Y (x k) := by
      have hfun : Q ∘ G = fun t => Y t + b := funext hQ
      rw [hfun]
      exact Y.hasFDerivAt.add_const b
    have hv := congrArg (fun L : T →L[ℝ] U => L (d k)) (hr.fderiv.symm.trans ht.fderiv)
    have hstep := congrArg (fun t : T => Q t) hs
    change Q (G (x k) + fderiv ℝ G (x k) (d k)) = _ at hstep
    rw [map_add, hQ] at hstep
    change Y (x k) + b + (Q.comp (fderiv ℝ G (x k))) (d k) = _ at hstep
    rw [hv, show Y (x k) + b = 0 from hk, zero_add] at hstep
    have hy : Y (d k) = 0 := by
      change _ = (_ : ℝ) • (0 : U) at hstep
      rwa [smul_zero] at hstep
    rw [hn]
    change Y (x k + LineSearch.dyadicStep (i k) • d k) + b = 0
    rw [map_add, map_smul, hy, smul_zero, add_zero]
    exact hk

set_option maxHeartbeats 1000000 in
-- The output and accumulation arguments change between three product groupings.
/-- Theorem 11.5.12 of [facchinei2003finite], with the uniform centering
gap of the convergence theorem explicit. Under the stated alternative
positive-definiteness criteria, the modified affine-equality KKT
trajectory is bounded and its accumulation points solve the KKT
system. Every primal accumulation point solves the variational inequality. -/
theorem theorem_11_5_12 {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (hF : ContDiff ℝ 1 F) (hm : IsMonotoneOperatorOn F univ)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hd : ∀ i, ContDiff ℝ 2 (g i))
    (hA : Function.Injective A.adjoint)
    (hK : IsBounded (relaxedKKTFeasible g A b 0 0))
    (hstrict : ∃ a, A a + b = 0 ∧ ∀ i, g i a < 0)
    (hcriteria :
      (∀ x, (∀ d ≠ 0, 0 < ⟪d, fderiv ℝ F x d⟫) ∨
        ∃ i, ∀ d ≠ 0, 0 < ⟪d, fderiv ℝ (gradient (g i)) x d⟫) ∨
      (∀ i, ∃ (c : ℝ) (v : X) (Q : X →L[ℝ] X),
        (Q : X →ₗ[ℝ] X).IsSymmetric ∧ g i = fun y => c + Subproblem.quadModel v Q y) ∨
      ((affineConstraintPolyhedron g A b).extremePoints ℝ).Nonempty)
    {ζ γ : ℝ} {σ : ℕ → ℝ} {x d : ℕ → T} {i : ℕ → ℕ}
    (halg : modifiedPotentialReduction (nonlinearKKTField F g (fun y => A y + b)) ζ γ σ x d i)
    (hσ : limsup (fun k => (σ k : EReal)) atTop < (1 : EReal))
    (he : A (doubleBarrierTriple (x 0)).2.2.fst + b = 0) :
    let p := doubleBarrierTriple ∘ x
    let K := relaxedKKTFeasible g A b 0 0
    IsBounded (range p) ∧
    (∀ (v : P) (φ : ℕ → ℕ), StrictMono φ → Tendsto (p ∘ φ) atTop (𝓝 v) →
      v ∈ D ∧ coordProduct v.1 v.2.1 = 0 ∧
      kktField F g A b (kktOrdinaryCoordinates v) = 0) ∧
    (∀ (y : X) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto ((fun k => (p k).2.2.fst) ∘ φ) atTop (𝓝 y) →
      IsVariationalInequalitySolution F (0 : X → ℝ) (0 : X) K y) := by
  let Ψ : T ≃L[ℝ] P := doubleBarrierTriple
  let p : ℕ → P := Ψ ∘ x
  let h (y : X) := A y + b
  let H := nonlinearKKTField F g h
  let G := doubleBarrierIPMap H
  let L : P ≃L[ℝ] V × V × X × U := kktOrdinaryCoordinates
  let : FiniteDimensional ℝ Z := FiniteDimensional.of_injective
    (WithLp.linearEquiv 2 ℝ (X × U)).toLinearMap (WithLp.linearEquiv 2 ℝ (X × U)).injective
  let : FiniteDimensional ℝ T := FiniteDimensional.of_injective Ψ.toLinearMap Ψ.injective
  have hd₁ (i : ι) : ContDiff ℝ 1 (g i) := (hd i).of_le (by norm_num)
  have hhd : ContDiff ℝ 2 h := A.toContinuousLinearMap.contDiff.add contDiff_const
  have hdiff (x : X) : fderiv ℝ h x = A.toContinuousLinearMap :=
    (A.toContinuousLinearMap.hasFDerivAt.add_const b).fderiv
  have hne : (relaxedKKTFeasible g A b 0 0).Nonempty := by
    obtain ⟨a, ha, hsa⟩ := hstrict
    exact ⟨a, fun j => (hsa j).le, by rw [ha, norm_zero]⟩
  have hpd (x : X) (l : V) (μ : U) (hl : ∀ i, 0 < l i) :
      KKTPositiveDefiniteness (kktInequalityJacobian g x)
        (fderiv ℝ (fun y => lagrangianField F g A l y μ) x).toLinearMap A := by
    rcases hcriteria with hpos | hquad | hvert
    · exact proposition_11_5_9_a A hF hm hg hd hpos x l μ hl
    · exact proposition_11_5_9_b_of_nonempty A b hF hm hg hd hquad hK hne x l μ hl
    · exact proposition_11_5_9_c A b hF hm hg hd hvert x l μ hl
  have hstat (l : V) (x : X) (μ : U) :
      nonlinearKKTStationarity F g h l x μ = lagrangianField F g A l x μ :=
    nonlinearKKTStationarity_affine A b l x μ (fun i => (hd₁ i).differentiable_one x)
  have hH (v : P) : H v = kktField F g A b (L v) := by
    change WithLp.toLp 2 (_, WithLp.toLp 2
      (nonlinearKKTStationarity F g h v.1 v.2.2.fst v.2.2.snd, _)) = _
    rw [hstat]
    rfl
  have hHc : ContDiff ℝ 1 H := nonlinearKKTField_contDiff hF hd hhd
  have hP (v : P) (hv : v ∈ interior D) :
      IsMixedPZero (firstBlock (fderiv ℝ H v).toLinearMap)
        (secondBlock (fderiv ℝ H v).toLinearMap) (freeBlock (fderiv ℝ H v).toLinearMap) := by
    apply isMixedPZero_fderiv_nonlinearKKTField hF hd hhd
    · rw [hdiff]
      exact hA
    · rw [hdiff, fderiv_kktInequalityVector (fun i => (hd₁ i).differentiable_one _),
        show (fun y => nonlinearKKTStationarity F g h v.1 y v.2.2.snd) =
          (fun y => lagrangianField F g A v.1 y v.2.2.snd) from funext (fun y => hstat v.1 y _)]
      exact hpd v.2.2.fst v.1 v.2.2.snd (mem_interior_domain_iff.mp hv).1
  have hhyp := modifiedIP_hasPotentialReductionHypotheses halg.1 hHc.continuous.continuousOn
    hHc.contDiffOn hP
  obtain ⟨hbo, ⟨hacc, _⟩, _⟩ := theorem_11_3_4 hhyp halg.2 hσ
  have heq := modifiedKKT_eq_preserved A b halg hhyp.contDiffOn_map hhyp.open_interior_domain he
  have hp (k : ℕ) : p k ∈ D := interior_subset (halg.2.2 k).1.1
  have hprod (k : ℕ) (j : ι) : (p k).1 j * (p k).2.1 j = (G (x k)).fst (Sum.inl j) := rfl
  have hslack (k : ℕ) (j : ι) : (p k).2.1 j + g j (p k).2.2.fst = (G (x k)).fst (Sum.inr j) := rfl
  obtain ⟨M, hM⟩ := hbo.exists_norm_le
  have hb : IsBounded (range p) := by
    apply (L.symm.toContinuousLinearMap.lipschitzWith.isBounded_image
      (theorem_11_5_12_bounded_levels A b hF.continuous hg hd₁ hA hK hstrict M)).subset
    rintro _ ⟨k, rfl⟩
    refine ⟨L (p k), ⟨hp k, heq k, fun j => ?_, ?_, fun j => ?_⟩, L.symm_apply_apply _⟩
    · change 0 ≤ (p k).2.1 j + g j (p k).2.2.fst
      rw [hslack]
      exact (mem_interior_orthantLogTarget_iff.mp (halg.2.2 k).1.2 (Sum.inr j)).le
    · rw [← hH]
      let v := mixedIPMap H (doubleBarrierCoordinates.symm (x k))
      have hh : ‖H (p k)‖ ≤ ‖v‖ := WithLp.norm_snd_le _ v
      have he : ‖G (x k)‖ = ‖v‖ := doubleBarrierCoordinates.norm_map v
      exact hh.trans (he ▸ hM _ (mem_range_self k))
    · change (p k).1 j * (p k).2.1 j ≤ M
      rw [hprod]
      exact (le_abs_self _).trans ((PiLp.norm_apply_le (G (x k)).fst (Sum.inl j)).trans
        ((WithLp.norm_fst_le _ (G (x k))).trans (hM _ (mem_range_self k))))
  have hlim (v : P) (φ : ℕ → ℕ) (hφ : StrictMono φ) (ht : Tendsto (p ∘ φ) atTop (𝓝 v)) :
      v ∈ D ∧ coordProduct v.1 v.2.1 = 0 ∧ kktField F g A b (L v) = 0 := by
    have ht' : Tendsto (x ∘ φ) atTop (𝓝 (Ψ.symm v)) :=
      ((Ψ.symm.continuous.tendsto v).comp ht).congr (fun k => Ψ.symm_apply_apply (x (φ k)))
    obtain ⟨hv, hzero⟩ := hacc _ φ hφ ht'
    have hv' : v ∈ D := by
      change Ψ (Ψ.symm v) ∈ D at hv
      rwa [ContinuousLinearEquiv.apply_symm_apply] at hv
    have hz : mixedIPMap H (doubleBarrierCoordinates.symm (Ψ.symm v)) = 0 := by
      apply doubleBarrierCoordinates.injective
      exact hzero.trans doubleBarrierCoordinates.map_zero.symm
    have hprod' := congrArg (fun u : WithLp 2 (V × W) => u.fst) hz
    have hfield' := congrArg (fun u : WithLp 2 (V × W) => u.snd) hz
    change coordProduct (Ψ (Ψ.symm v)).1 (Ψ (Ψ.symm v)).2.1 = 0 at hprod'
    change H (Ψ (Ψ.symm v)) = 0 at hfield'
    rw [ContinuousLinearEquiv.apply_symm_apply] at hprod' hfield'
    exact ⟨hv', hprod', hH v ▸ hfield'⟩
  refine ⟨hb, hlim, ?_⟩
  intro y φ hφ hyt
  have hcl : IsCompact (closure (range p)) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hb.closure⟩
  obtain ⟨v, _, ψ, hψ, hvt⟩ := hcl.tendsto_subseq (fun k => subset_closure (mem_range_self (φ k)))
  have ht : Tendsto (p ∘ (φ ∘ ψ)) atTop (𝓝 v) := hvt
  have he' : v.2.2.fst = y := tendsto_nhds_unique
    (((WithLp.continuous_fst 2 X U).comp (continuous_snd.comp continuous_snd)).tendsto v |>.comp ht)
    (hyt.comp hψ.tendsto_atTop)
  obtain ⟨hv, hxy, hz⟩ := hlim v _ (hφ.comp hψ) ht
  rw [← he']
  let z := v.2.2.fst
  have hslack : v.2.1 + kktInequalityVector g z = 0 := congrArg (fun u : W => u.fst) hz
  have hstat₀ : lagrangianField F g A v.1 z v.2.2.snd = 0 :=
    congrArg (fun u : W => u.snd.fst) hz
  have heqval : A z + b = 0 := congrArg (fun u : W => u.snd.snd) hz
  have hgi (j : ι) : g j z = -v.2.1 j := eq_neg_of_add_eq_zero_right
    (congrArg (fun u : V => u j) hslack)
  have hf : z ∈ relaxedKKTFeasible g A b 0 0 :=
    ⟨fun j => (hgi j).trans_le (neg_nonpos.mpr (hv.2.1 j)), by rw [heqval, norm_zero]⟩
  apply isVariationalInequalitySolution_zero_zero_iff.mpr
  refine ⟨hf, ?_⟩
  intro w hw
  have hwE : A w + b = 0 := norm_le_zero_iff.mp hw.2
  have hAw : A (w - z) = 0 := by rw [map_sub, add_right_cancel (hwE.trans heqval.symm), sub_self]
  have hs := congrArg (fun u : X => ⟪u, w - z⟫) hstat₀
  simp only [lagrangianField, inner_add_left, LinearMap.adjoint_inner_left, hAw,
    inner_zero_right, add_zero, inner_zero_left, sum_inner, real_inner_smul_left] at hs
  have hrow (j : ι) : v.1 j * ⟪∇ (g j) z, w - z⟫ ≤ 0 := by
    have hh := LinearizedGap.affine_le_of_convexOn (hg j) (mem_univ z) (mem_univ w)
      ((hd₁ j).differentiable_one z).hasFDerivAt
    rw [← inner_gradient_left] at hh
    have hi : v.1 j * v.2.1 j = 0 := congrArg (fun u : V => u j) hxy
    have ht := mul_le_mul_of_nonneg_left hh (hv.1 j)
    rw [mul_add, hgi j, mul_neg, hi, neg_zero, zero_add] at ht
    exact ht.trans (mul_nonpos_of_nonneg_of_nonpos (hv.1 j) (hw.1 j))
  have hn := Finset.sum_nonpos (fun j _ => hrow j : ∀ j ∈ Finset.univ, _)
  linarith only [hs, hn]

end FacchineiPang.Chapter11
