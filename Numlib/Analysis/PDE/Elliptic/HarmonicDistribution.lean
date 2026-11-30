/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Distribution.Distribution
import Numlib.Analysis.PDE.DirichletLaplacian
import Numlib.Analysis.Sobolev.Extension.ExtensionHigher

/-!
# Local Sobolev regularity of harmonic distributions

The shifted Laplacian on whole-space compact tests has dense range by
whole-space elliptic regularity and density in $H^2$. The resulting
transposition argument upgrades locally square-integrable harmonic
distributions to local $H^1$ after localization by a compact cutoff.
Interior elliptic regularity and Sobolev embedding then give a smooth
representative of the same function on the open domain.
-/

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace Laplacian Topology

noncomputable section

namespace Elliptic

variable {N : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "G" => (⊤ : Opens V)
local notation "μG" => volume.restrict (G : Set V)
local notation "L" => Lp ℝ 2 μG
local notation "basisE" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin N) ℝ)
local notation "Z[" k "]" => fnL ℝ basisE k 2 G volume

private theorem shifted_eq_of_sobolevTwo_test
    (φ : 𝓓(G, ℝ)) {w : SobolevEuclidean N 2 2 G} (hw : fn w =ᵐ[μG] φ) :
    Z[2] w - sobolevLaplacianL G w = φ.toL2 + φ.negLaplacian.toL2 := by
  have hzero : Z[2] w = φ.toL2 := Lp.ext (hw.trans φ.coeFn_toL2.symm)
  obtain ⟨hmem, happ⟩ := testFunction_mem_dirichletLaplacianDomain φ
  have hweak := dirichletLaplacian_apply_eq_neg_sobolevLaplacianL w
    (⟨φ.toL2, hmem⟩ : (dirichletLaplacian G).domain) hzero
  rw [sub_eq_add_neg, hzero, ← hweak]
  exact congrArg (φ.toL2 + ·) happ

private theorem shifted_sobolevTwo_surjective (f : L) :
    ∃ w : SobolevEuclidean N 2 2 G, Z[2] w - sobolevLaplacianL G w = f := by
  obtain ⟨u, hu⟩ := dirichletLaplacian_exists_add_apply_eq (Ω := G) f
  obtain ⟨v, hv, hvu⟩ := dirichletLaplacian_exists_lift u
  have heq (φ : SobolevEuclidean N 1 2 G) :
      dirichletForm G v φ = load G (dirichletLaplacian G u) φ := by
    have hφ : φ ∈ SobolevEuclideanZero N 1 2 G := by
      rw [SobolevEuclideanZero.eq_top (p := 2) ENNReal.ofNat_ne_top]
      exact Submodule.mem_top
    rw [load_apply_inner]
    exact (dirichletLaplacian_inner_eq_dirichletForm u hv hvu hφ).symm
  obtain ⟨w, hw, _, _⟩ := regularity_top heq
  have hwu : Z[2] w = u := (Lp.ext hw).trans hvu
  refine ⟨w, ?_⟩
  rw [sub_eq_add_neg, hwu, ← dirichletLaplacian_apply_eq_neg_sobolevLaplacianL w u hwu]
  exact hu

/-- Images of compact smooth tests under the whole-space shifted Laplacian
are dense in the real volume $L^2$ space. -/
theorem denseRange_shiftedLaplacian_testFunction :
    DenseRange (fun φ : 𝓓(G, ℝ) ↦ (φ.toL2 + φ.negLaplacian.toL2 : L)) := by
  intro f
  obtain ⟨w, hw⟩ := shifted_sobolevTwo_surjective f
  have hext : IsSobolevExtensionDomainOfOrder N 2 2 G :=
    ⟨ContinuousLinearMap.id ℝ _, fun _ ↦ Filter.EventuallyEq.rfl⟩
  obtain ⟨v, hv, hvc, z, hz, hzw⟩ :=
    SobolevEuclidean.exists_seq_contDiff_hasCompactSupport_tendsto_of_order
      ENNReal.ofNat_ne_top hext w
  let φ (n : ℕ) : 𝓓(G, ℝ) := ⟨v n, hv n, hvc n, fun _ _ ↦ trivial⟩
  have hφ (n : ℕ) : Z[2] (z n) - sobolevLaplacianL G (z n) =
      (φ n).toL2 + (φ n).negLaplacian.toL2 :=
    shifted_eq_of_sobolevTwo_test (φ n) (hz n)
  refine mem_closure_iff_seq_limit.2
    ⟨fun n ↦ (φ n).toL2 + (φ n).negLaplacian.toL2, fun n ↦ ⟨φ n, rfl⟩, ?_⟩
  rw [← hw]
  simpa only [← hφ, Function.comp_apply] using
    (((Z[2]).continuous.tendsto w).comp hzw).sub
      (((sobolevLaplacianL G).continuous.tendsto w).comp hzw)

private abbrev wholeTestPartial {Ω : Opens V} (i : Fin N) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ

private theorem denseShiftedTests_inner_ext {f g : L}
    (h : ∀ φ : 𝓓(G, ℝ), ⟪f, φ.toL2 + φ.negLaplacian.toL2⟫_ℝ =
      ⟪g, φ.toL2 + φ.negLaplacian.toL2⟫_ℝ) : f = g := by
  have heq := (denseRange_shiftedLaplacian_testFunction (N := N)).equalizer
    (innerSL ℝ f).continuous (innerSL ℝ g).continuous (funext h)
  exact ext_inner_right ℝ fun y ↦ congrFun heq y

set_option maxHeartbeats 800000 in
-- The two Sobolev lifts require unfolding the corresponding multi-index spaces.
/-- A whole-space square-integrable function satisfying the shifted equation
on compact tests with an $L^2$ load plus a divergence of $L^2$ components
has an $H^1$ representative. The derivative terms on the test have the
sign of a negative divergence in the load. -/
theorem exists_sobolevOne_of_shiftedLaplacian_testFunction
    (f F : L) (D : Fin N → L)
    (h : ∀ φ : 𝓓(G, ℝ), ⟪f, φ.toL2 + φ.negLaplacian.toL2⟫_ℝ =
      ⟪F, φ.toL2⟫_ℝ + ∑ i, ⟪D i, (wholeTestPartial i φ).toL2⟫_ℝ) :
    ∃ u : SobolevEuclidean N 1 2 G, Z[1] u = f := by
  let a : SobolevEuclidean N 1 2 G →L[ℝ] ℝ :=
    load G F + ∑ i, (innerSL ℝ (D i)).comp
      (weakDerivL ℝ basisE 1 2 G volume (MultiIndexLE.single i))
  let u := (toDual ℝ (SobolevEuclidean N 1 2 G)).symm a
  refine ⟨u, denseShiftedTests_inner_ext fun φ ↦ ?_⟩
  obtain ⟨w, hw, hwφ⟩ := φ.exists_mem_sobolevMultiIndex_testFunctions
    (b := basisE) (k := 1) (p := 2) (μ := volume)
  have hwzero := SobolevMultiIndexZero.testFunctions_le hw
  have hwL : Z[1] w = φ.toL2 := Lp.ext (hwφ.trans φ.coeFn_toL2.symm)
  have huZero : u ∈ SobolevEuclideanZero N 1 2 G := by
    rw [SobolevEuclideanZero.eq_top (p := 2) ENNReal.ofNat_ne_top]
    exact Submodule.mem_top
  have hd (i : Fin N) :
      weakDeriv w (MultiIndexLE.single i) = (wholeTestPartial i φ).toL2 := by
    apply Lp.ext
    have hweak := SobolevEuclidean.weakDeriv_single_ae_eq_fderiv w
      (φ.contDiff.of_le (by simp)) hwφ i
    filter_upwards [hweak, (wholeTestPartial i φ).coeFn_toL2] with x hx hy
    rw [hx, hy, TestFunction.lineDerivCLM_apply_of_le (by simp)]
    exact ((φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv).symm
  obtain ⟨hφmem, hφapp⟩ := testFunction_mem_dirichletLaplacianDomain φ
  let t : (dirichletLaplacian G).domain := ⟨φ.toL2, hφmem⟩
  have hterm := dirichletLaplacian_inner_eq_dirichletForm t hwzero hwL huZero
  have ht : dirichletLaplacian G t = φ.negLaplacian.toL2 := by
    rw [dirichletLaplacian_apply]
    exact hφapp
  have hform : ⟪Z[1] u, φ.negLaplacian.toL2⟫_ℝ = dirichletForm G u w := by
    rw [real_inner_comm, ← ht, hterm]
    exact dirichletForm_isHermitian G w u
  rw [inner_add_right, hform, ← hwL, add_comm,
    ← laplaceForm_apply_eq_dirichletForm_add, laplaceForm_apply_eq_inner,
    toDual_symm_apply, hwL, h]
  simp only [a, add_apply, sum_apply, comp_apply, weakDerivL_apply,
    innerSL_apply_apply, hd, load_apply_inner]
  rw [← fnL_eq_weakDeriv_zero, hwL]

private theorem testPartial_coe_at {Ω : Opens V} (i : Fin N) (φ : 𝓓(Ω, ℝ)) (x : V) :
    wholeTestPartial i φ x = fderiv ℝ (φ : V → ℝ) x (EuclideanSpace.single i 1) := by
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv

private theorem twicePartial_mul (θ ψ : V → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hψ : ContDiff ℝ ∞ ψ) (e : V) (x : V) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ θ y * ψ y) z e) x e =
      fderiv ℝ (fun z ↦ fderiv ℝ θ z e) x e * ψ x +
      θ x * fderiv ℝ (fun z ↦ fderiv ℝ ψ z e) x e +
      2 * (fderiv ℝ θ x e * fderiv ℝ ψ x e) := by
  have hprod : (fun z ↦ fderiv ℝ (fun y ↦ θ y * ψ y) z e) =
      fun z ↦ θ z * fderiv ℝ ψ z e + ψ z * fderiv ℝ θ z e := by
    funext y
    rw [fderiv_fun_mul (hθ.differentiable (by simp) y) (hψ.differentiable (by simp) y)]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hθd := hθ.differentiable (by simp) x
  have hψd := hψ.differentiable (by simp) x
  have hdθ := ContDiff.differentiable
    ((hθ.fderiv_right (m := ∞) le_rfl).clm_apply (contDiff_const (c := e))) (by simp) x
  have hdψ := ContDiff.differentiable
    ((hψ.fderiv_right (m := ∞) le_rfl).clm_apply (contDiff_const (c := e))) (by simp) x
  have hg : DifferentiableAt ℝ (fun z ↦ θ z * fderiv ℝ ψ z e) x := hθd.mul hdψ
  have hk : DifferentiableAt ℝ (fun z ↦ ψ z * fderiv ℝ θ z e) x := hψd.mul hdθ
  rw [hprod, fderiv_fun_add hg hk, fderiv_fun_mul hθd hdψ, fderiv_fun_mul hψd hdθ]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private def testMul {Ω : Opens V} (θ : 𝓓(Ω, ℝ)) (φ : 𝓓(G, ℝ)) : 𝓓(Ω, ℝ) :=
  ⟨fun x ↦ θ x * φ x, θ.contDiff.mul φ.contDiff, θ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans θ.tsupport_subset⟩

private theorem testMul_negLaplacian {Ω : Opens V}
    (θ : 𝓓(Ω, ℝ)) (φ : 𝓓(G, ℝ)) (x : V) :
    (testMul θ φ).negLaplacian x =
      θ.negLaplacian x * φ x + θ x * φ.negLaplacian x -
        ∑ i, 2 * (wholeTestPartial i θ x * wholeTestPartial i φ x) := by
  simp only [TestFunction.negLaplacian_coe, testPartial_coe_at]
  change -(∑ i, fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ θ y * φ y) z
    (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) = _
  simp only [twicePartial_mul θ φ θ.contDiff φ.contDiff, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private theorem cutoffProduct_memLp {Ω : Opens V} {f : V → ℝ}
    (hf : LocallyMemLpOn f 2 Ω volume) (κ : 𝓓(Ω, ℝ)) :
    MemLp (fun x ↦ κ x * f x) 2 μG := by
  rw [Opens.coe_top, Measure.restrict_univ]
  apply (hf.memLp_indicator_mul_of_tsupport_subset ENNReal.ofNat_ne_top κ.contDiff.continuous
    κ.hasCompactSupport κ.tsupport_subset).ae_eq
  exact Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ (Ω : Set V)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      change 0 = κ x * f x
      rw [κ.eq_zero_of_notMem hx, zero_mul]

private def cutoffProduct {Ω : Opens V} {f : V → ℝ}
    (hf : LocallyMemLpOn f 2 Ω volume) (κ : 𝓓(Ω, ℝ)) : L :=
  (cutoffProduct_memLp hf κ).toLp _

private theorem cutoffProduct_inner {Ω : Opens V} {f : V → ℝ}
    (hf : LocallyMemLpOn f 2 Ω volume) (κ : 𝓓(Ω, ℝ)) (φ : 𝓓(G, ℝ)) :
    ⟪cutoffProduct hf κ, φ.toL2⟫_ℝ = ∫ x, κ x * f x * φ x ∂μG := by
  rw [L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [(cutoffProduct_memLp hf κ).coeFn_toLp, φ.coeFn_toL2] with x hx hy
  rw [show cutoffProduct hf κ x = _ from hx, hy]

private theorem cutoffProduct_integrable {Ω : Opens V} {f : V → ℝ}
    (hf : LocallyMemLpOn f 2 Ω volume) (κ : 𝓓(Ω, ℝ)) (φ : 𝓓(G, ℝ)) :
    Integrable (fun x ↦ κ x * f x * φ x) μG := by
  apply (L2.integrable_inner (𝕜 := ℝ) (cutoffProduct hf κ) φ.toL2).congr
  filter_upwards [(cutoffProduct_memLp hf κ).coeFn_toLp, φ.coeFn_toL2] with x hx hy
  change ⟪cutoffProduct hf κ x, φ.toL2 x⟫_ℝ = _
  rw [show cutoffProduct hf κ x = _ from hx, hy, real_inner_comm]
  rfl

set_option maxHeartbeats 900000 in
-- The load terms combine test-function coercions, finite sums and L² pairings.
/-- A cutoff of a distributionally harmonic $L^2_{\mathrm{loc}}$ function
has a whole-space $H^1$ representative. The cutoff is compactly supported
strictly inside the given open set. -/
theorem exists_sobolevOne_cutoff_of_harmonic_testFunction {Ω : Opens V} {f : V → ℝ}
    (hf : LocallyMemLpOn f 2 Ω volume)
    (h : ∀ κ : 𝓓(Ω, ℝ), (∫ x, κ.negLaplacian x * f x ∂μG) = 0)
    (θ : 𝓓(Ω, ℝ)) :
    ∃ u : SobolevEuclidean N 1 2 G, fn u =ᵐ[μG] fun x ↦ θ x * f x := by
  let K := θ - θ.negLaplacian
  let J (i : Fin N) : 𝓓(Ω, ℝ) := (2 : ℝ) • wholeTestPartial i θ
  suffices H : ∀ φ : 𝓓(G, ℝ), ⟪cutoffProduct hf θ, φ.toL2 + φ.negLaplacian.toL2⟫_ℝ =
      ⟪cutoffProduct hf K, φ.toL2⟫_ℝ +
        ∑ i, ⟪cutoffProduct hf (J i), (wholeTestPartial i φ).toL2⟫_ℝ by
    obtain ⟨u, hu⟩ := exists_sobolevOne_of_shiftedLaplacian_testFunction
      (cutoffProduct hf θ) (cutoffProduct hf K) (fun i ↦ cutoffProduct hf (J i)) H
    refine ⟨u, ?_⟩
    change ⇑(Z[1] u) =ᵐ[μG] _
    rw [hu]
    exact (cutoffProduct_memLp hf θ).coeFn_toLp
  intro φ
  let a (x : V) := θ x * f x * φ x
  let c (x : V) := θ x * f x * φ.negLaplacian x
  let r (x : V) := K x * f x * φ x
  let d (i : Fin N) (x : V) := J i x * f x * wholeTestPartial i φ x
  let z (x : V) := (testMul θ φ).negLaplacian x * f x
  have ha : Integrable a μG := cutoffProduct_integrable hf θ φ
  have hc : Integrable c μG := cutoffProduct_integrable hf θ φ.negLaplacian
  have hr : Integrable r μG := cutoffProduct_integrable hf K φ
  have hd (i : Fin N) : Integrable (d i) μG := cutoffProduct_integrable hf (J i) _
  have hz : Integrable z μG := by
    simpa only [z, smul_eq_mul] using ((testMul θ φ).negLaplacian.integrable_smul
      (hf.locallyIntegrableOn_of_le one_le_two ENNReal.ofNat_ne_top)).restrict
  have hsum : Integrable (fun x ↦ ∑ i, d i x) μG :=
    integrable_finsetSum _ fun i _ ↦ hd i
  simp only [inner_add_right, cutoffProduct_inner]
  change (∫ x, a x ∂μG) + (∫ x, c x ∂μG) =
    (∫ x, r x ∂μG) + ∑ i, ∫ x, d i x ∂μG
  calc
    _ = ∫ x, a x + c x ∂μG := (integral_add ha hc).symm
    _ = ∫ x, r x + (∑ i, d i x) + z x ∂μG := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        change a x + c x = r x + (∑ i, d i x) + z x
        dsimp [a, c, r, d, z, K, J]
        rw [testMul_negLaplacian]
        change θ x * f x * φ x + θ x * f x * φ.negLaplacian x =
          (θ x - θ.negLaplacian x) * f x * φ x +
            (∑ i, 2 * wholeTestPartial i θ x * f x * wholeTestPartial i φ x) +
            ((θ.negLaplacian x * φ x + θ x * φ.negLaplacian x -
              ∑ i, 2 * (wholeTestPartial i θ x * wholeTestPartial i φ x)) * f x)
        have hds : (∑ i, 2 * wholeTestPartial i θ x * f x * wholeTestPartial i φ x) =
            (∑ i, 2 * (wholeTestPartial i θ x * wholeTestPartial i φ x)) * f x := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hds]
        ring
    _ = ((∫ x, r x ∂μG) + (∫ x, ∑ i, d i x ∂μG)) + ∫ x, z x ∂μG := by
      calc
        _ = (∫ x, r x + ∑ i, d i x ∂μG) + ∫ x, z x ∂μG :=
          integral_add (hr.add hsum) hz
        _ = _ := congrArg (· + ∫ x, z x ∂μG) (integral_add hr hsum)
    _ = _ := by
      have hzero : (∫ x, z x ∂μG) = 0 := h (testMul θ φ)
      rw [hzero, add_zero, integral_finsetSum _ (fun i _ ↦ hd i)]

/-- Upgrade local square integrability to local $H^1$ when the distributional
Laplacian is zero. Every relatively compact subdomain uses a compact cutoff
equal to one on its closure. -/
theorem memSobolevMultiIndexLoc_one_of_harmonic_testFunction {Ω : Opens V} {f : V → ℝ}
    (hf : LocallyMemLpOn f 2 Ω volume)
    (h : ∀ κ : 𝓓(Ω, ℝ), (∫ x, κ.negLaplacian x * f x ∂μG) = 0) :
    MemSobolevMultiIndexLoc basisE f 1 2 Ω volume := by
  intro O hOcompact hOΩ
  obtain ⟨θ, hθ, hone, hc, hs⟩ :=
    hOcompact.exists_contDiff_eqOn_one_hasCompactSupport Ω.isOpen hOΩ
  let κ : 𝓓(Ω, ℝ) := ⟨θ, hθ, hc, hs⟩
  obtain ⟨u, hu⟩ := exists_sobolevOne_cutoff_of_harmonic_testFunction hf h κ
  have huv := (memSobolevMultiIndex u).mono_set (le_top : O ≤ G)
  apply huv.congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono (show (O : Set V) ⊆ G from subset_univ _) le_rfl)
    hu, ae_restrict_mem O.isOpen.measurableSet] with x hx hxO
  have hxone : θ x = 1 := hone (subset_closure hxO)
  exact hx.trans (by change θ x * f x = f x; rw [hxone, one_mul])

/-- A compact smooth test's bundled negative Laplacian is the negative of
its Cartesian Laplacian as a smooth function. -/
theorem testFunction_negLaplacian_eq_neg_laplacian {Ω : Opens V} (φ : 𝓓(Ω, ℝ)) (x : V) :
    φ.negLaplacian x = - Δ (φ : V → ℝ) x := by
  rw [TestFunction.negLaplacian_coe,
    laplacian_eq_sum_fderiv_fderiv (Ω := G) (φ.contDiff.of_le (by simp)).contDiffOn
      (x := x) (by trivial)]

private theorem wholeTestPartial_coe {O : Opens V} (i : Fin N) (φ : 𝓓(O, ℝ)) :
    ⇑(wholeTestPartial i φ) = fun x ↦ fderiv ℝ (φ : V → ℝ) x (EuclideanSpace.single i 1) :=
  funext (testPartial_coe_at i φ)

set_option maxHeartbeats 800000 in
-- The finite-sum integration uses both derivative and bundled-test coercions.
/-- Testing the weak gradient of an $H^1$ function against the gradient of
a compact smooth test is the same as testing its value against the negative
Laplacian of the test. -/
theorem weakGradient_integral_eq_negLaplacian_testFunction {O : Opens V}
    (u : SobolevEuclidean N 1 2 O) (φ : 𝓓(O, ℝ)) :
    (∫ x in (O : Set V), ∑ i, weakDeriv u (MultiIndexLE.single i) x *
        fderiv ℝ (φ : V → ℝ) x (EuclideanSpace.single i 1)) =
      ∫ x in (O : Set V), φ.negLaplacian x * fn u x := by
  let e (i : Fin N) := EuclideanSpace.single i (1 : ℝ)
  let q (i : Fin N) := wholeTestPartial i φ
  let d (i : Fin N) := wholeTestPartial i (q i)
  have hd (i : Fin N) :
      (∫ x in (O : Set V), q i x * weakDeriv u (MultiIndexLE.single i) x) =
        -(∫ x in (O : Set V), d i x * fn u x) := by
    have h := (SobolevEuclidean.hasWeakIteratedLineDerivOn_fn_single u i).integral_smul_eq (q i)
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, pow_one, smul_eq_mul,
      neg_one_mul] at h
    rw [show (d i : V → ℝ) = fun x ↦ fderiv ℝ (q i : V → ℝ) x (e i)
      from wholeTestPartial_coe i (q i)]
    linarith only [h]
  have hI (i : Fin N) : Integrable (fun x ↦ q i x * weakDeriv u (MultiIndexLE.single i) x)
      (volume.restrict (O : Set V)) :=
    ((q i).integrable_smul ((Lp.memLp _).locallyIntegrableOn one_le_two)).restrict
  have hJ (i : Fin N) : Integrable (fun x ↦ d i x * fn u x)
      (volume.restrict (O : Set V)) :=
    ((d i).integrable_smul ((memLp u).locallyIntegrableOn one_le_two)).restrict
  have hsum : (∑ i, ∫ x in (O : Set V), q i x * weakDeriv u (MultiIndexLE.single i) x) =
      - (∑ i, ∫ x in (O : Set V), d i x * fn u x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hd i
  calc
    _ = ∫ x in (O : Set V), ∑ i, q i x * weakDeriv u (MultiIndexLE.single i) x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [show (q i : V → ℝ) = _ from wholeTestPartial_coe i φ, mul_comm]
    _ = - (∑ i, ∫ x in (O : Set V), d i x * fn u x) :=
      (integral_finsetSum _ (fun i _ ↦ hI i)).trans hsum
    _ = - (∫ x in (O : Set V), ∑ i, d i x * fn u x) :=
      congrArg Neg.neg (integral_finsetSum _ (fun i _ ↦ hJ i)).symm
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        change -(∑ i, d i x * fn u x) = φ.negLaplacian x * fn u x
        rw [TestFunction.negLaplacian_coe, ← Finset.sum_mul, neg_mul]
        congr 2

/-- A locally square-integrable distributional harmonic function admits a
smooth representative on its open domain. -/
theorem exists_contDiffOn_of_harmonic_testFunction {Ω : Opens V} {f : V → ℝ}
    (hf : LocallyMemLpOn f 2 Ω volume)
    (h : ∀ φ : 𝓓(Ω, ℝ), (∫ x in (G : Set V), φ.negLaplacian x * f x) = 0) :
    ∃ g : V → ℝ, ContDiffOn ℝ ∞ g Ω ∧ f =ᵐ[volume.restrict (Ω : Set V)] g := by
  apply MemSobolevMultiIndexLoc.exists_contDiffOn
  intro m W hWc hWΩ
  obtain ⟨S, _, hSo, hWS, _, hSc, hSΩ, _⟩ :=
    hWc.exists_pos_forall_closedBall_subset Ω.isOpen hWΩ
  let O : Opens V := ⟨S, hSo⟩
  have hv := memSobolevMultiIndexLoc_one_of_harmonic_testFunction hf h O hSc hSΩ
  obtain ⟨u, hu⟩ := hv.exists_sobolevMultiIndex
  let w (i : Fin N) : V → ℝ := weakDeriv u (MultiIndexLE.single i)
  have hw (i : Fin N) : HasWeakIteratedLineDerivOn ![EuclideanSpace.single i 1] (fn u)
      (w i) O volume := SobolevEuclidean.hasWeakIteratedLineDerivOn_fn_single u i
  have htest (φ : 𝓓(O, ℝ)) : (∫ x in (O : Set V), ∑ i, w i x *
      fderiv ℝ (φ : V → ℝ) x (EuclideanSpace.single i 1)) = 0 := by
    let ψ : 𝓓(Ω, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans
        (subset_closure.trans hSΩ)⟩
    have hneg : (ψ.negLaplacian : V → ℝ) = φ.negLaplacian := rfl
    rw [weakGradient_integral_eq_negLaplacian_testFunction u φ]
    calc
      _ = ∫ x in (O : Set V), φ.negLaplacian x * f x := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        rw [hx]
      _ = ∫ x, φ.negLaplacian x * f x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [φ.negLaplacian.eq_zero_of_notMem hx, zero_mul]
      _ = 0 := by
        simpa only [Opens.coe_top, Measure.restrict_univ, hneg] using h ψ
  have hc : ContDiff ℝ ∞ (0 : V → ℝ) := contDiff_const
  have hzero : MemSobolevMultiIndexLoc basisE (0 : V → ℝ) m 2 O volume :=
    hc.contDiffOn.memSobolevMultiIndexLoc (by simp)
  have hall := regularity_interior_higher m (memSobolevMultiIndex u).memSobolevMultiIndexLoc
    hw hzero (fun φ ↦ by simpa only [Pi.zero_apply, zero_mul, integral_zero] using htest φ)
  exact ((hall W hWc hWS).mono_order (Nat.le_add_right m 2)).congr_ae
    (ae_mono (Measure.restrict_mono (subset_closure.trans hWS) le_rfl) hu)

end Elliptic
