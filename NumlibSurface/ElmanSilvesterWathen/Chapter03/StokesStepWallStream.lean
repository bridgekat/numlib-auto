/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepFlatWall
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepStream

/-!
# The prescribed stream equation tested up to a stationary step wall

A smooth scalar test whose support meets only a stationary wall and whose
gradient vanishes on that wall gives an admissible, exactly divergence-free
velocity test. The physical weak Stokes equation then gives the weak
biharmonic identity for the prescribed stream against these tests.
The clamped reflection test is admissible in both physical wall charts.
The same reflection formula gives a smooth biharmonic stream on the open
exterior side of each wall chart.

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. This proves the scalar test identity
  on each physical flat radial wall chart, along with the classical exterior
  candidate. The stream's clamped trace and the weak matching across the wall
  are separate steps toward closed-ray regularity.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 ContinuousLinearMap Elliptic Filter InnerProductSpace MeasureTheory Set
  SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "Ω" => stokesStepOpenDomain
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "H" => SobolevEuclidean 2 1 2 Ω
local notation "μΩ" => volume.restrict stepDomain
local notation "B" => stokesStepBoundaryData
local notation "T" => stokesStepTraceFamily
local notation "Γ[" a "]" => StokesReferenceData.essentialBoundary (example_3_1_2 a)
local notation "β" => (3 * Real.pi / 4)
local notation "X" => stokesStepCornerAnnularPoint
local notation "D" => planarPartial
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : V)

private theorem wallPartial_smooth {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (D i f) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

private theorem wallPartial_comm {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 2) :
    D i (D j f) = D j (D i f) := by
  funext x
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp) x
  have h₂ : ContDiffAt ℝ 2 f x := (hf.of_le (by simp)).contDiffAt
  unfold planarPartial
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_const_apply, comp_zero, zero_add, flip_apply]
  exact h₂.isSymmSndFDerivAt (by simp) _ _

private theorem wallPartial_neg (f : V → ℝ) (j : Fin 2) : D j (-f) = -D j f := by
  funext x
  simp only [planarPartial, fderiv_neg, neg_apply, Pi.neg_apply]

private theorem wallLaplacian_eq {f : V → ℝ} (hf : ContDiff ℝ ∞ f) :
    Δ f = D 0 (D 0 f) + D 1 (D 1 f) := by
  funext x
  rw [laplacian_eq_sum_fderiv_fderiv (⊤ : Opens V) (hf.of_le (by simp)).contDiffOn
    (show x ∈ (⊤ : Opens V) from trivial), Fin.sum_univ_two]
  rfl

private theorem wallLaplacian_props {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (Δ f) ∧ HasCompactSupport (Δ f) ∧ tsupport (Δ f) ⊆ tsupport f := by
  rw [wallLaplacian_eq hf]
  have hr := Elliptic.laplacianRep_props hf hc
  simp only [Fin.sum_univ_two] at hr
  exact hr

private theorem wallLaplacian_partial {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    Δ (D i f) = D i (Δ f) := by
  have hi := wallPartial_smooth hf i
  have h₀ := wallPartial_smooth (wallPartial_smooth hf 0) 0
  have h₁ := wallPartial_smooth (wallPartial_smooth hf 1) 1
  rw [wallLaplacian_eq hi, wallLaplacian_eq hf,
    wallPartial_comm hf 0 i, wallPartial_comm hf 1 i,
    wallPartial_comm (wallPartial_smooth hf 0) 0 i,
    wallPartial_comm (wallPartial_smooth hf 1) 1 i]
  funext x
  change _ = fderiv ℝ (D 0 (D 0 f) + D 1 (D 1 f)) x (e i)
  rw [fderiv_add (h₀.differentiable (by simp) x) (h₁.differentiable (by simp) x)]
  rfl

private theorem integrable_wallTest_mul {f q : V → ℝ} (hf : MemLp f 2 μΩ)
    (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) :
    Integrable (fun x ↦ f x * q x) μΩ :=
  hf.integrable_mul (hq.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μΩ) hqc)

private theorem green_on_stationaryWall {a : ℝ} {u : U}
    (ht : ∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[a] u) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
      fun x ↦ (example_3_1_2 a).wallVelocity x i)
    {O : Set V} (hw : ∀ x ∈ frontier stepDomain ∩ O,
      x ∈ Γ[a] ∧ (example_3_1_2 a).wallVelocity x = 0)
    {q : V → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) (hO : tsupport q ⊆ O)
    (i j : Fin 2) :
    (∫ x, weakDeriv (u i) (MultiIndexLE.single j) x * q x ∂μΩ) +
      (∫ x, fn (u i) x * D j q x ∂μΩ) = 0 := by
  have ht_i := ht i
  rw [stokesBoundaryTrace_apply] at ht_i
  have hfull := (poissonBoundaryTrace_ae_eq T Γ[a] (u i)).symm.trans ht_i
  have hfull' := (ae_restrict_iff' (measurableSet_stokesStepEssential a)).1 hfull
  have hbdy : (∫ x, (T).traceL 2 ENNReal.ofNat_ne_top (u i) x * q x * (B).ν x j ∂(B).σ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hfull', (B).ae_mem_frontier] with x hx hxF
    change (T).traceL 2 ENNReal.ofNat_ne_top (u i) x * q x * (B).ν x j = 0
    by_cases hxO : x ∈ O
    · obtain ⟨hxΓ, hval⟩ := hw x ⟨hxF, hxO⟩
      rw [hx hxΓ, hval, PiLp.zero_apply, zero_mul, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hxO (hO h)), mul_zero, zero_mul]
  exact ((T).green_contDiff 2 ENNReal.ofNat_ne_top (u i) q (hq.of_le (by simp)) hc j).trans hbdy

private theorem wallDirichletForm_eq {a : ℝ} {u : U}
    (ht : ∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[a] u) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
      fun x ↦ (example_3_1_2 a).wallVelocity x i)
    {O : Set V} (hw : ∀ x ∈ frontier stepDomain ∩ O,
      x ∈ Γ[a] ∧ (example_3_1_2 a).wallVelocity x = 0)
    {q : V → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) (hO : tsupport q ⊆ O)
    {w : H} (hwq : fn w =ᵐ[μΩ] q) (i : Fin 2) :
    dirichletForm Ω (u i) w = -(∫ x, fn (u i) x * Δ q x ∂μΩ) := by
  have hpair (j : Fin 2) :
      ⟪weakDeriv (u i) (MultiIndexLE.single j), weakDeriv w (MultiIndexLE.single j)⟫_ℝ =
        ∫ x, weakDeriv (u i) (MultiIndexLE.single j) x * D j q x ∂μΩ := by
    rw [L2.inner_eq_integral_mul]
    exact integral_congr_ae ((EventuallyEq.rfl).mul
      (SobolevEuclidean.weakDeriv_single_ae_eq_fderiv w (hq.of_le (by simp)) hwq j))
  have hparts (j : Fin 2) :
      (∫ x, weakDeriv (u i) (MultiIndexLE.single j) x * D j q x ∂μΩ) =
        -(∫ x, fn (u i) x * D j (D j q) x ∂μΩ) := by
    have he := green_on_stationaryWall ht hw (wallPartial_smooth hq j)
      (hc.fderiv_apply ℝ (e j)) ((tsupport_fderiv_apply_subset ℝ (e j)).trans hO) i j
    linarith only [he]
  have hI (j : Fin 2) : Integrable (fun x ↦ fn (u i) x * D j (D j q) x) μΩ :=
    integrable_wallTest_mul (memLp (u i)) (wallPartial_smooth (wallPartial_smooth hq j) j)
      ((hc.fderiv_apply ℝ (e j)).fderiv_apply ℝ (e j))
  rw [dirichletForm_apply_inner, Fin.sum_univ_two, hpair, hpair, hparts, hparts, ← neg_add,
    ← integral_add (hI 0) (hI 1)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by
    change fn (u i) x * D 0 (D 0 q) x + fn (u i) x * D 1 (D 1 q) x =
      fn (u i) x * Δ q x
    rw [wallLaplacian_eq hq, Pi.add_apply, mul_add]

set_option maxHeartbeats 900000 in
-- Sobolev component coercions occur in the trace, divergence and velocity form.
/-- Rotation of the gradient of an ambient clamped test is a solenoidal
test of the weak step problem. Its velocity form is the negative pairing of
the weak vorticity with the test's Laplacian. -/
private theorem stepWall_weakCurl_test {a : ℝ} {u : U} {p : P}
    (ht : ∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[a] u) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
      fun x ↦ (example_3_1_2 a).wallVelocity x i)
    (hmom : ∀ v : (stokesBoundaryTrace Ω T Γ[a]).ker,
      stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0)
    {O : Set V} (hw : ∀ x ∈ frontier stepDomain ∩ O,
      x ∈ Γ[a] ∧ (example_3_1_2 a).wallVelocity x = 0)
    {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hO : tsupport φ ⊆ O)
    (hclamp : ∀ x ∈ frontier stepDomain ∩ O, fderiv ℝ φ x = 0) :
    (∫ x, (weakDeriv (u 1) (MultiIndexLE.single 0) x -
      weakDeriv (u 0) (MultiIndexLE.single 1) x) * Δ φ x ∂μΩ) = 0 := by
  let q : Fin 2 → V → ℝ := ![D 1 φ, -D 0 φ]
  have hq (i : Fin 2) : ContDiff ℝ ∞ (q i) := by
    fin_cases i
    · exact wallPartial_smooth hφ 1
    · exact (wallPartial_smooth hφ 0).neg
  have hqc (i : Fin 2) : HasCompactSupport (q i) := by
    fin_cases i
    · exact hc.fderiv_apply ℝ (e 1)
    · exact (hc.fderiv_apply ℝ (e 0)).neg
  have hqs (i : Fin 2) : tsupport (q i) ⊆ O := by
    fin_cases i
    · exact (tsupport_fderiv_apply_subset ℝ (e 1)).trans hO
    · change tsupport (-D 0 φ) ⊆ O
      rw [tsupport_neg]
      exact (tsupport_fderiv_apply_subset ℝ (e 0)).trans hO
  have hqzero (i : Fin 2) (x : V) (hx : x ∈ Γ[a]) : q i x = 0 := by
    by_cases hxO : x ∈ O
    · have hz := hclamp x ⟨hx.1, hxO⟩
      fin_cases i
      · change fderiv ℝ φ x (e 1) = 0
        rw [hz, zero_apply]
      · change -(fderiv ℝ φ x (e 0)) = 0
        rw [hz, zero_apply, neg_zero]
    · exact image_eq_zero_of_notMem_tsupport fun hs ↦ hxO (hqs i hs)
  have hLift (i : Fin 2) : ∃ w : H, fn w =ᵐ[μΩ] q i :=
    SobolevEuclidean.exists_fn_ae_eq_of_contDiff stokesStepDomain_bounded (hq i)
  choose w hwq using hLift
  let v : U := WithLp.toLp 2 w
  have hv : v ∈ (stokesBoundaryTrace Ω T Γ[a]).ker := by
    change stokesBoundaryTrace Ω T Γ[a] v = 0
    apply PiLp.ext
    intro i
    rw [stokesBoundaryTrace_apply, PiLp.zero_apply]
    apply Lp.ext
    change (poissonBoundaryTrace T Γ[a] (w i) : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
      ((0 : Lp ℝ 2 ((B).σ.restrict Γ[a])) : V → ℝ)
    have htw := (T).traceL_ae_eq 2 ENNReal.ofNat_ne_top (w i) (q i) (hwq i)
      (hq i).continuous.continuousOn
    refine (poissonBoundaryTrace_ae_eq T Γ[a] (w i)).trans ?_
    filter_upwards [ae_restrict_of_ae htw, ae_restrict_mem (measurableSet_stokesStepEssential a),
      Lp.coeFn_zero ℝ 2 ((B).σ.restrict Γ[a])] with x htx hx hzero
    rw [htx, hqzero i x hx]
    exact hzero.symm
  have hd (i j : Fin 2) :
      (weakDeriv (v i) (MultiIndexLE.single j) : V → ℝ) =ᵐ[μΩ] D j (q i) :=
    SobolevEuclidean.weakDeriv_single_ae_eq_fderiv (w i) ((hq i).of_le (by simp)) (hwq i) j
  have hdiv : stokesDivergence Ω v = 0 := by
    rw [stokesDivergence_apply, Fin.sum_univ_two]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (weakDeriv (v 0) (MultiIndexLE.single 0))
      (weakDeriv (v 1) (MultiIndexLE.single 1)), hd 0 0, hd 1 1,
      Lp.coeFn_zero ℝ 2 μΩ] with x hadd h₀ h₁ hzero
    change (0 : P) x = 0 at hzero
    rw [hadd, Pi.add_apply, h₀, h₁, hzero]
    change D 0 (D 1 φ) x + D 1 (-D 0 φ) x = 0
    rw [wallPartial_neg, wallPartial_comm hφ 0 1, Pi.neg_apply, add_neg_cancel]
  have hm : stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0 := hmom ⟨v, hv⟩
  have hpressure : stokesPressureForm Ω p v = 0 := by
    simp only [stokesPressureForm, bilinearComp_apply, id_apply, innerSL_apply_apply,
      hdiv, inner_zero_right]
  have hform (i : Fin 2) : dirichletForm Ω (u i) (v i) =
      -(∫ x, fn (u i) x * Δ (q i) x ∂μΩ) :=
    wallDirichletForm_eq ht hw (hq i) (hqc i) (hqs i) (hwq i) i
  rw [hpressure, sub_zero, stokesVelocityForm_apply, Fin.sum_univ_two, hform, hform] at hm
  have hΔ := wallLaplacian_props hφ hc
  have hparts₀ := green_on_stationaryWall ht hw hΔ.1 hΔ.2.1 (hΔ.2.2.trans hO) 0 1
  have hparts₁ := green_on_stationaryWall ht hw hΔ.1 hΔ.2.1 (hΔ.2.2.trans hO) 1 0
  have hlap₀ : Δ (q 0) = D 1 (Δ φ) := wallLaplacian_partial hφ 1
  have hlap₁ : Δ (q 1) = -D 0 (Δ φ) :=
    InnerProductSpace.laplacian_neg.trans (congrArg Neg.neg (wallLaplacian_partial hφ 0))
  rw [hlap₀, hlap₁] at hm
  simp only [Pi.neg_apply, mul_neg, integral_neg, neg_neg] at hm
  have hI (i j : Fin 2) :
      Integrable (fun x ↦ weakDeriv (u i) (MultiIndexLE.single j) x * Δ φ x) μΩ :=
    integrable_wallTest_mul (Lp.memLp _) hΔ.1 hΔ.2.1
  have he : (∫ x, (weakDeriv (u 1) (MultiIndexLE.single 0) x -
      weakDeriv (u 0) (MultiIndexLE.single 1) x) * Δ φ x ∂μΩ) =
      (∫ x, weakDeriv (u 1) (MultiIndexLE.single 0) x * Δ φ x ∂μΩ) -
        (∫ x, weakDeriv (u 0) (MultiIndexLE.single 1) x * Δ φ x ∂μΩ) := by
    simp_rw [sub_mul]
    exact integral_sub (hI 1 0) (hI 0 1)
  rw [he]
  linarith only [hm, hparts₀, hparts₁]

/-- The physical weak vorticity pairs to zero with the Laplacian of every
smooth scalar test supported in a radial wall chart whose gradient
vanishes on the wall. The tests may reach the wall. -/
theorem stokesStepCornerRay_weakClampedBiharmonic {a : ℝ} {u : U} {p : P}
    (ht : ∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[a] u) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
      fun x ↦ (example_3_1_2 a).wallVelocity x i)
    (hmom : ∀ v : (stokesBoundaryTrace Ω T Γ[a]).ker,
      stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0)
    {r θ R : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ ({-β, β} : Set ℝ))
    (hR : R ≤ min r (1 - r)) {φ : V → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hO : tsupport φ ⊆ Metric.ball (X r θ) R)
    (hclamp : ∀ x ∈ frontier stepDomain ∩ Metric.ball (X r θ) R, fderiv ℝ φ x = 0) :
    (∫ x, (weakDeriv (u 1) (MultiIndexLE.single 0) x -
      weakDeriv (u 0) (MultiIndexLE.single 1) x) * Δ φ x ∂μΩ) = 0 := by
  obtain ⟨_, _, _, hwall⟩ := stokesStepCornerRay_flatChart hr hθ hR
  exact stepWall_weakCurl_test ht hmom (hwall a) hφ hc hO hclamp

/-- The actual smooth stream gradient and Hessian have finite physical
$L^2$ energy up to the radial walls. Its gradient is the rotated velocity,
and its Hessian is obtained from the weak velocity gradient. -/
theorem stokesStep_streamDerivativeEnergy {u : U} {v : Fin 2 → V → ℝ} {ψ zeta : V → ℝ}
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) Ω ∧ fn (u i) =ᵐ[μΩ] v i)
    (hstream : vorticityAndStreamFunction stepDomain
      (fun x ↦ WithLp.toLp 2 (fun i ↦ v i x)) zeta ψ) :
    (∀ i : Fin 2, MemLp (D i ψ) 2 μΩ) ∧
      ∀ i j : Fin 2, MemLp (D j (D i ψ)) 2 μΩ := by
  have h₀ : EqOn (D 0 ψ) (-v 1) stepDomain := by
    intro x hx
    have h := (hstream x hx).2.1
    change v 1 x = -D 0 ψ x at h
    change D 0 ψ x = -v 1 x
    rw [h, neg_neg]
  have h₁ : EqOn (D 1 ψ) (v 0) stepDomain :=
    fun x hx ↦ (hstream x hx).1.symm
  have hvLp (i : Fin 2) : MemLp (v i) 2 μΩ := (memLp (u i)).ae_eq (hv i).2
  have hvDeriv (i j : Fin 2) : MemLp (D j (v i)) 2 μΩ := by
    have hweak := weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω
      ((hv i).1.of_le (by simp)) (hv i).2 j
    exact (Lp.memLp (weakDeriv (u i) (MultiIndexLE.single j))).ae_eq hweak
  constructor
  · intro i
    fin_cases i
    · exact (hvLp 1).neg.ae_eq ((ae_restrict_iff' isOpen_stepDomain.measurableSet).2
          (Eventually.of_forall h₀.symm))
    · exact (hvLp 0).ae_eq ((ae_restrict_iff' isOpen_stepDomain.measurableSet).2
          (Eventually.of_forall h₁.symm))
  · intro i j
    have hDeriv₀ : EqOn (D j (D 0 ψ)) (-(D j (v 1))) stepDomain := by
      intro x hx
      have he := (h₀.eventuallyEq_of_mem (isOpen_stepDomain.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
      change fderiv ℝ (D 0 ψ) x (e j) = _
      rw [he, fderiv_neg, neg_apply]
      rfl
    have hDeriv₁ : EqOn (D j (D 1 ψ)) (D j (v 0)) stepDomain := by
      intro x hx
      have he := (h₁.eventuallyEq_of_mem (isOpen_stepDomain.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
      exact congrArg (fun L : V →L[ℝ] ℝ ↦ L (e j)) he
    fin_cases i
    · exact (hvDeriv 1 j).neg.ae_eq
        ((ae_restrict_iff' isOpen_stepDomain.measurableSet).2
          (Eventually.of_forall hDeriv₀.symm))
    · exact (hvDeriv 0 j).ae_eq
        ((ae_restrict_iff' isOpen_stepDomain.measurableSet).2
          (Eventually.of_forall hDeriv₁.symm))

set_option maxHeartbeats 900000 in
-- Keep the trace, weak momentum and smooth stream representatives of the same pair.
/-- The actual prescribed weak solution has an interior smooth stream that
satisfies the scalar biharmonic variational identity on each flat radial wall
chart. Its test class includes smooth clamped tests supported across the wall. -/
theorem example_3_1_2_exists_weakSolution_with_clampedStreamTests (a : ℝ) :
    ∃ (u : U) (p : P) (v : Fin 2 → V → ℝ) (ψ zeta : V → ℝ),
      (∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[a] u) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
        fun x ↦ (example_3_1_2 a).wallVelocity x i) ∧
      stokesDivergence Ω u = 0 ∧
      (∀ w : (stokesBoundaryTrace Ω T Γ[a]).ker,
        stokesVelocityForm Ω u w - stokesPressureForm Ω p w = 0) ∧
      (∀ i, ContDiffOn ℝ ∞ (v i) Ω ∧ fn (u i) =ᵐ[μΩ] v i) ∧
      ContDiffOn ℝ ∞ ψ stepDomain ∧
      (∀ i : Fin 2, MemLp (D i ψ) 2 μΩ) ∧
      (∀ i j : Fin 2, MemLp (D j (D i ψ)) 2 μΩ) ∧
      vorticityAndStreamFunction stepDomain (fun x ↦ WithLp.toLp 2 (fun i ↦ v i x)) zeta ψ ∧
      (∀ x ∈ stepDomain, Δ zeta x = 0 ∧ Δ ψ x + zeta x = 0) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ ({-β, β} : Set ℝ), ∀ R ≤ min r (1 - r), ∀ φ : V → ℝ,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball (X r θ) R →
        (∀ x ∈ frontier stepDomain ∩ Metric.ball (X r θ) R, fderiv ℝ φ x = 0) →
        (∫ x, Δ ψ x * Δ φ x ∂μΩ) = 0 := by
  obtain ⟨u, p, ht, hdiv, hmom, v, ψ, zeta, hv, hψ, hstream, hΔ⟩ :=
    example_3_1_2_exists_weakSolution_with_smoothStream a
  obtain ⟨hGradient, hHessian⟩ := stokesStep_streamDerivativeEnergy hv hstream
  refine ⟨u, p, v, ψ, zeta, ht, hdiv, hmom, hv, hψ, hGradient, hHessian, hstream, hΔ, ?_⟩
  intro r hr θ hθ R hR φ hφ hc hO hclamp
  have hv10 := weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω
    ((hv 1).1.of_le (by simp)) (hv 1).2 0
  have hv01 := weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω
    ((hv 0).1.of_le (by simp)) (hv 0).2 1
  have hc_eq : (fun x ↦ Δ ψ x * Δ φ x) =ᵐ[μΩ]
      (fun x ↦ -((weakDeriv (u 1) (MultiIndexLE.single 0) x -
        weakDeriv (u 0) (MultiIndexLE.single 1) x) * Δ φ x)) := by
    filter_upwards [hv10, hv01, ae_restrict_mem isOpen_stepDomain.measurableSet] with x hx hy hxd
    have hz := (hstream x hxd).2.2
    change zeta x = D 0 (v 1) x - D 1 (v 0) x at hz
    have he : Δ ψ x = -zeta x := eq_neg_of_add_eq_zero_left (hΔ x hxd).2
    change Δ ψ x * Δ φ x =
      -((weakDeriv (u 1) (MultiIndexLE.single 0) x -
        weakDeriv (u 0) (MultiIndexLE.single 1) x) * Δ φ x)
    rw [hx, hy, he, hz, neg_mul]
    rfl
  rw [integral_congr_ae hc_eq, integral_neg,
    stokesStepCornerRay_weakClampedBiharmonic ht hmom hr hθ hR hφ hc hO hclamp, neg_zero]

/-- The scalar test arising in reflection across the coordinate wall
`x i = 0`. With reflected test `f`, its correction to the original test
is $-f+2x_i\partial_i f-x_i^2\Delta f$. -/
def clampedBiharmonicReflectionTest (i : Fin 2) (φ : V → ℝ) (x : V) : ℝ :=
  let f := φ ∘ hyperplaneReflection (e i)
  φ x - f x + 2 * x i * D i f x - x i * x i * Δ f x

private theorem wall_inner_single (x : V) (i : Fin 2) : ⟪x, e i⟫_ℝ = x i := by
  simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]

private theorem wallReflection_fixed (i : Fin 2) {x : V} (hx : x i = 0) :
    hyperplaneReflection (e i) x = x :=
  hyperplaneReflection_apply_of_inner_eq_zero (e i) ((wall_inner_single x i).trans hx)

private theorem wallProjection_direction (i j : Fin 2) :
    (EuclideanSpace.proj i) (e j) = if i = j then 1 else 0 := by
  change (e j) i = _
  by_cases h : i = j
  · subst j
    simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, h]

private theorem wallLaplacian_smooth {f : V → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Δ f) := by
  rw [wallLaplacian_eq hf]
  exact (wallPartial_smooth (wallPartial_smooth hf 0) 0).add
    (wallPartial_smooth (wallPartial_smooth hf 1) 1)

private theorem wallPartial_add {f g : V → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (i : Fin 2) : D i (f + g) = D i f + D i g := by
  funext x
  simp only [planarPartial, fderiv_add (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), add_apply, Pi.add_apply]

private theorem wallPartial_mul {f g : V → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (i : Fin 2) : D i (f * g) = g * D i f + f * D i g := by
  funext x
  simp only [planarPartial, fderiv_mul (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), smul_apply, smul_eq_mul, add_apply, Pi.add_apply, Pi.mul_apply]
  ring

private theorem wallLaplacian_mul {f g : V → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : V) :
    Δ (f * g) x = g x * Δ f x + f x * Δ g x +
      2 * (D 0 f x * D 0 g x + D 1 f x * D 1 g x) := by
  have hsecond (j : Fin 2) : D j (D j (f * g)) =
      (D j f * D j g + g * D j (D j f)) +
        (D j g * D j f + f * D j (D j g)) := by
    erw [wallPartial_mul hf hg j,
      wallPartial_add (hg.mul (wallPartial_smooth hf j)) (hf.mul (wallPartial_smooth hg j)),
      wallPartial_mul hg (wallPartial_smooth hf j), wallPartial_mul hf (wallPartial_smooth hg j)]
  erw [wallLaplacian_eq (hf.mul hg), wallLaplacian_eq hf, wallLaplacian_eq hg, hsecond 0, hsecond 1]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

private theorem wallPartial_coord (i j : Fin 2) :
    D j (EuclideanSpace.proj i : V → ℝ) = fun _ ↦ if i = j then 1 else 0 := by
  funext x
  exact (congrArg (fun A : V →L[ℝ] ℝ ↦ A (e j)) (EuclideanSpace.proj i).hasFDerivAt.fderiv).trans
    (wallProjection_direction i j)

private theorem wallLaplacian_coord (i : Fin 2) :
    Δ (EuclideanSpace.proj i : V → ℝ) = 0 := by
  rw [wallLaplacian_eq ((EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff),
    wallPartial_coord i 0, wallPartial_coord i 1]
  funext x
  simp [planarPartial]

private theorem wallLaplacian_coord_mul (i : Fin 2) {f : V → ℝ} (hf : ContDiff ℝ ∞ f) :
    Δ ((EuclideanSpace.proj i : V → ℝ) * f) =
      (fun x ↦ x i * Δ f x + 2 * D i f x) := by
  funext x
  rw [wallLaplacian_mul ((EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff) hf,
    wallLaplacian_coord, wallPartial_coord i 0, wallPartial_coord i 1]
  fin_cases i <;> simp

private theorem wallLaplacian_coord_sq_mul (i : Fin 2) {f : V → ℝ} (hf : ContDiff ℝ ∞ f) :
    Δ ((EuclideanSpace.proj i : V → ℝ) * (EuclideanSpace.proj i : V → ℝ) * f) =
      (fun x ↦ x i * x i * Δ f x + 4 * x i * D i f x + 2 * f x) := by
  let n : V → ℝ := EuclideanSpace.proj i
  have hn : ContDiff ℝ ∞ n := (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff
  funext x
  change Δ (n * n * f) x = n x * n x * Δ f x + 4 * n x * D i f x + 2 * f x
  erw [mul_assoc, wallLaplacian_coord_mul i (hn.mul hf), wallLaplacian_coord_mul i hf,
    wallPartial_mul hn hf, wallPartial_coord i i]
  simp only [Pi.add_apply, Pi.mul_apply, ite_true, mul_one]
  change n x * (n x * Δ f x + 2 * D i f x) + 2 * (f x + n x * D i f x) = _
  ring

private theorem wallLaplacian_add {f g : V → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Δ (f + g) = Δ f + Δ g :=
  funext fun _ ↦ (hf.of_le (by simp)).contDiffAt.laplacian_add (hg.of_le (by simp)).contDiffAt

private theorem wallLaplacian_sub {f g : V → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Δ (f - g) = Δ f - Δ g :=
  funext fun _ ↦ (hf.of_le (by simp)).contDiffAt.laplacian_sub (hg.of_le (by simp)).contDiffAt

private theorem wallLaplacian_smul (a : ℝ) {f : V → ℝ} (hf : ContDiff ℝ ∞ f) :
    Δ (a • f) = a • Δ f :=
  funext fun _ ↦ laplacian_smul a (hf.of_le (by simp)).contDiffAt

set_option maxHeartbeats 700000 in
-- Explicit derivatives through nested scalar operations require elaboration.
/-- The biharmonic operator on the clamped reflected test involves only
the original and reflected biharmonic source and derivatives of the latter. -/
theorem clampedBiharmonicReflectionTest_biharmonic (i : Fin 2) {φ : V → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : V) :
    let f := φ ∘ hyperplaneReflection (e i)
    let g := Δ (Δ f)
    Δ (Δ (clampedBiharmonicReflectionTest i φ)) x =
      Δ (Δ φ) x - 5 * g x - 6 * x i * D i g x - x i * x i * Δ g x := by
  let f : V → ℝ := φ ∘ hyperplaneReflection (e i)
  let n : V → ℝ := EuclideanSpace.proj i
  have hn : ContDiff ℝ ∞ n := (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff
  have hf : ContDiff ℝ ∞ f := hφ.comp (hyperplaneReflection (e i)).toContinuousLinearEquiv.contDiff
  have hDf := wallPartial_smooth hf i
  have hΔf := wallLaplacian_smooth hf
  have hDΔf := wallPartial_smooth hΔf i
  have hΔΔf := wallLaplacian_smooth hΔf
  have hfirst : Δ (clampedBiharmonicReflectionTest i φ) =
      Δ φ - (3 : ℝ) • Δ f - (2 : ℝ) • (n * D i (Δ f)) - n * n * Δ (Δ f) +
        (4 : ℝ) • D i (D i f) := by
    have hsplit : clampedBiharmonicReflectionTest i φ =
        φ - f + (2 : ℝ) • (n * D i f) - n * n * Δ f := by
      funext y
      change φ y - f y + 2 * n y * D i f y - n y * n y * Δ f y =
        φ y - f y + 2 * (n y * D i f y) - n y * n y * Δ f y
      ring
    have hsub : ContDiff ℝ ∞ (φ - f) := hφ.sub hf
    have hprod : ContDiff ℝ ∞ (n * D i f) := hn.mul hDf
    have hsmul : ContDiff ℝ ∞ ((2 : ℝ) • (n * D i f)) := hprod.const_smul (2 : ℝ)
    have hsum : ContDiff ℝ ∞ (φ - f + (2 : ℝ) • (n * D i f)) := hsub.add hsmul
    have hsq : ContDiff ℝ ∞ (n * n * Δ f) := (hn.mul hn).mul hΔf
    rw [hsplit, wallLaplacian_sub hsum hsq, wallLaplacian_add hsub hsmul,
      wallLaplacian_sub hφ hf, wallLaplacian_smul 2 hprod,
      wallLaplacian_coord_mul i hDf, wallLaplacian_coord_sq_mul i hΔf, wallLaplacian_partial hf i]
    funext y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    change Δ φ y - Δ f y + 2 * (n y * D i (Δ f) y + 2 * D i (D i f) y) -
        (n y * n y * Δ (Δ f) y + 4 * n y * D i (Δ f) y + 2 * Δ f y) = _
    ring
  change Δ (Δ (clampedBiharmonicReflectionTest i φ)) x =
    Δ (Δ φ) x - 5 * Δ (Δ f) x - 6 * n x * D i (Δ (Δ f)) x - n x * n x * Δ (Δ (Δ f)) x
  have h3 : ContDiff ℝ ∞ ((3 : ℝ) • Δ f) := hΔf.const_smul (3 : ℝ)
  have hp : ContDiff ℝ ∞ (n * D i (Δ f)) := hn.mul hDΔf
  have h2 : ContDiff ℝ ∞ ((2 : ℝ) • (n * D i (Δ f))) := hp.const_smul (2 : ℝ)
  have hA : ContDiff ℝ ∞ (Δ φ - (3 : ℝ) • Δ f) := (wallLaplacian_smooth hφ).sub h3
  have hB : ContDiff ℝ ∞ (Δ φ - (3 : ℝ) • Δ f - (2 : ℝ) • (n * D i (Δ f))) := hA.sub h2
  have hsq : ContDiff ℝ ∞ (n * n * Δ (Δ f)) := (hn.mul hn).mul hΔΔf
  have hC : ContDiff ℝ ∞
      (Δ φ - (3 : ℝ) • Δ f - (2 : ℝ) • (n * D i (Δ f)) - n * n * Δ (Δ f)) := hB.sub hsq
  have h4 : ContDiff ℝ ∞ ((4 : ℝ) • D i (D i f)) := (wallPartial_smooth hDf i).const_smul (4 : ℝ)
  rw [hfirst, wallLaplacian_add hC h4, wallLaplacian_sub hB hsq, wallLaplacian_sub hA h2,
    wallLaplacian_sub (wallLaplacian_smooth hφ) h3,
    wallLaplacian_smul 3 hΔf, wallLaplacian_smul 2 hp,
    wallLaplacian_smul 4 (wallPartial_smooth hDf i),
    wallLaplacian_coord_mul i hDΔf, wallLaplacian_coord_sq_mul i hΔΔf,
    wallLaplacian_partial hDf i, wallLaplacian_partial hf i, wallLaplacian_partial hΔf i]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change Δ (Δ φ) x - 3 * Δ (Δ f) x -
    2 * (n x * D i (Δ (Δ f)) x + 2 * D i (D i (Δ f)) x) -
    (n x * n x * Δ (Δ (Δ f)) x + 4 * n x * D i (Δ (Δ f)) x + 2 * Δ (Δ f) x) +
    4 * D i (D i (Δ f)) x = _
  ring

private theorem wallLaplacian_congr_nhds {f g : V → ℝ} {x : V}
    (h : f =ᶠ[𝓝 x] g) : Δ f =ᶠ[𝓝 x] Δ g := by
  filter_upwards [h.iteratedFDeriv ℝ 2] with y hy
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, hy]

/-- The harmonic vorticity gives the classical biharmonic equation at each
physical interior point. -/
theorem stokesStep_stream_biharmonic_of_vorticity {ψ ζ : V → ℝ}
    (h : ∀ x ∈ stepDomain, Δ ζ x = 0 ∧ Δ ψ x + ζ x = 0) :
    ∀ x ∈ stepDomain, Δ (Δ ψ) x = 0 := by
  intro x hx
  have hψ : Δ ψ =ᶠ[𝓝 x] -ζ := by
    filter_upwards [isOpen_stepDomain.mem_nhds hx] with y hy
    exact eq_neg_of_add_eq_zero_left (h y hy).2
  rw [(wallLaplacian_congr_nhds hψ).eq_of_nhds, laplacian_neg, Pi.neg_apply, (h x hx).1, neg_zero]

private theorem wall_locally_smooth {O : Set V} (hO : IsOpen O) {ψ : V → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ O) {x : V} (hx : x ∈ O) :
    ∃ g : V → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] ψ := by
  obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 hO x hx
  have hhalf : Metric.closedBall x (R / 2) ⊆ O :=
    (Metric.closedBall_subset_ball (by linarith : R / 2 < R)).trans hRO
  obtain ⟨χ, hχ, hχ1, _, hχO⟩ :=
    (isCompact_closedBall x (R / 2)).exists_contDiff_eqOn_one_hasCompactSupport hO hhalf
  refine ⟨fun y ↦ χ y * ψ y, contDiff_iff_contDiffAt.2 fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ O
    · exact hχ.contDiffAt.mul (hψ.contDiffAt (hO.mem_nhds hy))
    · have hzero : (fun z ↦ χ z * ψ z) =ᶠ[𝓝 y] (0 : V → ℝ) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
          (show y ∉ tsupport χ from fun hh ↦ hy (hχO hh))] with z hz
        simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul, Pi.zero_apply]
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq hzero
  · filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < R / 2)] with y hy
    rw [show χ y = 1 from hχ1 (Metric.ball_subset_closedBall hy), one_mul]

/-- The classical exterior candidate obtained by reflecting the stream across
the coordinate wall. Its defining values use only the reflected stream. -/
def clampedBiharmonicReflectedStream (i : Fin 2) (ψ : V → ℝ) (x : V) : ℝ :=
  let f := ψ ∘ hyperplaneReflection (e i)
  (-f x) + 2 * x i * D i f x - x i * x i * Δ f x

set_option maxHeartbeats 600000 in
-- Laplacian locality and the two reflected derivatives use distinct coercions.
/-- At any point reflected into the smooth biharmonic region, the exterior
formula is smooth and is classically biharmonic. This is a local assertion on
the reflected open side, with no transmission condition on the wall. -/
theorem clampedBiharmonicReflectedStream_offWall (i : Fin 2) {O : Set V}
    (hO : IsOpen O) {ψ : V → ℝ} (hψ : ContDiffOn ℝ ∞ ψ O)
    (hΔψ : ∀ y ∈ O, Δ (Δ ψ) y = 0) {x : V}
    (hx : hyperplaneReflection (e i) x ∈ O) :
    ContDiffAt ℝ ∞ (clampedBiharmonicReflectedStream i ψ) x ∧
      Δ (Δ (clampedBiharmonicReflectedStream i ψ)) x = 0 := by
  let S := hyperplaneReflection (e i)
  obtain ⟨g, hg, hlocal⟩ := wall_locally_smooth hO hψ hx
  have hS : Tendsto S (𝓝 x) (𝓝 (S x)) := S.continuous.continuousAt
  have hef : g ∘ S =ᶠ[𝓝 x] ψ ∘ S := hlocal.comp_tendsto hS
  have heq : clampedBiharmonicReflectedStream i g =ᶠ[𝓝 x] clampedBiharmonicReflectedStream i ψ := by
    filter_upwards [hef, hef.fderiv (𝕜 := ℝ), wallLaplacian_congr_nhds hef] with y hval hd hΔ
    change -(g ∘ S) y + 2 * y i * fderiv ℝ (g ∘ S) y (e i) - y i * y i * Δ (g ∘ S) y =
      -(ψ ∘ S) y + 2 * y i * fderiv ℝ (ψ ∘ S) y (e i) - y i * y i * Δ (ψ ∘ S) y
    rw [hval, hd, hΔ]
  have hb : Δ (Δ g) =ᶠ[𝓝 (S x)] (0 : V → ℝ) := by
    filter_upwards [wallLaplacian_congr_nhds (wallLaplacian_congr_nhds hlocal),
      hO.mem_nhds hx] with y hy hyO
    exact hy.trans (hΔψ y hyO)
  have hcomm (k : V → ℝ) : Δ (k ∘ S) = (Δ k) ∘ S :=
    funext (S.laplacian_comp_right k)
  have hbg : Δ (Δ (g ∘ S)) =ᶠ[𝓝 x] (0 : V → ℝ) := by
    rw [hcomm (g : V → ℝ), hcomm (Δ g)]
    exact hb.comp_tendsto hS
  let n : V → ℝ := EuclideanSpace.proj i
  have hn : ContDiff ℝ ∞ n := (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff
  have hf : ContDiff ℝ ∞ (g ∘ S) := hg.comp S.toContinuousLinearEquiv.contDiff
  have hs : ContDiff ℝ ∞ (clampedBiharmonicReflectedStream i g) :=
    (hf.neg.add ((contDiff_const.mul hn).mul (wallPartial_smooth hf i))).sub
      ((hn.mul hn).mul (wallLaplacian_smooth hf))
  refine ⟨hs.contDiffAt.congr_of_eventuallyEq heq.symm, ?_⟩
  have hsum : clampedBiharmonicReflectionTest i g = g + clampedBiharmonicReflectedStream i g := by
    funext y
    change g y - (g ∘ S) y + 2 * y i * D i (g ∘ S) y - y i * y i * Δ (g ∘ S) y =
      g y + (-(g ∘ S) y + 2 * y i * D i (g ∘ S) y - y i * y i * Δ (g ∘ S) y)
    ring
  have hzeroD : D i (Δ (Δ (g ∘ S))) x = 0 := by
    unfold planarPartial
    rw [hbg.fderiv_eq (𝕜 := ℝ)]
    simp
  have hzeroΔ : Δ (Δ (Δ (g ∘ S))) x = 0 := by
    have hz := (wallLaplacian_congr_nhds hbg).eq_of_nhds
    simpa only [show Δ (0 : V → ℝ) = 0 from laplacian_const (c := (0 : ℝ)),
      Pi.zero_apply] using hz
  have ht := clampedBiharmonicReflectionTest_biharmonic i hg x
  change Δ (Δ (clampedBiharmonicReflectionTest i g)) x =
    Δ (Δ g) x - 5 * Δ (Δ (g ∘ S)) x - 6 * x i * D i (Δ (Δ (g ∘ S))) x -
      x i * x i * Δ (Δ (Δ (g ∘ S))) x at ht
  rw [hsum, wallLaplacian_add hg hs,
    wallLaplacian_add (wallLaplacian_smooth hg) (wallLaplacian_smooth hs),
    hbg.eq_of_nhds, hzeroD, hzeroΔ] at ht
  rw [← (wallLaplacian_congr_nhds (wallLaplacian_congr_nhds heq)).eq_of_nhds]
  simp only [Pi.add_apply, Pi.zero_apply, mul_zero, sub_zero] at ht
  linarith only [ht]

/-- The reflected scalar test has zero value and zero full first derivative
on the flat wall. These are the clamped data for the scalar test. -/
theorem clampedBiharmonicReflectionTest_wall (i : Fin 2) {φ : V → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {x : V} (hx : x i = 0) :
    clampedBiharmonicReflectionTest i φ x = 0 ∧
      fderiv ℝ (clampedBiharmonicReflectionTest i φ) x = 0 := by
  let S := hyperplaneReflection (e i)
  let f : V → ℝ := φ ∘ S
  let N : V →L[ℝ] ℝ := EuclideanSpace.proj i
  let n : V → ℝ := N
  have hSx : S x = x := wallReflection_fixed i hx
  have hf : ContDiff ℝ ∞ f := hφ.comp S.toContinuousLinearEquiv.contDiff
  have hfc : HasCompactSupport f := hc.comp_homeomorph S.toHomeomorph
  have hΔ := (wallLaplacian_props hf hfc).1
  have hval : f x = φ x := congrArg φ hSx
  have hn : n x = 0 := hx
  have hfd (j : Fin 2) : fderiv ℝ f x (e j) =
      if i = j then -(fderiv ℝ φ x (e j)) else fderiv ℝ φ x (e j) := by
    rw [show fderiv ℝ f x (e j) = fderiv ℝ φ (S x) (S (e j)) from
      fderiv_comp_hyperplaneReflection_apply (v := e i) (hφ.of_le (by simp)) x (e j), hSx]
    by_cases hij : i = j
    · subst j
      simp [S]
    · have hz' : (e j) i = 0 := (wallProjection_direction i j).trans (ite_eq_right hij)
      have hz : ⟪e j, e i⟫_ℝ = 0 := (wall_inner_single (e j) i).trans hz'
      have hSj : S (e j) = e j := hyperplaneReflection_apply_of_inner_eq_zero (e i) hz
      rw [hSj, ite_eq_right hij]
  constructor
  · change φ x - f x + 2 * n x * D i f x - n x * n x * Δ f x = 0
    rw [hval, hn]
    ring
  · have hφ' := (hφ.differentiable (by simp) x).hasFDerivAt
    have hf' := (hf.differentiable (by simp) x).hasFDerivAt
    have hn' : HasFDerivAt n N x := N.hasFDerivAt
    have hD' := ((wallPartial_smooth hf i).differentiable (by simp) x).hasFDerivAt
    have hΔ' := (hΔ.differentiable (by simp) x).hasFDerivAt
    have ht := (((hφ'.sub hf').add
      (((hasFDerivAt_const (2 : ℝ) x).mul hn').mul hD')).sub ((hn'.mul hn').mul hΔ')).fderiv
    let A := fderiv ℝ (clampedBiharmonicReflectionTest i φ) x
    have hA (j : Fin 2) : A (e j) = 0 := by
      calc
        A (e j) = fderiv ℝ φ x (e j) - fderiv ℝ f x (e j) +
            2 * D i f x * (EuclideanSpace.proj i) (e j) := by
          change fderiv ℝ (φ - f + (fun _ : V ↦ (2 : ℝ)) * n * D i f - n * n * Δ f)
            x (e j) = _
          rw [ht]
          simp only [Pi.mul_apply, sub_apply, add_apply, smul_apply, smul_eq_mul, zero_apply,
            hn, mul_zero, zero_mul, zero_add, add_zero, sub_zero, N]
          ring
        _ = 0 := by
          by_cases hij : i = j
          · subst j
            rw [hfd i, wallProjection_direction, ite_eq_left rfl, ite_eq_left rfl]
            change fderiv ℝ φ x (e i) - -fderiv ℝ φ x (e i) +
              2 * fderiv ℝ f x (e i) * 1 = 0
            rw [hfd i, ite_eq_left rfl]
            ring
          · rw [hfd j, wallProjection_direction, ite_eq_right hij, ite_eq_right hij]
            ring
    apply ContinuousLinearMap.ext
    intro y
    change A y = (0 : V →L[ℝ] ℝ) y
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    calc
      A y = A (∑ j, b.repr y j • b j) := congrArg A (b.sum_repr y).symm
      _ = _ := by
        simp only [map_sum, map_smul, b, EuclideanSpace.basisFun_toBasis_apply,
          hA, smul_zero, Finset.sum_const_zero, zero_apply]

/-- The reflected clamped test retains compact support in any ball centered
on the wall that already contains the original test's support. -/
theorem clampedBiharmonicReflectionTest_support (i : Fin 2) {φ : V → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ : V} (hx₀ : x₀ i = 0) {R : ℝ} (hs : tsupport φ ⊆ Metric.ball x₀ R) :
    ContDiff ℝ ∞ (clampedBiharmonicReflectionTest i φ) ∧
      HasCompactSupport (clampedBiharmonicReflectionTest i φ) ∧
      tsupport (clampedBiharmonicReflectionTest i φ) ⊆ Metric.ball x₀ R := by
  let S := hyperplaneReflection (e i)
  let f : V → ℝ := φ ∘ S
  let N : V →L[ℝ] ℝ := EuclideanSpace.proj i
  let n : V → ℝ := N
  have hf : ContDiff ℝ ∞ f := hφ.comp S.toContinuousLinearEquiv.contDiff
  have hfc : HasCompactSupport f := hc.comp_homeomorph S.toHomeomorph
  have hn : ContDiff ℝ ∞ n := N.contDiff
  have hD := wallPartial_smooth hf i
  have hΔ := wallLaplacian_props hf hfc
  have htest : ContDiff ℝ ∞ (clampedBiharmonicReflectionTest i φ) :=
    ((hφ.sub hf).add ((contDiff_const.mul hn).mul hD)).sub ((hn.mul hn).mul hΔ.1)
  have hsF : tsupport f ⊆ Metric.ball x₀ R := by
    have he : tsupport f = S ⁻¹' tsupport φ := tsupport_comp_eq_preimage φ S.toHomeomorph
    intro x hx
    have hy : x ∈ S ⁻¹' tsupport φ := he ▸ hx
    have hout := hs hy
    have hd : dist (S x) (S x₀) < R := by
      rw [show S x₀ = x₀ from wallReflection_fixed i hx₀]
      exact hout
    rwa [S.isometry.dist_eq] at hd
  have hsub : tsupport (clampedBiharmonicReflectionTest i φ) ⊆ tsupport φ ∪ tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport φ).union (isClosed_tsupport f))
    intro x hx
    by_contra hnx
    have hzφ : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hh ↦ hnx (Or.inl hh)
    have hzf : f x = 0 := image_eq_zero_of_notMem_tsupport fun hh ↦ hnx (Or.inr hh)
    have hzD : D i f x = 0 := image_eq_zero_of_notMem_tsupport fun hh ↦
      hnx (Or.inr (tsupport_fderiv_apply_subset ℝ (e i) hh))
    have hzΔ : Δ f x = 0 := image_eq_zero_of_notMem_tsupport fun hh ↦ hnx (Or.inr (hΔ.2.2 hh))
    apply (Function.mem_support.1 hx)
    change φ x - f x + 2 * n x * D i f x - n x * n x * Δ f x = 0
    rw [hzφ, hzf, hzD, hzΔ]
    ring
  exact ⟨htest, (hc.union hfc).of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans (union_subset hs hsF)⟩

private theorem wallChart_center_normal_zero (r : ℝ) {θ : ℝ}
    (hθ : θ ∈ ({-β, β} : Set ℝ)) :
    (X r θ) (if θ = -β then (0 : Fin 2) else 1) = 0 := by
  rcases (show θ = -β ∨ θ = β from by simpa using hθ) with rfl | rfl
  · simp [stokesStepCornerAnnularPoint_neg_wall, EuclideanSpace.single]
  · have hne : β ≠ -β := by linarith [Real.pi_pos]
    simp [hne, stokesStepCornerAnnularPoint_pos_wall, EuclideanSpace.single]

/-- The reflected scalar test is admissible on the actual wall chart at
either radial endpoint. The negative-angle wall uses normal coordinate
zero, and the positive-angle wall uses normal coordinate one. -/
theorem stokesStepCornerRay_reflectionTest_admissible {r θ R : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ ({-β, β} : Set ℝ))
    (hR : R ≤ min r (1 - r)) {φ : V → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Metric.ball (X r θ) R) :
    let Q := clampedBiharmonicReflectionTest (if θ = -β then 0 else 1) φ
    ContDiff ℝ ∞ Q ∧ HasCompactSupport Q ∧ tsupport Q ⊆ Metric.ball (X r θ) R ∧
      ∀ x ∈ frontier stepDomain ∩ Metric.ball (X r θ) R, Q x = 0 ∧ fderiv ℝ Q x = 0 := by
  let n : Fin 2 := if θ = -β then 0 else 1
  have hcenter : (X r θ) n = 0 := wallChart_center_normal_zero r hθ
  obtain ⟨hQ, hQc, hQs⟩ := clampedBiharmonicReflectionTest_support n hφ hc hcenter hs
  refine ⟨hQ, hQc, hQs, fun x hx ↦ ?_⟩
  obtain ⟨F, hFN, hF, _⟩ := stokesStepCornerRay_flatChart hr hθ hR
  have hedge := IsBoundaryGraphAt.frontier_inter_ball
    (continuous_const : Continuous (0 : EuclideanSpace ℝ (Fin 1) → ℝ)) hF
  have hzero : (F x) 1 = 0 := (hedge ▸ hx).2
  rw [hFN] at hzero
  have hn : x n = 0 := by
    by_cases h : θ = -β
    · simpa only [n, ite_eq_left h] using hzero
    · simpa only [n, ite_eq_right h] using hzero
  exact clampedBiharmonicReflectionTest_wall n hφ hc hn

/-- On either physical radial wall chart, the exterior candidate for the
prescribed stream is smooth and satisfies the classical biharmonic equation
at every point on the exterior side of the wall-centered ball. -/
theorem stokesStepCornerRay_reflectedStream_offWall {r θ R : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ ({-β, β} : Set ℝ))
    (hR : R ≤ min r (1 - r)) {ψ ζ : V → ℝ} (hψ : ContDiffOn ℝ ∞ ψ stepDomain)
    (h : ∀ y ∈ stepDomain, Δ ζ y = 0 ∧ Δ ψ y + ζ y = 0)
    {x : V} (hx : x ∈ Metric.ball (X r θ) R) :
    let i : Fin 2 := if θ = -β then 0 else 1
    x i < 0 →
      ContDiffAt ℝ ∞ (clampedBiharmonicReflectedStream i ψ) x ∧
        Δ (Δ (clampedBiharmonicReflectedStream i ψ)) x = 0 := by
  let i : Fin 2 := if θ = -β then 0 else 1
  change x i < 0 → _
  intro hxneg
  let S := hyperplaneReflection (e i)
  have hcenter : (X r θ) i = 0 := wallChart_center_normal_zero r hθ
  have hsball : S x ∈ Metric.ball (X r θ) R := by
    rw [← wallReflection_fixed i hcenter, Metric.mem_ball, S.isometry.dist_eq]
    exact hx
  have hnormal : (S x) i = -x i := by
    rw [show S x = x - (2 * x i) • (e i) from
      (hyperplaneReflection_apply_of_norm_eq_one (by simp) x).trans
        (by rw [wall_inner_single]), PiLp.sub_apply, PiLp.smul_apply]
    simp only [EuclideanSpace.single, PiLp.single_eq_same, smul_eq_mul, mul_one]
    ring
  obtain ⟨F, hF, hepi, _⟩ := stokesStepCornerRay_flatChart hr hθ hR
  have hside : S x ∈ F ⁻¹' EuclideanSpace.epigraph (0 : EuclideanSpace ℝ (Fin 1) → ℝ) := by
    change 0 < (F (S x)) 1
    rw [hF, show (if θ = -β then S x 0 else S x 1) = (S x) i from by
      by_cases hθ' : θ = -β <;> simp [i, hθ']]
    linarith only [hnormal, hxneg]
  have hxΩ : S x ∈ stepDomain :=
    (show S x ∈ stepDomain ∩ Metric.ball (X r θ) R from hepi ▸ ⟨hsball, hside⟩).1
  exact clampedBiharmonicReflectedStream_offWall i isOpen_stepDomain hψ
    (stokesStep_stream_biharmonic_of_vorticity h) hxΩ


end

end ElmanSilvesterWathen.Chapter03
