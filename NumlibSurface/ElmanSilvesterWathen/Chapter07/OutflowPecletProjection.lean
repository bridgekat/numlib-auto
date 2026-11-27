/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.FittedQ1Transfer
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowInteriorWind

/-!
# A physical coarse projection estimate in the mixed outflow geometry

The exact diffusion projection onto the fitted rectangular Q₁ space has a
volume error bounded by the physical mesh width times the energy error.
With zero weak normal wind flux, the convection Green identity turns that
volume bound into a quantitative coarse projection comparison. The
solenoidal case gives an estimate proportional to the coarse mesh Péclet
number. This is a coarse correction estimate for the perturbation approach
in §7.3.4 of [elman2014finite].
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter03 Chapter06 Chapter11

noncomputable section

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "V" => FlowSpace 2
local notation "D" => rectangularCavity L H
local notation "B" => rectangularCavityBoundaryData hL hH
local notation "T" => rectangularCavity_traceFamily hL hH
local notation "K" => rectangularOutflowSpace hL hH
local notation "Vol" => volume.restrict (D : Set V)
local notation "H₁" => SobolevEuclidean 2 1 2 D
local notation "H₂" => SobolevEuclidean 2 2 2 D
local notation "F" => poissonL2 D
local notation "V₂" => poissonVolumeValue
local notation "Q" => Elliptic.dirichletForm D

private theorem fittedProjection_exists (a : SesqForm ℝ H₁) (S : Submodule ℝ H₁)
    [CompleteSpace S] {c : ℝ} (hc : 0 < c) (ha : ∀ u ∈ S, c * ‖u‖ ^ 2 ≤ a u u) :
    ∃ P : H₁ →L[ℝ] H₁, (∀ u, P u ∈ S) ∧ ∀ u v, v ∈ S → a (P u) v = a u v := by
  let aS := a.restrict S
  have hS : aS.IsCoerciveWith c :=
    (aS.isCoerciveWith_real_iff c).2 fun v ↦ ha v.val v.property
  obtain ⟨R, hR, _⟩ := aS.exists_solutionEquiv hc hS
  let r := (ContinuousLinearMap.compL ℝ S H₁ ℝ).flip S.subtypeL
  let P := S.subtypeL ∘L R.toContinuousLinearMap ∘L r ∘L a
  exact ⟨P, fun u ↦ (R (r (a u))).property, fun u v hv ↦ hR (r (a u)) ⟨v, hv⟩⟩

private theorem scalar_divergence_pair_bound (d : Lp ℝ ⊤ Vol) (u v : H₁) :
    |∫ x, d x * fn u x * fn v x ∂Vol| ≤ ‖d‖ * ‖V₂ v‖ * ‖V₂ u‖ := by
  let M := (ContinuousLinearMap.mul ℝ ℝ).holder 2 d (V₂ v)
  have he : (∫ x, d x * fn u x * fn v x ∂Vol) = ⟪M, V₂ u⟫_ℝ := by
    rw [poissonL2_inner]
    apply integral_congr_ae
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) d (V₂ v)] with x hx
    change d x * fn u x * fn v x = M x * fn u x
    rw [show M x = d x * fn v x from hx]
    ring
  rw [he]
  have hM : ‖M‖ ≤ ‖d‖ * ‖V₂ v‖ := by
    refine ((ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le d (V₂ v)).trans ?_
    calc
      _ ≤ 1 * ‖d‖ * ‖V₂ v‖ := by
        gcongr
        exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
      _ = _ := by rw [one_mul]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))

private theorem zeroNormalWind_green (q : RectangularInteriorWind hL hH) (u v : H₁) :
    convectionForm D q.wind u v + convectionForm D q.wind v u +
      (∫ x, q.divergence x * fn u x * fn v x ∂Vol) = 0 := by
  have h := convectionForm_green_weakWind B T
    (rectangularCavity_hasSmoothDensity hL hH) q.normal_zero u v
  refine h.trans ?_
  rw [← integral_zero (μ := (B).σ) (α := V) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero ℝ ⊤ (B).σ] with x hx
  rw [hx]
  simp

private theorem pecletProjection_convection_bound (q : RectangularInteriorWind hL hH)
    {P : ℝ} (u v : H₁) (hv : ‖V₂ v‖ ≤ P * gradNorm v) :
    |convectionForm D q.wind u v| ≤
      (‖q.wind‖ + P * ‖q.divergence‖) * gradNorm v * ‖V₂ u‖ := by
  have h := zeroNormalWind_green hL hH q u v
  have he : convectionForm D q.wind u v =
      -(convectionForm D q.wind v u + (∫ x, q.divergence x * fn u x * fn v x ∂Vol)) := by
    linarith only [h]
  have hdiv := scalar_divergence_pair_bound (L := L) (H := H) q.divergence u v
  rw [he, abs_neg]
  calc
    _ ≤ |convectionForm D q.wind v u| +
        |∫ x, q.divergence x * fn u x * fn v x ∂Vol| := abs_add_le _ _
    _ ≤ ‖q.wind‖ * gradNorm v * ‖V₂ u‖ + ‖q.divergence‖ * ‖V₂ v‖ * ‖V₂ u‖ :=
      add_le_add (abs_convectionForm_le D q.wind v u) hdiv
    _ ≤ ‖q.wind‖ * gradNorm v * ‖V₂ u‖ + ‖q.divergence‖ * (P * gradNorm v) * ‖V₂ u‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) (norm_nonneg _))
    _ = _ := by ring

/-- The gradient coercivity margin for an essentially bounded zero-normal
wind with bounded weak divergence on the homogeneous physical trace space. -/
def outflowPecletMargin (ε P d : ℝ) : ℝ := ε - P ^ 2 * d / 2

private theorem pecletProjection_coercive (q : RectangularInteriorWind hL hH)
    {ε P : ℝ} (u : H₁) (hp : ‖V₂ u‖ ≤ P * gradNorm u) :
    outflowPecletMargin ε P ‖q.divergence‖ * gradNorm u ^ 2 ≤
      convectionDiffusionForm D ε q.wind u u := by
  have h := zeroNormalWind_green hL hH q u u
  have hdiv := (le_abs_self (∫ x, q.divergence x * fn u x * fn u x ∂Vol)).trans
    (scalar_divergence_pair_bound (L := L) (H := H) q.divergence u u)
  have hdiv' : (∫ x, q.divergence x * fn u x * fn u x ∂Vol) ≤
      (P ^ 2 * ‖q.divergence‖) * gradNorm u ^ 2 := by
    calc
      _ ≤ ‖q.divergence‖ * ‖V₂ u‖ * ‖V₂ u‖ := hdiv
      _ = ‖q.divergence‖ * ‖V₂ u‖ ^ 2 := by ring
      _ ≤ ‖q.divergence‖ * (P * gradNorm u) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) (norm_nonneg _)
      _ = _ := by ring
  rw [convectionDiffusionForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq]
  unfold outflowPecletMargin
  linarith only [h, hdiv']

private theorem diffusionResidual_volume {S : Submodule ℝ H₁}
    {b : ℝ} (hb : 0 ≤ b)
    (hinterp : ∀ z : H₂, poissonH2ToH1 z ∈ K →
      ∃ zₕ ∈ S, gradNorm (poissonH2ToH1 z - zₕ) ≤ b * Real.sqrt (poissonHessianSq z))
    (e : H₁) (he : e ∈ K) (horth : ∀ v ∈ S, Q e v = 0) :
    ‖V₂ e‖ ≤ b * outflowRectanglePoissonHessianBound L H * gradNorm e := by
  let C := outflowRectanglePoissonHessianBound L H
  have hC : 0 ≤ C := by unfold C outflowRectanglePoissonHessianBound; positivity
  by_cases hn : ‖V₂ e‖ = 0
  · rw [hn]
    positivity [gradNorm_nonneg e]
  have hp : 0 < ‖V₂ e‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  obtain ⟨z, hz, hnz, hl, hess⟩ := outflowRectangle_poissonH2 hL hH (V₂ e)
  obtain ⟨zₕ, hzh, hap⟩ := hinterp z hz
  have hdual := rectangularOutflow_green hL hH z e he
  rw [hnz, hl, inner_zero_left, add_zero, real_inner_self_eq_norm_sq] at hdual
  have hsym : Q e (poissonH2ToH1 z) = Q (poissonH2ToH1 z) e := by
    simpa using Elliptic.dirichletForm_isHermitian D e (poissonH2ToH1 z)
  have hv : Q e (poissonH2ToH1 z - zₕ) = ‖V₂ e‖ ^ 2 := by
    rw [map_sub, horth zₕ hzh, sub_zero, hsym, hdual]
  have hbnd := calc
    ‖V₂ e‖ ^ 2 = Q e (poissonH2ToH1 z - zₕ) := hv.symm
    _ ≤ |Q e (poissonH2ToH1 z - zₕ)| := le_abs_self _
    _ ≤ gradNorm e * gradNorm (poissonH2ToH1 z - zₕ) :=
      Elliptic.abs_dirichletForm_le D e _
    _ ≤ gradNorm e * (b * (C * ‖V₂ e‖)) :=
      mul_le_mul_of_nonneg_left (hap.trans (mul_le_mul_of_nonneg_left hess hb))
        (gradNorm_nonneg _)
    _ = (b * C * gradNorm e) * ‖V₂ e‖ := by ring
  apply le_of_mul_le_mul_right _ hp
  simpa only [← pow_two] using hbnd

private theorem diffusionResidual_grad {S : Submodule ℝ H₁} {u r : H₁} (hr : r ∈ S)
    (horth : ∀ v ∈ S, Q (u - r) v = 0) : gradNorm (u - r) ≤ gradNorm u := by
  let e := u - r
  change gradNorm e ≤ _
  by_cases h : gradNorm e = 0
  · rw [h]
    exact gradNorm_nonneg _
  have hp : 0 < gradNorm e := lt_of_le_of_ne (gradNorm_nonneg _) (Ne.symm h)
  have hw : Q e e = Q e u := by
    change Q e (u - r) = _
    rw [map_sub, horth r hr, sub_zero]
  have hbnd := calc
    gradNorm e ^ 2 = Q e e := (Elliptic.dirichletForm_self_eq_gradNorm_sq D e).symm
    _ = Q e u := hw
    _ ≤ |Q e u| := le_abs_self _
    _ ≤ gradNorm e * gradNorm u := Elliptic.abs_dirichletForm_le D e u
  apply le_of_mul_le_mul_left _ hp
  simpa only [← pow_two] using hbnd

/-- The physical outlet trace obeys a multiplicative volume-to-gradient
bound. The left-wall essential trace removes the other end of the normal
direction, and the horizontal wall fluxes cancel. -/
theorem rectangularOutletTrace_sq_le_volume_grad (u : H₁) (hu : u ∈ K) :
    ‖rectangularOutletTrace hL hH u‖ ^ 2 ≤ 2 * ‖V₂ u‖ * gradNorm u := by
  let Γ := rectangularOutflowEssential L H
  let N := CavityWall.right.face L H
  let t := (T).traceL 2 ENNReal.ofNat_ne_top u
  let v := rectangularOutletTrace hL hH u
  let d := weakDeriv u (MultiIndexLE.single (0 : Fin 2))
  let flux (x : V) := t x * t x * (B).ν x 0
  have hΓ : MeasurableSet Γ := measurableSet_rectangularOutflowEssential L H
  have hμ : (B).σ.restrict Γᶜ = (B).σ.restrict N := by
    apply Measure.restrict_congr_set
    filter_upwards [(B).ae_mem_frontier, rectangularOutflow_natural_ae_eq hL hH] with x hx hn
    apply propext
    exact (show x ∈ Γᶜ ↔ x ∈ frontier (D : Set V) \ Γ from
      ⟨fun ht ↦ ⟨hx, ht⟩, fun ht ↦ ht.2⟩).trans (Iff.of_eq hn)
  have hInt : Integrable flux (B).σ := by
    have h := (B).memLp_ν_apply_mul (Lp.memLp t) 0
    refine (h.integrable_mul (Lp.memLp t)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [flux, Pi.mul_apply]
    ring
  have ht : (t : V → ℝ) =ᵐ[(B).σ.restrict Γ] 0 :=
    (poissonBoundaryTrace_ae_eq T Γ u).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.1 (show poissonBoundaryTrace T Γ u = 0 from hu))
  have hzero : (∫ x in Γ, flux x ∂(B).σ) = 0 := by
    rw [← integral_zero (μ := (B).σ.restrict Γ) (α := V) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    simp only [flux, show t x = 0 from hx, zero_mul]
  have hF : (∫ x, flux x ∂(B).σ) = ‖v‖ ^ 2 := by
    rw [← integral_add_compl hΓ hInt, hzero, zero_add, hμ, ← real_inner_self_eq_norm_sq,
      L2.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (CavityWall.right.measurableSet_face L H),
      poissonBoundaryTrace_ae_eq T N u] with x hx hv
    have hn : (B).ν x 0 = 1 := by
      change rectangularCavityNormal L H x 0 = 1
      rw [rectangularCavityNormal_eq_wall hL hH .right hx]
      simp [CavityWall.normal, planeVector]
    change flux x = v x * v x
    simp only [flux, hn, mul_one, show v x = t x from hv]
  have hg := (T).green 2 2 ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top u u (0 : Fin 2)
  change (∫ x, d x * fn u x ∂Vol) + (∫ x, fn u x * d x ∂Vol) =
    ∫ x, flux x ∂(B).σ at hg
  have h₁ : (∫ x, d x * fn u x ∂Vol) = ⟪d, V₂ u⟫_ℝ := (L2.inner_eq_integral_mul _ _).symm
  have h₂ : (∫ x, fn u x * d x ∂Vol) = ⟪d, V₂ u⟫_ℝ := by
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm (fn u x) (d x))).trans h₁
  rw [h₁, h₂, hF] at hg
  change ‖v‖ ^ 2 ≤ _
  have h : ⟪d, V₂ u⟫_ℝ ≤ ‖V₂ u‖ * gradNorm u := by
    calc
      _ ≤ ‖d‖ * ‖V₂ u‖ := real_inner_le_norm _ _
      _ ≤ gradNorm u * ‖V₂ u‖ :=
        mul_le_mul_of_nonneg_right (norm_weakDeriv_single_le_gradNorm u 0) (norm_nonneg _)
      _ = _ := mul_comm _ _
  linarith only [hg, h]

private theorem outletTrace_le_of_volumeBound (u : H₁) (hu : u ∈ K) {c : ℝ}
    (hc : 0 ≤ c) (hb : ‖V₂ u‖ ≤ c * gradNorm u) :
    ‖rectangularOutletTrace hL hH u‖ ≤ Real.sqrt (2 * c) * gradNorm u := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (gradNorm_nonneg u))).1
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * c)]
  calc
    _ ≤ 2 * ‖V₂ u‖ * gradNorm u := rectangularOutletTrace_sq_le_volume_grad hL hH u hu
    _ ≤ 2 * (c * gradNorm u) * gradNorm u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (gradNorm_nonneg _)
    _ = _ := by ring

private theorem fittedMesh_nonneg {I : Type*} [Fintype I] [Nonempty I]
    (mesh : PoissonQ1MeshData D I) : 0 ≤ mesh.mesh.meshSize := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact ((mesh.mesh.cells i).width_pos.trans_le
    ((le_max_left _ _).trans (mesh.mesh.size_le_meshSize i))).le

/-- A diffusion-orthogonal residual on the actual fitted Q₁ mesh has an
$O(h)$ volume bound and an $O(\sqrt h)$ physical outlet-trace bound, both
relative to its gradient norm. -/
theorem rectangularOutflow_Q1_diffusionResidual :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {I : Type*} [Fintype I] [Nonempty I]
      (mesh : PoissonQ1MeshData D I), mesh.traceD.ker = K →
      ∀ {β : ℝ}, 0 ≤ β → (∀ i, (mesh.mesh.cells i).aspect ≤ β) →
      ∀ e : H₁, e ∈ K → (∀ v ∈ mesh.free, Q e v = 0) →
        let b := A * β * mesh.mesh.meshSize * outflowRectanglePoissonHessianBound L H
        ‖V₂ e‖ ≤ b * gradNorm e ∧
        ‖rectangularOutletTrace hL hH e‖ ≤ Real.sqrt (2 * b) * gradNorm e := by
  obtain ⟨A, hA, hI⟩ := fittedQ1HomogeneousInterpolation
  refine ⟨A, hA, ?_⟩
  intro I _ _ mesh ht β hβ hs e he horth b
  have hmesh := fittedMesh_nonneg mesh
  have hvol : ‖V₂ e‖ ≤ b * gradNorm e :=
    diffusionResidual_volume hL hH (by positivity : 0 ≤ A * β * mesh.mesh.meshSize)
      (fun z hz ↦ hI mesh (rectangularCavity_isSobolevExtensionDomainAll hL hH) hβ hmesh
        hs le_rfl z (ht.symm ▸ hz)) e he horth
  have hb : 0 ≤ b := by dsimp [b]; unfold outflowRectanglePoissonHessianBound; positivity
  exact ⟨hvol, outletTrace_le_of_volumeBound hL hH e he hb hvol⟩

private theorem h1_coercivity_of_gradient {u : H₁} {P c energy : ℝ} (hP : 0 < P)
    (hc : 0 ≤ c) (hp : ‖u‖ ≤ P * gradNorm u) (h : c * gradNorm u ^ 2 ≤ energy) :
    (c / P ^ 2) * ‖u‖ ^ 2 ≤ energy := by
  calc
    _ ≤ (c / P ^ 2) * (P * gradNorm u) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2)
        (div_nonneg hc (sq_nonneg P))
    _ = c * gradNorm u ^ 2 := by field_simp
    _ ≤ _ := h

/-- Gradient-norm factor for the physical difference of the two coarse
projections. The parameters $s$ and $d$ are the essential-supremum norms
of the wind and its weak divergence. -/
def outflowQ1ProjectionFactor (L H A β h ε P s d : ℝ) : ℝ :=
  (A * β * h) * outflowRectanglePoissonHessianBound L H * (s + P * d) /
    outflowPecletMargin ε P d

/-- For a solenoidal wind the coarse-gradient factor is exactly a geometric
constant times twice the chapter's mesh Péclet number. -/
theorem outflowQ1ProjectionFactor_solenoidal (L H A β h P : ℝ) {ε s : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ s) :
    outflowQ1ProjectionFactor L H A β h ε P s 0 =
      (2 * A * β * outflowRectanglePoissonHessianBound L H) * meshPecletNumber s h ε := by
  unfold outflowQ1ProjectionFactor outflowPecletMargin meshPecletNumber
    AdvectionDiffusion.localPeclet
  rw [abs_of_nonneg hs]
  simp only [mul_zero, zero_div, sub_zero, add_zero]
  field_simp

set_option maxHeartbeats 1600000 in
-- Assemble the conforming coarse maps and compare their physical residuals.
/-- On every fitted rectangular Q₁ mesh with the correct physical trace kernel,
the exact convection–diffusion and diffusion coarse projections obey an
explicit mesh-width operator bound. The shape constant and physical Poincaré
constant can be chosen independently of the mesh, diffusivity and wind.
The wind is essentially bounded, with bounded weak divergence and zero
weak normal trace. A positive gradient coercivity margin is required. -/
theorem rectangularOutflow_Q1_pecletProjection :
    ∃ A P : ℝ, 0 ≤ A ∧ 0 < P ∧
      ∀ {I : Type*} [Fintype I] [Nonempty I] (mesh : PoissonQ1MeshData D I),
        mesh.traceD.ker = K →
        ∀ {β : ℝ}, 0 ≤ β → (∀ i, (mesh.mesh.cells i).aspect ≤ β) →
        ∀ (q : RectangularInteriorWind hL hH) {ε : ℝ}, 0 < ε →
          0 < outflowPecletMargin ε P ‖q.divergence‖ →
          let a := convectionDiffusionForm D ε q.wind
          let δ := outflowQ1ProjectionFactor L H A β mesh.mesh.meshSize ε P
            ‖q.wind‖ ‖q.divergence‖
          ∃ R U : H₁ →L[ℝ] H₁,
            (∀ u, R u ∈ mesh.free) ∧ (∀ u, U u ∈ mesh.free) ∧
            (∀ u v, v ∈ mesh.free → Q (R u) v = Q u v) ∧
            (∀ u v, v ∈ mesh.free → a (U u) v = a u v) ∧
            (∀ u ∈ K, gradNorm (U u - R u) ≤ δ * gradNorm u) ∧
            ‖(U - R).comp (K).subtypeL‖ ≤ P * δ := by
  obtain ⟨A, hA, hI⟩ := fittedQ1HomogeneousInterpolation
  obtain ⟨P, hP, hp⟩ := rectangularOutflow_poincare hL hH
  refine ⟨A, P, hA, hP, ?_⟩
  intro I _ _ mesh ht β hβ hshape q ε hε hγ a δ
  let S := mesh.free
  let γ := outflowPecletMargin ε P ‖q.divergence‖
  let b := A * β * mesh.mesh.meshSize
  let C := outflowRectanglePoissonHessianBound L H
  let M := ‖q.wind‖ + P * ‖q.divergence‖
  have hmesh := fittedMesh_nonneg mesh
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hC : 0 ≤ C := by unfold C outflowRectanglePoissonHessianBound; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hδ : 0 ≤ δ := div_nonneg (mul_nonneg (mul_nonneg hb hC) hM) hγ.le
  have hS : S ≤ K := by rw [← ht]; exact inf_le_right
  have hv (v : H₁) (hv : v ∈ K) : ‖V₂ v‖ ≤ P * gradNorm v :=
    (norm_fnL_apply_le v).trans (hp v hv)
  let : FiniteDimensional ℝ S := Module.Basis.finiteDimensional_of_finite (fittedQ1FreeBasis mesh)
  let : CompleteSpace S := FiniteDimensional.complete ℝ S
  have hQcoer (u : H₁) (hu : u ∈ S) : (1 / P ^ 2) * ‖u‖ ^ 2 ≤ Q u u :=
    h1_coercivity_of_gradient hP zero_le_one (hp u (hS hu)) (by
      rw [one_mul, Elliptic.dirichletForm_self_eq_gradNorm_sq])
  have hAcoer (u : H₁) (hu : u ∈ S) : (γ / P ^ 2) * ‖u‖ ^ 2 ≤ a u u :=
    h1_coercivity_of_gradient hP hγ.le (hp u (hS hu))
      (pecletProjection_coercive hL hH q u (hv u (hS hu)))
  obtain ⟨R, hR, hr⟩ := fittedProjection_exists Q S (by positivity) hQcoer
  obtain ⟨U, hU, hu⟩ := fittedProjection_exists a S (div_pos hγ (sq_pos_of_pos hP)) hAcoer
  have hint (z : H₂) (hz : poissonH2ToH1 z ∈ K) :
      ∃ zₕ ∈ S, gradNorm (poissonH2ToH1 z - zₕ) ≤ b * Real.sqrt (poissonHessianSq z) :=
    hI mesh (rectangularCavity_isSobolevExtensionDomainAll hL hH) hβ hmesh
      hshape le_rfl z (ht.symm ▸ hz)
  have hgrad (u : H₁) (huk : u ∈ K) : gradNorm (U u - R u) ≤ δ * gradNorm u := by
    let e := u - R u
    let z := U u - R u
    have he := (K).sub_mem huk (hS (hR u))
    have hz := S.sub_mem (hU u) (hR u)
    have horth (v : H₁) (hv : v ∈ S) : Q e v = 0 := by
      change Q (u - R u) v = 0
      rw [map_sub Q, sub_apply, hr u v hv, sub_self]
    have hEg : gradNorm e ≤ gradNorm u := diffusionResidual_grad (hR u) horth
    have hEv : ‖V₂ e‖ ≤ b * C * gradNorm u :=
      (diffusionResidual_volume hL hH hb hint e he horth).trans
        (mul_le_mul_of_nonneg_left hEg (mul_nonneg hb hC))
    have hzA : a z z = convectionForm D q.wind e z := by
      have hzE : a z z = a e z := by
        change a (U u - R u) z = a (u - R u) z
        rw [map_sub a, map_sub a, sub_apply, sub_apply, hu u z hz]
      rw [hzE]
      change convectionDiffusionForm D ε q.wind e z = _
      rw [convectionDiffusionForm_apply, horth z hz, mul_zero, zero_add]
    have hBound : γ * gradNorm z ^ 2 ≤ M * gradNorm z * (b * C * gradNorm u) := by
      calc
        _ ≤ a z z := pecletProjection_coercive hL hH q z (hv z (hS hz))
        _ = convectionForm D q.wind e z := hzA
        _ ≤ |convectionForm D q.wind e z| := le_abs_self _
        _ ≤ M * gradNorm z * ‖V₂ e‖ := pecletProjection_convection_bound hL hH q e z
          (hv z (hS hz))
        _ ≤ _ := mul_le_mul_of_nonneg_left hEv (mul_nonneg hM (gradNorm_nonneg _))
    change gradNorm z ≤ δ * gradNorm u
    by_cases hz0 : gradNorm z = 0
    · rw [hz0]
      exact mul_nonneg hδ (gradNorm_nonneg _)
    have hzpos : 0 < gradNorm z := lt_of_le_of_ne (gradNorm_nonneg _) (Ne.symm hz0)
    have hCancel : gradNorm z * (γ * gradNorm z) ≤
        gradNorm z * (b * C * M * gradNorm u) := by
      convert hBound using 1 <;> ring
    calc
      _ ≤ (b * C * M * gradNorm u) / γ :=
        (le_div_iff₀ hγ).2 (by
          change gradNorm z * γ ≤ _
          rw [mul_comm (gradNorm z) γ]
          exact le_of_mul_le_mul_left hCancel hzpos)
      _ = _ := by change _ = (b * C * M / γ) * gradNorm u; ring
  refine ⟨R, U, hR, hU, hr, hu, hgrad, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hP.le hδ)
  intro u
  change ‖U u.val - R u.val‖ ≤ P * δ * ‖u.val‖
  have hmem := hS (S.sub_mem (hU u.val) (hR u.val))
  calc
    _ ≤ P * gradNorm (U u.val - R u.val) := hp _ hmem
    _ ≤ P * (δ * gradNorm u.val) := mul_le_mul_of_nonneg_left (hgrad _ u.property) hP.le
    _ = P * δ * gradNorm u.val := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (gradNorm_le_norm _) (mul_nonneg hP.le hδ)


private theorem outflowProfile_flux_bound (p : RectangularOutflowProfile hL hH)
    (k : RectangularOutflowProfileBounds hL hH p) (u v : H₁) :
    |∫ x, p.profile (x 1) * rectangularOutletTrace hL hH u x *
      rectangularOutletTrace hL hH v x ∂((B).σ.restrict (CavityWall.right.face L H))| ≤
      (k.value : ℝ) * ‖rectangularOutletTrace hL hH u‖ * ‖rectangularOutletTrace hL hH v‖ := by
  let N := CavityWall.right.face L H
  let σ := (B).σ.restrict N
  let f (x : V) := p.profile (x 1)
  let tu := rectangularOutletTrace hL hH u
  let tv := rectangularOutletTrace hL hH v
  have hC : Continuous f :=
    p.profile_smooth.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  have hbound : ∀ᵐ x ∂σ, ‖f x‖ ≤ k.value := by
    filter_upwards [ae_restrict_mem (CavityWall.right.measurableSet_face L H)] with x hx
    exact k.value_le _ (Ioo_subset_Icc_self hx.2)
  have hM : MemLp f ⊤ σ := MemLp.of_bound hC.aestronglyMeasurable k.value hbound
  let q := hM.toLp f
  let m := (ContinuousLinearMap.mul ℝ ℝ).holder 2 q tu
  have hq : ‖q‖ ≤ k.value := by
    apply Lp.norm_top_le_of_ae_bound k.value.coe_nonneg
    filter_upwards [hM.coeFn_toLp, hbound] with x he hb
    exact (congrArg norm he).le.trans hb
  have hm : ‖m‖ ≤ (k.value : ℝ) * ‖tu‖ := by
    refine ((ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le q tu).trans ?_
    calc
      _ ≤ 1 * (k.value : ℝ) * ‖tu‖ := by
        gcongr
        exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
      _ = _ := by rw [one_mul]
  have hPair : (∫ x, f x * tu x * tv x ∂σ) = ⟪m, tv⟫_ℝ := by
    rw [L2.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) q tu,
      hM.coeFn_toLp] with x hx hqx
    change f x * tu x * tv x = m x * tv x
    rw [show m x = q x * tu x from hx, hqx]
  change |∫ x, f x * tu x * tv x ∂σ| ≤ _
  rw [hPair]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

private theorem outflowProfile_convection_bound (p : RectangularOutflowProfile hL hH)
    (k : RectangularOutflowProfileBounds hL hH p) (u v : H₁) (hv : v ∈ K) :
    |convectionForm D (RectangularOutflowProfile.volumeWind hL hH p) u v| ≤
      ‖RectangularOutflowProfile.volumeWind hL hH p‖ * gradNorm v * ‖V₂ u‖ +
        (k.value : ℝ) * ‖rectangularOutletTrace hL hH u‖ * ‖rectangularOutletTrace hL hH v‖ := by
  let N := CavityWall.right.face L H
  let Γ := rectangularOutflowEssential L H
  let w := RectangularOutflowProfile.volumeWind hL hH p
  let t := (T).traceL 2 ENNReal.ofNat_ne_top
  let J := ∫ x, p.profile (x 1) * rectangularOutletTrace hL hH u x *
    rectangularOutletTrace hL hH v x ∂((B).σ.restrict N)
  have hd : EuclideanSpace.div p.field =ᵐ[Vol] 0 := by
    filter_upwards [ae_restrict_mem (D).isOpen.measurableSet] with x hx
    exact p.div_zero x hx
  have h := convectionForm_symm T (rectangularCavity_hasSmoothDensity hL hH)
    p.wind_smooth.continuous.continuousOn
    (p.wind_smooth.contDiffOn.contDiffOnClosure (D).isOpen) hd
    (measurableSet_rectangularOutflowEssential L H) u v hv
  change convectionForm D w u v + convectionForm D w v u =
    ∫ x, t u x * t v x * ⟪p.field x, (B).ν x⟫_ℝ ∂((B).σ.restrict (frontier (D : Set V) \ Γ)) at h
  rw [Measure.restrict_congr_set (rectangularOutflow_natural_ae_eq hL hH)] at h
  have hJ : (∫ x, t u x * t v x * ⟪p.field x, (B).ν x⟫_ℝ ∂((B).σ.restrict N)) = J := by
    apply integral_congr_ae
    filter_upwards [p.normal_eq, poissonBoundaryTrace_ae_eq T N u,
      poissonBoundaryTrace_ae_eq T N v] with x hx hu hv
    change t u x * t v x * ⟪p.field x, (B).ν x⟫_ℝ =
      p.profile (x 1) * rectangularOutletTrace hL hH u x * rectangularOutletTrace hL hH v x
    rw [hx, show rectangularOutletTrace hL hH u x = t u x from hu,
      show rectangularOutletTrace hL hH v x = t v x from hv]
    ring
  rw [hJ] at h
  have he : convectionForm D w u v = J - convectionForm D w v u := by linarith only [h]
  rw [show RectangularOutflowProfile.volumeWind hL hH p = w from rfl, he]
  refine (abs_sub _ _).trans ?_
  rw [add_comm]
  exact add_le_add (abs_convectionForm_le D w v u) (outflowProfile_flux_bound hL hH p k u v)

/-- The actual nonnegative smooth outlet profile has a quantified convective
defect on the diffusion-orthogonal complement of a fitted Q₁ space.
There is a volume term of order $h$ and a physical outlet term of order
$\sqrt h$. Both depend on the actual wind and outlet profile bounds. -/
theorem rectangularOutflow_Q1_profileDefect :
    ∃ A P : ℝ, 0 ≤ A ∧ 0 < P ∧
      ∀ {I : Type*} [Fintype I] [Nonempty I] (mesh : PoissonQ1MeshData D I),
        mesh.traceD.ker = K →
        ∀ {β : ℝ}, 0 ≤ β → (∀ i, (mesh.mesh.cells i).aspect ≤ β) →
        ∀ (p : RectangularOutflowProfile hL hH)
          (k : RectangularOutflowProfileBounds hL hH p) (e v : H₁), e ∈ K → v ∈ K →
          (∀ z ∈ mesh.free, Q e z = 0) →
          let b := A * β * mesh.mesh.meshSize * outflowRectanglePoissonHessianBound L H
          |convectionForm D (RectangularOutflowProfile.volumeWind hL hH p) e v| ≤
            (‖RectangularOutflowProfile.volumeWind hL hH p‖ * b +
              (k.value : ℝ) * Real.sqrt (2 * b) * Real.sqrt (2 * P)) * gradNorm e * gradNorm v := by
  obtain ⟨A, hA, hres⟩ := rectangularOutflow_Q1_diffusionResidual hL hH
  obtain ⟨P, hP, hp⟩ := rectangularOutflow_poincare hL hH
  refine ⟨A, P, hA, hP, ?_⟩
  intro I _ _ mesh ht β hβ hs p k e v he hv horth b
  obtain ⟨hE, hEt⟩ := hres mesh ht hβ hs e he horth
  have hV := outletTrace_le_of_volumeBound hL hH v hv hP.le
    ((norm_fnL_apply_le v).trans (hp v hv))
  let w := RectangularOutflowProfile.volumeWind hL hH p
  refine (outflowProfile_convection_bound hL hH p k e v hv).trans ?_
  change ‖w‖ * gradNorm v * ‖V₂ e‖ +
      (k.value : ℝ) * ‖rectangularOutletTrace hL hH e‖ * ‖rectangularOutletTrace hL hH v‖ ≤ _
  calc
    _ ≤ ‖w‖ * gradNorm v * (b * gradNorm e) +
        (k.value : ℝ) * (Real.sqrt (2 * b) * gradNorm e) * (Real.sqrt (2 * P) * gradNorm v) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hE (mul_nonneg (norm_nonneg w)
        (gradNorm_nonneg v))) ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hEt k.value.coe_nonneg) hV (norm_nonneg _)
        (by positivity [gradNorm_nonneg e])
    _ = _ := by ring


end

end ElmanSilvesterWathen.Chapter07
