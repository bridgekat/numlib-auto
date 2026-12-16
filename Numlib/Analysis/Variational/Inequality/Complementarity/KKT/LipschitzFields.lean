/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.StrongFischerBurmeister

/-!
# Locally Lipschitz derivatives of the smooth KKT fields
-/

open Filter InnerProductSpace Set Topology
open scoped NNReal

namespace Complementarity.KKT

private def HasLocalLipschitzBound {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (f : E → F) (x : E) : Prop :=
  ∃ K : ℝ≥0, ∃ S ∈ 𝓝 x, LipschitzOnWith K f S

private theorem HasLocalLipschitzBound.comp {E F G : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]
    {f : E → F} {g : F → G} {x : E}
    (hg : HasLocalLipschitzBound g (f x)) (hf : HasLocalLipschitzBound f x) :
    HasLocalLipschitzBound (g ∘ f) x := by
  obtain ⟨K, S, hS, hKS⟩ := hf
  obtain ⟨L, T, hT, hLT⟩ := hg
  refine ⟨L * K, S ∩ f ⁻¹' T,
    inter_mem hS ((hKS.continuousOn.continuousAt hS) hT), ?_⟩
  exact hLT.comp (hKS.mono inter_subset_left) ((mapsTo_preimage f T).mono_left inter_subset_right)

private theorem HasLocalLipschitzBound.prodMk {E F G : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]
    {f : E → F} {g : E → G} {x : E}
    (hf : HasLocalLipschitzBound f x) (hg : HasLocalLipschitzBound g x) :
    HasLocalLipschitzBound (fun y => (f y, g y)) x := by
  obtain ⟨K, S, hS, hKS⟩ := hf
  obtain ⟨L, T, hT, hLT⟩ := hg
  exact ⟨max K L, S ∩ T, inter_mem hS hT,
    (hKS.mono inter_subset_left).prodMk (hLT.mono inter_subset_right)⟩

private theorem HasLocalLipschitzBound.add {E F : Type*}
    [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (hf : HasLocalLipschitzBound f x)
    (hg : HasLocalLipschitzBound g x) : HasLocalLipschitzBound (fun y => f y + g y) x := by
  have hSum : ContDiff ℝ 1 (fun p : F × F => p.1 + p.2) := contDiff_fst.add contDiff_snd
  exact HasLocalLipschitzBound.comp (hSum.locallyLipschitz _) (hf.prodMk hg)

private theorem HasLocalLipschitzBound.pi {ι E F : Type*} [Fintype ι]
    [PseudoMetricSpace E] [PseudoMetricSpace F] {f : ι → E → F} {x : E}
    (hf : ∀ i, HasLocalLipschitzBound (f i) x) :
    HasLocalLipschitzBound (fun y i => f i y) x := by
  classical
  choose K S hS hKS using hf
  refine ⟨∑ i, K i, ⋂ i, S i, Filter.iInter_mem.mpr hS, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr
  intro i
  exact ((hKS i).dist_le_mul y (mem_iInter.mp hy i) z (mem_iInter.mp hz i)).trans
    (mul_le_mul_of_nonneg_right (show (K i : ℝ) ≤ (∑ j, K j : ℝ≥0) from
      NNReal.coe_le_coe.mpr (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)))
      dist_nonneg)

private structure LocalDerivativeBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) : Prop where
  smooth : ContDiff ℝ 1 f
  lip : HasLocalLipschitzBound (fderiv ℝ f) x

private theorem LocalDerivativeBound.clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (x : E) : LocalDerivativeBound L x := by
  refine ⟨L.contDiff, ?_⟩
  have he : fderiv ℝ (L : E → F) = fun _ => L :=
    funext fun y => L.hasFDerivAt.fderiv
  rw [he]
  exact LocallyLipschitz.const L x

private theorem LocalDerivativeBound.pre {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {x : E} (L : E →L[ℝ] F)
    (hf : LocalDerivativeBound f (L x)) : LocalDerivativeBound (f ∘ L) x := by
  refine ⟨hf.smooth.comp L.contDiff, ?_⟩
  let T := (ContinuousLinearMap.compL ℝ E F G).flip L
  have he (y : E) : fderiv ℝ (f ∘ L) y = T (fderiv ℝ f (L y)) := by
    exact ((hf.smooth.differentiable one_ne_zero (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  rw [funext he]
  exact HasLocalLipschitzBound.comp (T.lipschitzWith.locallyLipschitz _)
    (hf.lip.comp (L.lipschitzWith.locallyLipschitz x))

private theorem LocalDerivativeBound.post {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {x : E} (L : F →L[ℝ] G)
    (hf : LocalDerivativeBound f x) : LocalDerivativeBound (L ∘ f) x := by
  refine ⟨L.contDiff.comp hf.smooth, ?_⟩
  let T := ContinuousLinearMap.compL ℝ E F G L
  have he (y : E) : fderiv ℝ (L ∘ f) y = T (fderiv ℝ f y) := by
    exact (L.hasFDerivAt.comp y (hf.smooth.differentiable one_ne_zero y).hasFDerivAt).fderiv
  rw [funext he]
  exact HasLocalLipschitzBound.comp (T.lipschitzWith.locallyLipschitz _) hf.lip

private theorem LocalDerivativeBound.add {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (hf : LocalDerivativeBound f x)
    (hg : LocalDerivativeBound g x) : LocalDerivativeBound (fun y => f y + g y) x := by
  refine ⟨hf.smooth.add hg.smooth, ?_⟩
  have he (y : E) : fderiv ℝ (fun y => f y + g y) y = fderiv ℝ f y + fderiv ℝ g y :=
    ((hf.smooth.differentiable one_ne_zero y).hasFDerivAt.add
      (hg.smooth.differentiable one_ne_zero y).hasFDerivAt).fderiv
  rw [funext he]
  exact hf.lip.add hg.lip

private theorem LocalDerivativeBound.neg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : LocalDerivativeBound f x) :
    LocalDerivativeBound (fun y => -f y) x :=
  hf.post (-(ContinuousLinearMap.id ℝ F))

private theorem LocalDerivativeBound.const {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (x : E) : LocalDerivativeBound (fun _ => c) x := by
  refine ⟨contDiff_const, ?_⟩
  have he : fderiv ℝ (fun _ : E => c) = fun _ => (0 : E →L[ℝ] F) :=
    funext fun y => (hasFDerivAt_const c y).fderiv
  rw [he]
  exact LocallyLipschitz.const (0 : E →L[ℝ] F) x

private theorem LocalDerivativeBound.sum {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {x : E} (s : Finset ι) (hf : ∀ i ∈ s, LocalDerivativeBound (f i) x) :
    LocalDerivativeBound (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : F) x
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self _ _)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem LocalDerivativeBound.smul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (L : E →L[ℝ] ℝ) (hf : LocalDerivativeBound f x) :
    LocalDerivativeBound (fun y => L y • f y) x := by
  refine ⟨L.contDiff.smul hf.smooth, ?_⟩
  let T := ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F L
  have he (y : E) : fderiv ℝ (fun y => L y • f y) y =
      L y • fderiv ℝ f y + T (f y) := by
    exact (L.hasFDerivAt.smul (hf.smooth.differentiable one_ne_zero y).hasFDerivAt).fderiv
  rw [funext he]
  have hT : HasLocalLipschitzBound (T ∘ f) x :=
    HasLocalLipschitzBound.comp (T.lipschitzWith.locallyLipschitz _)
      (hf.smooth.locallyLipschitz x)
  have hS : HasLocalLipschitzBound (fun y => L y • fderiv ℝ f y) x :=
    HasLocalLipschitzBound.comp ((contDiff_smul (𝕜 := ℝ) (n := 1)).locallyLipschitz _)
      (HasLocalLipschitzBound.prodMk (L.lipschitzWith.locallyLipschitz x) hf.lip)
  exact hS.add hT

private theorem LocalDerivativeBound.piLp {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ι → E → ℝ} {x : E} (hf : ∀ i, LocalDerivativeBound (f i) x) :
    LocalDerivativeBound (fun y => WithLp.toLp 2 (fun i => f i y)) x := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap
  let T₀ : (ι → E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] EuclideanSpace ℝ ι) :=
    { toFun := fun A => L.comp (ContinuousLinearMap.pi A)
      map_add' := fun A B => by ext; rfl
      map_smul' := fun c A => by ext; rfl }
  let T := T₀.toContinuousLinearMap
  have he (y : E) : fderiv ℝ (fun y => WithLp.toLp 2 (fun i => f i y)) y =
      T (fun i => fderiv ℝ (f i) y) := by
    have hd := hasFDerivAt_pi.mpr fun i =>
      ((hf i).smooth.differentiable one_ne_zero y).hasFDerivAt
    exact (L.hasFDerivAt.comp y hd).fderiv
  refine ⟨(contDiff_piLp 2).mpr fun i => (hf i).smooth, ?_⟩
  rw [funext he]
  exact HasLocalLipschitzBound.comp (T.lipschitzWith.locallyLipschitz _)
    (HasLocalLipschitzBound.pi fun i => (hf i).lip)

variable {n e m : Type*} [Fintype n] [Fintype e] [Fintype m]

local notation "E" => EuclideanSpace ℝ n
local notation "X" => EuclideanSpace ℝ ((n ⊕ e) ⊕ m)

private noncomputable def restrictCoords {j k : Type*} [Fintype j] [Fintype k]
    (f : j → k) : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ j :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : j => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (f i))

omit [Fintype n] [Fintype e] [Fintype m] in
/-- Read the primal coordinate block of a KKT triple. -/
def primalPoint (z : X) : E :=
  WithLp.toLp 2 (fun i => z (Sum.inl (Sum.inl i)))

private theorem localDerivativeBound_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    LocalDerivativeBound f x :=
  ⟨hf.of_le (by norm_num), (hf.fderiv_right (by norm_num)).locallyLipschitz x⟩

private theorem localDerivativeBound_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E)
    (hD : HasLocalLipschitzBound (fderiv ℝ (fderiv ℝ f)) x) :
    LocalDerivativeBound (gradient f) x := by
  change LocalDerivativeBound
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap ∘ fderiv ℝ f) x
  exact LocalDerivativeBound.post _ ⟨hf.fderiv_right (by norm_num), hD⟩

/-- A local Lipschitz bound for the field Jacobian and each constraint Hessian
at the primal point gives a local Lipschitz bound for the full free-field
derivative at the triple. -/
theorem exists_local_lipschitz_fderiv_freeField_of_hessians {F : E → E} {h : e → E → ℝ}
    {g : m → E → ℝ} (hF : ContDiff ℝ 1 F) (hh : ∀ j, ContDiff ℝ 2 (h j))
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (z : X)
    (hJF : ∃ K : ℝ≥0, ∃ S ∈ 𝓝 (primalPoint z), LipschitzOnWith K (fderiv ℝ F) S)
    (hHh : ∀ j, ∃ K : ℝ≥0, ∃ S ∈ 𝓝 (primalPoint z),
      LipschitzOnWith K (fderiv ℝ (fderiv ℝ (h j))) S)
    (hHg : ∀ i, ∃ K : ℝ≥0, ∃ S ∈ 𝓝 (primalPoint z),
      LipschitzOnWith K (fderiv ℝ (fderiv ℝ (g i))) S) :
    ∃ K : ℝ≥0, ∃ S ∈ 𝓝 z, LipschitzOnWith K (fderiv ℝ (freeField F h g)) S := by
  let P : X →L[ℝ] E := restrictCoords fun i => Sum.inl (Sum.inl i)
  let M (j : e) : X →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inl (Sum.inr j))
  let L (i : m) : X →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr i)
  have hslack (j : e) : LocalDerivativeBound (fun y => -h j (P y)) z :=
    ((localDerivativeBound_of_contDiff_two (hh j) (P z)).pre P).neg
  have hF' : LocalDerivativeBound (F ∘ P) z :=
    LocalDerivativeBound.pre P ⟨hF, hJF⟩
  have hμ (j : e) : LocalDerivativeBound (fun y => M j y • gradient (h j) (P y)) z :=
    ((localDerivativeBound_gradient (hh j) (P z) (hHh j)).pre P).smul (M j)
  have hIneq (i : m) : LocalDerivativeBound (fun y => L i y • gradient (g i) (P y)) z :=
    ((localDerivativeBound_gradient (hg i) (P z) (hHg i)).pre P).smul (L i)
  have hL : LocalDerivativeBound (fun y => F (P y) +
      (∑ j, M j y • gradient (h j) (P y)) + ∑ i, L i y • gradient (g i) (P y)) z :=
    (hF'.add (LocalDerivativeBound.sum Finset.univ fun j _ => hμ j)).add
      (LocalDerivativeBound.sum Finset.univ fun i _ => hIneq i)
  have hField : LocalDerivativeBound (freeField F h g) z := by
    apply LocalDerivativeBound.piLp
    intro i
    cases i with
    | inl i => exact hL.post (EuclideanSpace.proj i)
    | inr j => exact hslack j
  exact hField.lip

/-- The assembled slack derivative has a local Lipschitz bound whenever
the inequality constraints are twice continuously differentiable. -/
theorem exists_local_lipschitz_fderiv_slackField {g : m → E → ℝ}
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (z : X) :
    ∃ K : ℝ≥0, ∃ S ∈ 𝓝 z, LipschitzOnWith K (fderiv ℝ (slackField (e := e) g)) S := by
  let P : X →L[ℝ] E := restrictCoords fun i => Sum.inl (Sum.inl i)
  have h : LocalDerivativeBound (slackField g) z := by
    apply LocalDerivativeBound.piLp
    intro i
    exact ((localDerivativeBound_of_contDiff_two (hg i) (P z)).pre P).neg
  exact h.lip

end Complementarity.KKT
