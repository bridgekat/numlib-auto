/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Coercivity
import Numlib.Analysis.Variational.Inequality.Complementarity.MixedPZero
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The differentiable interior-point map for implicit complementarity
-/

open Set Filter Topology ContinuousLinearMap
open scoped Topology

namespace Complementarity.InteriorPoint

variable {ι Z W : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z

/-- The interior of the nonnegative orthant is the positive orthant. -/
theorem mem_interior_nonnegOrthant_iff {x : V} :
    x ∈ interior (nonnegOrthant ι) ↔ ∀ i, 0 < x i := by
  let e := PiLp.homeomorph 2 (fun _ : ι => ℝ)
  have he : nonnegOrthant ι = e ⁻¹' pi univ (fun _ => Ici (0 : ℝ)) := by
    ext z
    change (∀ i, 0 ≤ z i) ↔ e z ∈ pi univ (fun _ => Ici (0 : ℝ))
    exact ⟨fun h => mem_pi.mpr (fun i _ => h i), fun h i => mem_pi.mp h i (mem_univ i)⟩
  rw [he, ← e.preimage_interior, interior_pi_set finite_univ]
  simp [e, PiLp.homeomorph]

/-- The interior domain consists of points with both complementary
variables strictly positive. -/
theorem mem_interior_domain_iff [TopologicalSpace Z] {p : E} :
    p ∈ interior (domain ι Z) ↔ (∀ i, 0 < p.1 i) ∧ ∀ i, 0 < p.2.1 i := by
  simp [domain, interior_prod_eq, mem_interior_nonnegOrthant_iff]

/-- The interior target has a strictly positive product vector. -/
theorem mem_interior_target_iff [TopologicalSpace W] {p : V × W} :
    p ∈ interior (target ι W) ↔ ∀ i, 0 < p.1 i := by
  simp [target, interior_prod_eq, mem_interior_nonnegOrthant_iff]

/-- The interior-point map preserves nonnegative domains and targets. -/
theorem interiorMap_mapsTo (H : E → W) :
    MapsTo (interiorMap H) (domain ι Z) (target ι W) :=
  fun _ hp => ⟨fun i => mul_nonneg (hp.1 i) (hp.2.1 i), mem_univ _⟩

/-- For nonnegative variables, strict positivity of each product is
equivalent to strict positivity of both factors. -/
theorem interiorMap_mem_interior_target_iff [TopologicalSpace Z] [TopologicalSpace W]
    {H : E → W} {p : E} (hp : p ∈ domain ι Z) :
    interiorMap H p ∈ interior (target ι W) ↔ p ∈ interior (domain ι Z) := by
  rw [mem_interior_target_iff, mem_interior_domain_iff]
  constructor
  · intro h
    have hi (i : ι) : 0 < p.1 i ∧ 0 < p.2.1 i :=
      (mul_pos_iff.mp (h i)).resolve_right (fun hneg => (not_lt_of_ge (hp.1 i)) hneg.1)
    exact ⟨fun i => (hi i).1, fun i => (hi i).2⟩
  · rintro ⟨hx, hy⟩ i
    exact mul_pos (hx i) (hy i)

section Derivative

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private noncomputable def coordinateFirst (i : ι) : E →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (fst ℝ V (V × Z))

private noncomputable def coordinateSecond (i : ι) : E →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp ((fst ℝ V Z).comp (snd ℝ V (V × Z)))

/-- The linearization of the coordinatewise product of the first two blocks. -/
noncomputable def productDerivative (p : E) : E →L[ℝ] V :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => p.2.1 i • coordinateFirst i +
      p.1 i • coordinateSecond i)

omit [Fintype ι] in
/-- The coordinate formula for the derivative of the coordinate product. -/
@[simp]
theorem productDerivative_apply (p d : E) (i : ι) :
    productDerivative p d i = p.2.1 i * d.1 i + p.1 i * d.2.1 i := rfl

omit [Fintype ι] in
/-- The derivative of the interior-point map pairs the product derivative
with the derivative of the field. -/
theorem hasFDerivAt_interiorMap [Finite ι] {H : E → W} {p : E} {D : E →L[ℝ] W}
    (hH : HasFDerivAt H D p) :
    HasFDerivAt (interiorMap H) ((productDerivative p).prod D) p := by
  let := Fintype.ofFinite ι
  have hprod : HasFDerivAt (fun q : E => coordProduct q.1 q.2.1) (productDerivative p) p := by
    unfold productDerivative
    let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap
    exact T.hasFDerivAt.comp p (hasFDerivAt_pi.mpr fun i => by
      have ha : HasFDerivAt (coordinateFirst (Z := Z) i) (coordinateFirst i) p :=
        (coordinateFirst (Z := Z) i).hasFDerivAt (x := p)
      have hb : HasFDerivAt (coordinateSecond (Z := Z) i) (coordinateSecond i) p :=
        (coordinateSecond (Z := Z) i).hasFDerivAt (x := p)
      rw [add_comm]
      exact ha.mul hb)
  exact hprod.prodMk hH

/-- The first block of the field derivative in unweighted coordinates. -/
noncomputable def firstBlock (D : E →ₗ[ℝ] W) : (ι → ℝ) →ₗ[ℝ] W :=
  (D.comp (LinearMap.inl ℝ V (V × Z))).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap

/-- The second block of the field derivative in unweighted coordinates. -/
noncomputable def secondBlock (D : E →ₗ[ℝ] W) : (ι → ℝ) →ₗ[ℝ] W :=
  ((D.comp (LinearMap.inr ℝ V (V × Z))).comp (LinearMap.inl ℝ V Z)).comp
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap

/-- The free block of the field derivative. -/
def freeBlock (D : E →ₗ[ℝ] W) : Z →ₗ[ℝ] W :=
  (D.comp (LinearMap.inr ℝ V (V × Z))).comp (LinearMap.inr ℝ V Z)

/-- The mixed P₀ condition implies injectivity after adjoining the
coordinate-product derivative at a strictly positive pair. -/
theorem injective_productDerivative_prod_of_isMixedPZero {p : E} {D : E →L[ℝ] W}
    (hp : p ∈ interior (domain ι Z))
    (h : IsMixedPZero (firstBlock D.toLinearMap) (secondBlock D.toLinearMap)
      (freeBlock D.toLinearMap)) :
    Function.Injective ((productDerivative p).prod D) := by
  have hp' := mem_interior_domain_iff.mp hp
  change Function.Injective ((productDerivative p).prod D).toLinearMap
  rw [← LinearMap.ker_eq_bot (f := ((productDerivative p).prod D).toLinearMap),
    LinearMap.ker_eq_bot']
  intro d hd
  have hd₁ : productDerivative p d = 0 := congrArg Prod.fst hd
  have hd₂ : D d = 0 := congrArg Prod.snd hd
  have hs : firstBlock D.toLinearMap (WithLp.ofLp d.1) +
      secondBlock D.toLinearMap (WithLp.ofLp d.2.1) + freeBlock D.toLinearMap d.2.2 = 0 := by
    change D (d.1, 0) + D (0, d.2.1, 0) + D (0, 0, d.2.2) = 0
    rw [← map_add, ← map_add]
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using hd₂
  obtain ⟨ha, hb, hc⟩ := isMixedPZero_iff_positive_augmentation.mp h
    (fun i => p.2.1 i) (fun i => p.1 i) hp'.2 hp'.1
    (WithLp.ofLp d.1) (WithLp.ofLp d.2.1) d.2.2
    (fun i => by
      have hi := congrArg (fun q : V => q i) hd₁
      rwa [productDerivative_apply, PiLp.zero_apply] at hi) hs
  exact Prod.ext ((WithLp.equiv 2 (ι → ℝ)).injective ha)
    (Prod.ext ((WithLp.equiv 2 (ι → ℝ)).injective hb) hc)

end Derivative

/-- A restriction of a local homeomorphism to an open domain remains
locally a homeomorphism. -/
theorem isLocalHomeomorph_domRestrict_of_isOpen
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {U : Set X}
    (h : IsLocalHomeomorphOn f U) (hU : IsOpen U) :
    IsLocalHomeomorph (U.domRestrict f) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨e, hx, rfl⟩ := h x x.2
  let S : Set U := Subtype.val ⁻¹' e.source
  have hS : IsOpen S := e.open_source.preimage continuous_subtype_val
  let j : S → e.source := fun p => ⟨p.1.1, p.2⟩
  refine ⟨S, hS.mem_nhds hx, ?_⟩
  change IsOpenEmbedding ((e.source.domRestrict e) ∘ j)
  exact e.isOpenEmbedding_restrict.comp (IsOpenEmbedding.of_comp j
    e.open_source.isOpenEmbedding_subtypeVal
    (hU.isOpenEmbedding_subtypeVal.comp hS.isOpenEmbedding_subtypeVal))

/-- An injective augmented Jacobian makes the interior-point map a local
homeomorphism on the interior domain. -/
theorem isLocalHomeomorphOn_interiorMap
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {H : E → V × Z} (hH : ContDiffOn ℝ 1 H (interior (domain ι Z)))
    (hJ : ∀ p ∈ interior (domain ι Z),
      Function.Injective ((productDerivative p).prod (fderiv ℝ H p))) :
    IsLocalHomeomorphOn (interiorMap H) (interior (domain ι Z)) := by
  intro p hp
  have hHp := hH.contDiffAt (isOpen_interior.mem_nhds hp)
  have hc : ContDiff ℝ 1 (fun p : E => coordProduct p.1 p.2.1) := by
    unfold coordProduct
    fun_prop
  have hd : ContDiffAt ℝ 1 (interiorMap H) p := hc.contDiffAt.prodMk hHp
  have hHd := (hHp.differentiableAt (by norm_num)).hasFDerivAt
  have hD := hasFDerivAt_interiorMap hHd
  have hs := hd.hasStrictFDerivAt' hD (by norm_num)
  let e := (LinearEquiv.ofInjectiveEndo _ (hJ p hp)).toContinuousLinearEquiv
  have hse : HasStrictFDerivAt (interiorMap H) e.toContinuousLinearMap p := hs
  exact ⟨hse.toOpenPartialHomeomorph (interiorMap H), hse.mem_toOpenPartialHomeomorph_source, rfl⟩

end Complementarity.InteriorPoint
