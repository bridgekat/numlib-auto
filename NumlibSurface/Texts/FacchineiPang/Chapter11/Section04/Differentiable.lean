/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Affine
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section02.Existence

/-!
# The differentiable implicit mixed complementarity problem

This file formalizes the complementary coercivity and existence results
of §11.4.1 of [facchinei2003finite].
-/

open Set Filter Topology
open Complementarity Complementarity.InteriorPoint
open scoped Topology

namespace FacchineiPang.Chapter11

variable {ι Z W : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z

section Existence

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "D" => domain ι Z
local notation "T" => target ι (V × Z)

private theorem convexOrthant : Convex ℝ (nonnegOrthant ι) := by
  intro x hx y hy a b ha hb _ i
  change 0 ≤ a * x i + b * y i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private def positivePoint : E :=
  (WithLp.toLp 2 (fun _ => 1), WithLp.toLp 2 (fun _ => 1), 0)

omit [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
private theorem positivePoint_mem : positivePoint (ι := ι) (Z := Z) ∈ interior D :=
  mem_interior_domain_iff.mpr ⟨fun _ => one_pos, fun _ => one_pos⟩

private def interiorPreimageHomeomorph (H : E → V × Z) :
    ↥(interior D) ≃ₜ ↥(((Set.domRestrict D (interiorMap H)) ⁻¹' interior T)) where
  toFun p := ⟨⟨p.1, interior_subset p.2⟩,
    (interiorMap_mem_interior_target_iff (interior_subset p.2)).mpr p.2⟩
  invFun p := ⟨p.1.1, (interiorMap_mem_interior_target_iff p.1.2).mp p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The conclusions in Theorem 11.4.8. The homeomorphism is the
interior-point map itself on the positive domain. -/
structure ImplicitInteriorPointConclusion (H : E → V × Z) : Prop where
  homeomorphism : ∃ e : ↥(interior D) ≃ₜ ↥(interior T),
    ∀ p : ↥(interior D), (e p).1 = interiorMap H p.1
  image_field_interior : H '' interior D = univ
  image_field_closed : H '' D = univ
  image_interiorPoint_closed : interiorMap H '' D = T
  has_solution : ∃ p : E, IsImplicitSolution (nonnegOrthant ι) H p.1 p.2.1 p.2.2

/-- The differentiable interior-point result in terms of injectivity of the
augmented derivative. -/
theorem implicitInteriorPointConclusion_of_augmented_injective {H : E → V × Z}
    (hH : ContinuousOn H D) (hCC : IsComplementarilyCoercive H)
    (hd : ContDiffOn ℝ 1 H (interior D))
    (hJ : ∀ p ∈ interior D, Function.Injective
      ((productDerivative p).prod (fderiv ℝ H p))) :
    ImplicitInteriorPointConclusion H := by
  let G := Set.domRestrict D (interiorMap H)
  let e := interiorPreimageHomeomorph H
  have he (p : D) : G p ∈ interior T ↔ p.1 ∈ interior D :=
    interiorMap_mem_interior_target_iff p.2
  have hIeq : interiorPointDomain G T = G ⁻¹' interior T :=
    inter_eq_right.mpr fun p hp => (he p).mp hp
  have hx : (interior D).Nonempty := ⟨positivePoint, positivePoint_mem⟩
  let p₀ : ↥(G ⁻¹' interior T) := e ⟨positivePoint, positivePoint_mem⟩
  have hp₀ : p₀.1 ∈ interiorPointDomain G T := hIeq.symm ▸ p₀.2
  have hlocal := isLocalHomeomorph_domRestrict_of_isOpen
    (isLocalHomeomorphOn_interiorMap hd hJ) isOpen_interior
  have hlocal' : IsLocalHomeomorph ((interiorPointDomain G T).domRestrict G) := by
    rw [hIeq]
    exact hlocal.comp e.symm.isLocalHomeomorph
  have h0 : (0 : E) ∈ T := ⟨fun _ => le_rfl, mem_univ _⟩
  have hA : InteriorPointAssumptions G T :=
    ⟨isClosed_domain, hx, isClosed_nonnegOrthant.prod isClosed_univ,
      convexOrthant.prod convex_univ, h0, ⟨p₀.1, hp₀⟩, fun p hp => (he p).mp hp, hlocal'⟩
  have hres := theorem_11_2_4 hA (continuousOn_interiorMap hH).domRestrict (hCC.isProperOver hH)
  have hc : Convex ℝ D := convexOrthant.prod (convexOrthant.prod convex_univ)
  let : PathConnectedSpace ↥(interior D) :=
    isPathConnected_iff_pathConnectedSpace.mp (hc.interior.isPathConnected hx)
  let : PathConnectedSpace ↥(G ⁻¹' interior T) := e.pathConnectedSpace
  have hfull : pathComponent p₀ = univ := eq_univ_of_forall fun p => PathConnectedSpace.joined p₀ p
  let ePath := (Homeomorph.Set.univ ↥(G ⁻¹' interior T)).symm.trans (Homeomorph.setCongr hfull.symm)
  let eG := (hres.2 p₀).homeomorph _
  let eAll := e.trans (ePath.trans eG)
  have heAll (p : ↥(interior D)) : (eAll p).1 = interiorMap H p.1 := rfl
  have hf : H '' interior D = univ := by
    apply eq_univ_of_forall
    intro q
    let v : V := WithLp.toLp 2 (fun _ => 1)
    have hv : (v, q) ∈ interior T := mem_interior_target_iff.mpr fun _ => one_pos
    let p := eAll.symm ⟨(v, q), hv⟩
    have hp : (eAll p).1 = (v, q) := congrArg Subtype.val (eAll.apply_symm_apply _)
    exact ⟨p.1, p.2, congrArg Prod.snd ((heAll p).symm.trans hp)⟩
  have hf' : H '' D = univ := eq_univ_of_forall fun q =>
    image_mono interior_subset (hf.symm ▸ mem_univ q)
  have hsurj : interiorMap H '' D = T := subset_antisymm
    (interiorMap_mapsTo H |>.image_subset) fun q hq => by
      obtain ⟨p, hp⟩ := hres.1.1 hq
      exact ⟨p.1, p.2, hp⟩
  refine ⟨⟨eAll, heAll⟩, hf, hf', hsurj, ?_⟩
  obtain ⟨p, hp⟩ := hres.1.2
  refine ⟨p.1, congrArg Prod.snd hp, isNonlinearSolution_iff.mpr fun i => ?_⟩
  exact ⟨p.2.1 i, p.2.2.1 i, congrArg (fun u : V × (V × Z) => u.1 i) hp⟩

/-- Theorem 11.4.8 of [facchinei2003finite]. Complementary coercivity
and mixed P₀ Jacobian blocks imply the positive homeomorphism, the two
field surjectivity conclusions, and solvability on the closed orthant. -/
theorem theorem_11_4_8 {H : E → V × Z} (hH : ContinuousOn H D)
    (hCC : IsComplementarilyCoercive H) (hd : ContDiffOn ℝ 1 H (interior D))
    (hP : ∀ p ∈ interior D, let L := (fderiv ℝ H p).toLinearMap
      IsMixedPZero (firstBlock L) (secondBlock L) (freeBlock L)) :
    ImplicitInteriorPointConclusion H :=
  implicitInteriorPointConclusion_of_augmented_injective hH hCC hd
    (fun p hp => injective_productDerivative_prod_of_isMixedPZero hp (hP p hp))

/-- The perturbed complementarity system in Equation (11.4.8). -/
def equation_11_4_8 (H : E → V × Z) (a : V) (p : E) : Prop :=
  p ∈ D ∧ coordProduct p.1 p.2.1 = a ∧ H p = 0

omit [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
/-- Theorem 11.4.8 also solves the perturbed system for every nonnegative
product vector. -/
theorem equation_11_4_8_exists {H : E → V × Z} (h : ImplicitInteriorPointConclusion H)
    {a : V} (ha : a ∈ nonnegOrthant ι) : ∃ p, equation_11_4_8 H a p := by
  have hmem : (a, 0) ∈ T := ⟨ha, mem_univ _⟩
  rw [← h.image_interiorPoint_closed] at hmem
  obtain ⟨p, hp, he⟩ := hmem
  exact ⟨p, hp, congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- The affine implicit field in Equation (11.4.9). -/
noncomputable abbrev equation_11_4_9 := @affineField

/-- The column representative condition in Equation (11.4.10). -/
def equation_11_4_10 (A B : (ι → ℝ) →ₗ[ℝ] (V × Z)) (C : Z →ₗ[ℝ] (V × Z)) : Prop :=
  ∀ (α : Finset ι) (u : ι → ℝ) (z : Z), (∀ i, 0 ≤ u i) →
    affineColumnRepresentative A B α u + C z = 0 → u = 0 ∧ z = 0

/-- Corollary 11.4.9 of [facchinei2003finite]. The representative-column
condition supplies complementary coercivity for the affine implicit field. -/
theorem corollary_11_4_9 {A B : (ι → ℝ) →ₗ[ℝ] (V × Z)} {C : Z →ₗ[ℝ] (V × Z)}
    (q : V × Z) (hP : IsMixedPZero A B C) (hR : equation_11_4_10 A B C) :
    ImplicitInteriorPointConclusion (affineField q A B C) := by
  let L := (affineLinearPart A B C).toContinuousLinearMap
  have hdiff : ContDiff ℝ 1 (affineField q A B C) := contDiff_const.add L.contDiff
  refine theorem_11_4_8 hdiff.continuous.continuousOn (isComplementarilyCoercive_affine q hR)
    hdiff.contDiffOn fun p hp => ?_
  have hderiv : fderiv ℝ (affineField q A B C) p = L :=
    (L.hasFDerivAt.const_add q).fderiv
  rw [hderiv]
  have hX : firstBlock L.toLinearMap = A := LinearMap.ext fun u => by simp [firstBlock, L]
  have hY : secondBlock L.toLinearMap = B := LinearMap.ext fun u => by simp [secondBlock, L]
  have hZ : freeBlock L.toLinearMap = C := LinearMap.ext fun u => by simp [freeBlock, L]
  simpa only [hX, hY, hZ] using hP

end Existence

end FacchineiPang.Chapter11
