/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section04

/-!
# Elman, Silvester and Wathen, Chapter 8: Mixed Galerkin forms for steady Navier–Stokes

Conforming velocity and pressure inclusions preserve the mixed sum norm and separate the two
approximation distances. Dividing the momentum equation and pressure by the fixed viscosity leaves
the Stokes form and gives a linear and a quadratic convective term about the velocity lift. This
material accompanies Chapter 8 of [elman2014finite].
-/

open TopologicalSpace MeasureTheory Module
open scoped ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

open Chapter03
open scoped Chapter08

-- The mixed product and nested continuous Sobolev maps require additional elaboration.
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} (Ω : Opens (FlowSpace d))
local notation "U" => (StokesVelocity Ω)
local notation "P" => (StokesPressure Ω)
local notation "Pair" => StokesDiscretePair Ω
local notation "Dual[" T "]" => (T →L[ℝ] ℝ)

section Conforming

variable {X Xh : Submodule ℝ (StokesVelocity Ω)}
  {Q Qh : Submodule ℝ (StokesPressure Ω)}

/-- Conforming velocity and pressure inclusions preserve the mixed sum norm. -/
def stokesConformingPair (hX : Xh ≤ X) (hQ : Qh ≤ Q) :
    Pair Xh Qh →ₗᵢ[ℝ] Pair X Q where
  toFun z := WithLp.toLp 1 (Submodule.inclusion hX z.fst, Submodule.inclusion hQ z.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    simp only [WithLp.prod_norm_eq_of_L1]
    rfl

set_option maxHeartbeats 5500000 in
-- Comparing the operator norms elaborates both Sobolev pair spaces and the subspace range.
/-- The Stokes lower bound on a discrete mixed pair is preserved when its
form is identified with the restriction to the conforming image. -/
theorem stokesConformingPair_stokesBStability (hX : Xh ≤ X) (hQ : Qh ≤ Q)
    {γ : ℝ} (hB : stokesBStability Ω Xh Qh γ) :
    let V := LinearMap.range (stokesConformingPair Ω hX hQ).toLinearMap
    ∀ v : V, γ * ‖v‖ ≤
      ‖((stokesDiscreteMixedForm Ω X Q).bilinearComp V.subtypeL V.subtypeL) v‖ := by
  let ι := stokesConformingPair Ω hX hQ
  let e := ι.equivRange
  let V := LinearMap.range ι.toLinearMap
  let A := (stokesDiscreteMixedForm Ω X Q).bilinearComp V.subtypeL V.subtypeL
  change ∀ v : V, γ * ‖v‖ ≤ ‖A v‖
  intro v
  obtain ⟨w, rfl⟩ := e.surjective v
  have hle : ‖stokesDiscreteMixedForm Ω Xh Qh w‖ ≤ ‖A (e w)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    have hy : stokesDiscreteMixedForm Ω Xh Qh w y = A (e w) (e y) := rfl
    calc
      _ = ‖A (e w) (e y)‖ := congrArg norm hy
      _ ≤ ‖A (e w)‖ * ‖e y‖ := (A (e w)).le_opNorm (e y)
      _ = ‖A (e w)‖ * ‖y‖ := congrArg (‖A (e w)‖ * ·) (e.norm_map y)
  calc
    γ * ‖e w‖ = γ * ‖w‖ := congrArg (γ * ·) (e.norm_map w)
    _ ≤ ‖stokesDiscreteMixedForm Ω Xh Qh w‖ := hB w
    _ ≤ ‖A (e w)‖ := hle

set_option maxHeartbeats 500000 in
-- Distances are compared in the sum norm of the pair space and in both Sobolev subspaces.
/-- The mixed best-approximation distance splits into the velocity and
pressure best-approximation distances in the sum norm. -/
theorem stokesConformingPair_infDist (hX : Xh ≤ X) (hQ : Qh ≤ Q) (z : Pair X Q) :
    Metric.infDist z (LinearMap.range (stokesConformingPair Ω hX hQ).toLinearMap : Set (Pair X Q)) =
      Metric.infDist z.fst (Set.range (Submodule.inclusion hX)) +
        Metric.infDist z.snd (Set.range (Submodule.inclusion hQ)) := by
  let V := LinearMap.range (stokesConformingPair Ω hX hQ).toLinearMap
  let au := Set.range (Submodule.inclusion hX)
  let ap := Set.range (Submodule.inclusion hQ)
  have he (w : Pair Xh Qh) : dist z (stokesConformingPair Ω hX hQ w) =
      dist z.fst (Submodule.inclusion hX w.fst) + dist z.snd (Submodule.inclusion hQ w.snd) := by
    simp only [dist_eq_norm, WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
    rfl
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨v, ⟨u, rfl⟩, hv⟩ := (Metric.infDist_lt_iff (Set.range_nonempty
      (Submodule.inclusion hX))).mp (lt_add_of_pos_right (Metric.infDist z.fst au) (half_pos hε))
    obtain ⟨r, ⟨p, rfl⟩, hp⟩ := (Metric.infDist_lt_iff (Set.range_nonempty
      (Submodule.inclusion hQ))).mp (lt_add_of_pos_right (Metric.infDist z.snd ap) (half_pos hε))
    let w : Pair Xh Qh := WithLp.toLp 1 (u, p)
    have hw : stokesConformingPair Ω hX hQ w ∈ V := ⟨w, rfl⟩
    refine (Metric.infDist_le_dist_of_mem hw).trans ?_
    rw [he w]
    change dist z.fst (Submodule.inclusion hX u) + dist z.snd (Submodule.inclusion hQ p) ≤ _
    linarith only [hv, hp]
  · apply (Metric.le_infDist ⟨0, V.zero_mem⟩).2
    rintro y ⟨w, rfl⟩
    rw [show (stokesConformingPair Ω hX hQ).toLinearMap w =
      stokesConformingPair Ω hX hQ w from rfl, he w]
    exact add_le_add (Metric.infDist_le_dist_of_mem ⟨w.fst, rfl⟩)
      (Metric.infDist_le_dist_of_mem ⟨w.snd, rfl⟩)

end Conforming

section MixedForms

variable (E : NavierStokesL4Embedding Ω)
variable (X : Submodule ℝ (StokesVelocity Ω)) (Q : Submodule ℝ (StokesPressure Ω))

/-- Embed the mixed Sobolev pair into the ambient velocity and pressure spaces. -/
def stokesMixedPairInclusion : Pair X Q →L[ℝ] (U × P) :=
  (X.subtypeL.prodMap Q.subtypeL).comp
    (WithLp.prodContinuousLinearEquiv 1 ℝ X Q).toContinuousLinearMap

/-- The ambient velocity projection on a mixed Sobolev pair. -/
def stokesMixedPairVelocity : Pair X Q →L[ℝ] U :=
  (ContinuousLinearMap.fst ℝ U P).comp (stokesMixedPairInclusion Ω X Q)

set_option maxHeartbeats 800000 in
-- The definition composes operators between iterated dual spaces of the mixed pair.
/-- The trilinear Galerkin convection form divided by viscosity. -/
def scaledMixedConvection (ν : ℝ) :
    Pair X Q →L[ℝ] Pair X Q →L[ℝ] Dual[Pair X Q] :=
  let u := stokesMixedPairVelocity Ω X Q
  let post := ContinuousLinearMap.compL ℝ U Dual[U] Dual[Pair X Q] u.strongDualMap
  let pre := (ContinuousLinearMap.compL ℝ (Pair X Q) U Dual[Pair X Q]).flip u
  ν⁻¹ • ((pre.comp (post.comp (navierStokesConvection Ω E))).comp u)

/-- The two linear convective terms generated by a fixed velocity lift. -/
def scaledMixedLiftForm (ν : ℝ) (u : U) : Pair X Q →L[ℝ] Dual[Pair X Q] :=
  let v := stokesMixedPairVelocity Ω X Q
  ν⁻¹ • ((navierStokesConvection Ω E u +
    (navierStokesConvection Ω E).flip u).bilinearComp v v)

/-- The Newton derivative of the mixed residual with momentum divided by
viscosity and pressure represented by its viscosity-normalized value. -/
def scaledNavierStokesMixedJacobian (ν : ℝ) (u : U) :
    Pair X Q →L[ℝ] Dual[Pair X Q] :=
  stokesDiscreteMixedForm Ω X Q + scaledMixedLiftForm Ω E X Q ν u

/-- The normalized load after the Stokes and constant convective lift terms are moved to the right.
-/
def scaledMixedLoad (ν : ℝ) (lift : U) (ℓ : U →L[ℝ] ℝ) : Dual[Pair X Q] :=
  ν⁻¹ • (ℓ - navierStokesConvection Ω E lift lift).comp (stokesMixedPairVelocity Ω X Q) -
    (stokesMixedForms Ω (lift, 0)).comp (stokesMixedPairInclusion Ω X Q)

/-- Expanding the lift form gives the convective derivative at the full velocity. -/
theorem scaledMixedLiftForm_add (ν : ℝ) (lift : U) (z : Pair X Q) :
    scaledMixedLiftForm Ω E X Q ν (lift + z.fst) = scaledMixedLiftForm Ω E X Q ν lift +
      (scaledMixedConvection Ω E X Q ν z + (scaledMixedConvection Ω E X Q ν).flip z) := by
  ext w v
  change ν⁻¹ * (navierStokesConvection Ω E (lift + (z.fst : U)) w.fst v.fst +
      navierStokesConvection Ω E w.fst (lift + (z.fst : U)) v.fst) =
    ν⁻¹ * (navierStokesConvection Ω E lift w.fst v.fst +
      navierStokesConvection Ω E w.fst lift v.fst) +
      (ν⁻¹ * navierStokesConvection Ω E z.fst w.fst v.fst +
        ν⁻¹ * navierStokesConvection Ω E w.fst z.fst v.fst)
  simp only [map_add, add_apply]
  ring

set_option synthInstance.maxHeartbeats 200000 in
-- The coercion of the scaled operator is found in the space of maps into the dual of the pair.
/-- The linear convective term is compact on the mixed velocity–pressure space. -/
theorem scaledMixedLiftForm_compact (ν : ℝ) (u : U)
    (hE : IsCompactOperator E.toL4) : IsCompactOperator (scaledMixedLiftForm Ω E X Q ν u) := by
  let v := stokesMixedPairVelocity Ω X Q
  let B := navierStokesConvection Ω E u + (navierStokesConvection Ω E).flip u
  have hB : IsCompactOperator B := navierStokesConvection_derivative_isCompactOperator Ω E hE u
  have hK : IsCompactOperator ((v.strongDualMap).comp (B.comp v)) :=
    (hB.comp_clm v).clm_comp v.strongDualMap
  change IsCompactOperator (ν⁻¹ • ((v.strongDualMap).comp (B.comp v)))
  exact hK.smul (ν⁻¹ : ℝ)

set_option maxHeartbeats 5500000 in
-- The pointwise expansion reduces the nested continuous bilinear maps.
/-- Expanding the normalized residual gives its physical velocity and pressure rows. -/
theorem scaledNavierStokesMixed_apply (ν : ℝ) (lift : U) (ℓ : U →L[ℝ] ℝ)
    (z w : Pair X Q) :
    stokesDiscreteMixedForm Ω X Q z w +
        (scaledMixedLiftForm Ω E X Q ν lift z w + scaledMixedConvection Ω E X Q ν z z w) -
        scaledMixedLoad Ω E X Q ν lift ℓ w =
      stokesVelocityForm Ω (lift + z.fst) w.fst -
        stokesPressureForm Ω w.snd (lift + z.fst) - stokesPressureForm Ω z.snd w.fst +
        ν⁻¹ * (navierStokesConvection Ω E (lift + z.fst) (lift + z.fst) w.fst - ℓ w.fst) := by
  have hd : scaledMixedLiftForm Ω E X Q ν lift z w =
      ν⁻¹ * (navierStokesConvection Ω E lift z.fst w.fst +
        navierStokesConvection Ω E z.fst lift w.fst) := rfl
  have hn : scaledMixedConvection Ω E X Q ν z z w =
      ν⁻¹ * navierStokesConvection Ω E z.fst z.fst w.fst := rfl
  have hf : scaledMixedLoad Ω E X Q ν lift ℓ w =
      ν⁻¹ * (ℓ w.fst - navierStokesConvection Ω E lift lift w.fst) -
        stokesMixedForms Ω (lift, 0) (w.fst, w.snd) := rfl
  have ha := stokesDiscreteMixedForm_apply Ω X Q z w
  calc
    _ = _ := congrArg₂ (· - ·) (congrArg₂ (· + ·) ha (congrArg₂ (· + ·) hd hn)) hf
    _ = _ := by
      simp only [stokesMixedForms_apply, map_zero, zero_apply, map_add, add_apply, sub_zero]
      ring

set_option maxHeartbeats 500000 in
-- Testing with each component of the pair reduces the nested continuous bilinear maps.
/-- The normalized mixed form gives the physical weak rows with pressure multiplied by viscosity. -/
theorem scaledNavierStokesMixed_iff (ν : ℝ) (hν : ν ≠ 0)
    (lift : U) (ℓ : U →L[ℝ] ℝ) (z : Pair X Q) :
    (∀ w : Pair X Q, stokesDiscreteMixedForm Ω X Q z w +
      (scaledMixedLiftForm Ω E X Q ν lift z w + scaledMixedConvection Ω E X Q ν z z w) =
      scaledMixedLoad Ω E X Q ν lift ℓ w) ↔
    IsDiscreteNavierStokes Ω E ℓ ν lift z.fst (ν • z.snd) := by
  let u := lift + (z.fst : U)
  let b := stokesPressureForm Ω
  let a := stokesVelocityForm Ω
  let c := navierStokesConvection Ω E u u
  have hrow (w : Pair X Q) :
      stokesDiscreteMixedForm Ω X Q z w +
        (scaledMixedLiftForm Ω E X Q ν lift z w + scaledMixedConvection Ω E X Q ν z z w) =
        scaledMixedLoad Ω E X Q ν lift ℓ w ↔
      a u w.fst - b (w.snd : P) u - b (z.snd : P) w.fst +
        ν⁻¹ * (c w.fst - ℓ w.fst) = 0 := by
    rw [← sub_eq_zero, scaledNavierStokesMixed_apply]
  have hmul (v : X) :
      ν * (a u (v : U) - b (z.snd : P) v + ν⁻¹ * (c v - ℓ v)) =
      ν * a u (v : U) + c v - b ((ν • z.snd : Q) : P) v - ℓ v := by
    simp only [Submodule.coe_smul, map_smul, smul_apply, smul_eq_mul,
      mul_add, mul_sub, ← mul_assoc, mul_inv_cancel₀ hν, one_mul]
    ring
  constructor
  · intro h
    constructor
    · intro v
      have hv := (hrow (WithLp.toLp 1 (v, 0))).mp (h _)
      change a u (v : U) - b 0 u - b (z.snd : P) v + ν⁻¹ * (c v - ℓ v) = 0 at hv
      rw [map_zero, zero_apply, sub_zero] at hv
      apply sub_eq_zero.mp
      change ν * a u (v : U) + c v - b ((ν • z.snd : Q) : P) v - ℓ v = 0
      rw [← hmul v, hv, mul_zero]
    · intro q
      have hq := (hrow (WithLp.toLp 1 (0, q))).mp (h _)
      change a u 0 - b (q : P) u - b (z.snd : P) 0 + ν⁻¹ * (c 0 - ℓ 0) = 0 at hq
      simpa only [map_zero, sub_zero, mul_zero, add_zero, zero_sub, neg_eq_zero] using hq
  · rintro ⟨hm, hd⟩ w
    apply (hrow w).mpr
    have hq : b (w.snd : P) u = 0 := hd w.snd
    rw [hq, sub_zero]
    refine (mul_eq_zero.mp ((hmul w.fst).trans ?_)).resolve_left hν
    exact sub_eq_zero.mpr (hm w.fst)

end MixedForms

end ElmanSilvesterWathen.Chapter08
