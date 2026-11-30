/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Nonlinear.Quadratic.QuadraticSymmetryBreaking

/-!
# Even and odd reduction of an equivariant quadratic equation

The normalized augmented solution with amplitude `s` determines the full
solution by adding `s` times its odd component to its even state.
-/

namespace NonlinearGalerkin

open ContinuousLinearMap

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Dual[" Y "]" => Y →L[ℝ] ℝ
local notation "Form[" Y "]" => Y →L[ℝ] Dual[Y]

/-- The eigenspace of a continuous involution for eigenvalue (1). -/
def involutionEven (S : X →L[ℝ] X) : Submodule ℝ X :=
  (S - ContinuousLinearMap.id ℝ X).ker

/-- The eigenspace of a continuous involution for eigenvalue (-1). -/
def involutionOdd (S : X →L[ℝ] X) : Submodule ℝ X :=
  (S + ContinuousLinearMap.id ℝ X).ker

/-- A vector lies in the even eigenspace of an involution exactly when the involution fixes it. -/
theorem mem_involutionEven {S : X →L[ℝ] X} {x : X} :
    x ∈ involutionEven S ↔ S x = x := by
  change S x - x = 0 ↔ _
  exact sub_eq_zero

/-- A vector lies in the odd eigenspace exactly when the involution maps it to its negative. -/
theorem mem_involutionOdd {S : X →L[ℝ] X} {x : X} :
    x ∈ involutionOdd S ↔ S x = -x := by
  change S x + x = 0 ↔ _
  constructor
  · exact eq_neg_of_add_eq_zero_left
  · intro h
    rw [h, neg_add_cancel]

instance [CompleteSpace X] (S : X →L[ℝ] X) : CompleteSpace (involutionEven S) :=
  (isClosed_ker (S - ContinuousLinearMap.id ℝ X)).completeSpace_coe

instance [CompleteSpace X] (S : X →L[ℝ] X) : CompleteSpace (involutionOdd S) :=
  (isClosed_ker (S + ContinuousLinearMap.id ℝ X)).completeSpace_coe


/-- The bounded projection onto the even eigenspace. -/
def involutionEvenProjection (S : X →L[ℝ] X) (hS : Function.Involutive S) :
    X →L[ℝ] involutionEven S :=
  ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X + S)).codRestrict (involutionEven S) (by
    intro x
    rw [mem_involutionEven]
    change S ((1 / 2 : ℝ) • (x + S x)) = (1 / 2 : ℝ) • (x + S x)
    rw [map_smul, map_add, hS, add_comm (S x) x])

/-- The bounded projection onto the odd eigenspace. -/
def involutionOddProjection (S : X →L[ℝ] X) (hS : Function.Involutive S) :
    X →L[ℝ] involutionOdd S :=
  ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - S)).codRestrict (involutionOdd S) (by
    intro x
    rw [mem_involutionOdd]
    change S ((1 / 2 : ℝ) • (x - S x)) = -((1 / 2 : ℝ) • (x - S x))
    rw [map_smul, map_sub, hS, ← smul_neg, neg_sub])

/-- The even projection is the inclusion into the ambient space of the average of a vector and its
involute. -/
theorem involutionEvenProjection_coe (S : X →L[ℝ] X) (hS : Function.Involutive S) (x : X) :
    (involutionEvenProjection S hS x : X) = (1 / 2 : ℝ) • (x + S x) := rfl

/-- The odd projection is the inclusion into the ambient space of half the difference between a
vector and its involute. -/
theorem involutionOddProjection_coe (S : X →L[ℝ] X) (hS : Function.Involutive S) (x : X) :
    (involutionOddProjection S hS x : X) = (1 / 2 : ℝ) • (x - S x) := rfl

private theorem projection_infDist_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : X →L[ℝ] Y) {V : Submodule ℝ X} {W : Submodule ℝ Y}
    (hP : ∀ v ∈ V, P v ∈ W) (x : X) :
    Metric.infDist (P x) (W : Set Y) ≤ ‖P‖ * Metric.infDist x (V : Set X) := by
  rcases eq_or_ne ‖P‖ 0 with hp | hp
  · have hzero : P = 0 := norm_eq_zero.mp hp
    simp [hzero, Metric.infDist_zero_of_mem W.zero_mem]
  have hpos : 0 < ‖P‖ := lt_of_le_of_ne (norm_nonneg _) hp.symm
  rw [mul_comm]
  apply (div_le_iff₀ hpos).mp
  apply (Metric.le_infDist (⟨0, V.zero_mem⟩ : (V : Set X).Nonempty)).mpr
  intro v hv
  apply (div_le_iff₀ hpos).mpr
  rw [mul_comm]
  exact (Metric.infDist_le_dist_of_mem (hP v hv)).trans (P.dist_le_opNorm x v)

/-- Projecting conforming approximants preserves their trial space and
bounds the parity-restricted error by the full-space best approximation. -/
theorem involutionEven_infDist_le (S : X →L[ℝ] X) (hS : Function.Involutive S)
    (V : Submodule ℝ X) (hV : ∀ x ∈ V, S x ∈ V) (x : involutionEven S) :
    Metric.infDist x (Submodule.comap (involutionEven S).subtype V : Set (involutionEven S)) ≤
      ‖involutionEvenProjection S hS‖ * Metric.infDist (x : X) (V : Set X) := by
  have hx : involutionEvenProjection S hS (x : X) = x := by
    apply Subtype.ext
    rw [involutionEvenProjection_coe, mem_involutionEven.mp x.property]
    module
  nth_rw 1 [← hx]
  apply projection_infDist_le
  intro v hv
  change (involutionEvenProjection S hS v : X) ∈ V
  rw [involutionEvenProjection_coe]
  exact V.smul_mem _ (V.add_mem hv (hV v hv))

/-- The odd projection gives the corresponding null-vector approximation bound. -/
theorem involutionOdd_infDist_le (S : X →L[ℝ] X) (hS : Function.Involutive S)
    (V : Submodule ℝ X) (hV : ∀ x ∈ V, S x ∈ V) (x : involutionOdd S) :
    Metric.infDist x (Submodule.comap (involutionOdd S).subtype V : Set (involutionOdd S)) ≤
      ‖involutionOddProjection S hS‖ * Metric.infDist (x : X) (V : Set X) := by
  have hx : involutionOddProjection S hS (x : X) = x := by
    apply Subtype.ext
    rw [involutionOddProjection_coe, mem_involutionOdd.mp x.property]
    module
  nth_rw 1 [← hx]
  apply projection_infDist_le
  intro v hv
  change (involutionOddProjection S hS v : X) ∈ V
  rw [involutionOddProjection_coe]
  exact V.smul_mem _ (V.sub_mem hv (hV v hv))

/-- The parts of any vector under an involution. An invariant trial subspace
contains both parts of each of its vectors. -/
theorem involution_split (S : X →L[ℝ] X) (hS : Function.Involutive S)
    (V : Submodule ℝ X) (hV : ∀ x ∈ V, S x ∈ V) {x : X} (hx : x ∈ V) :
    ∃ (p : involutionEven S) (m : involutionOdd S),
      (p : X) ∈ V ∧ (m : X) ∈ V ∧ (p : X) + (m : X) = x := by
  refine ⟨involutionEvenProjection S hS x, involutionOddProjection S hS x, ?_, ?_, ?_⟩
  · rw [involutionEvenProjection_coe]
    exact V.smul_mem _ (V.add_mem hx (hV x hx))
  · rw [involutionOddProjection_coe]
    exact V.smul_mem _ (V.sub_mem hx (hV x hx))
  · rw [involutionEvenProjection_coe, involutionOddProjection_coe]
    module

/-- The multiplier of the state under the involution and the corresponding
invariance of the two linear forms, the quadratic form, and the forcing. -/
structure IsQuadraticInvolution (S : X →L[ℝ] X) (A D : Form[X]) (B : X →L[ℝ] Form[X])
    (f : Dual[X]) : Prop where
  involutive : Function.Involutive S
  linear : ∀ x v, A (S x) (S v) = A x v
  parameter : ∀ x v, D (S x) (S v) = D x v
  quadratic : ∀ x y v, B (S x) (S y) (S v) = B x y v
  load : ∀ v, f (S v) = f v

private def restrictThree {P Q R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (B : X →L[ℝ] Form[X]) (p : P →L[ℝ] X) (q : Q →L[ℝ] X) (r : R →L[ℝ] X) :
    P →L[ℝ] Q →L[ℝ] Dual[R] :=
  let post := compL ℝ X Dual[X] Dual[R] ((compL ℝ R X ℝ).flip r)
  let pre := (compL ℝ Q X Dual[R]).flip q
  (pre.comp (post.comp B)).comp p

/-- Restrict the physical forms to even states and odd variations. -/
def involutionQuadraticData (S : X →L[ℝ] X) (A D : Form[X]) (B : X →L[ℝ] Form[X]) :
    SymmetryQuadraticData (U := involutionEven S) (W := involutionOdd S) :=
  let p := (involutionEven S).subtypeL
  let m := (involutionOdd S).subtypeL
  ⟨A.bilinearComp p p, A.bilinearComp m m, D.bilinearComp p p, D.bilinearComp m m,
    restrictThree B p p p, restrictThree (B + B.flip) p m m, restrictThree B m m p⟩

/-- The mixed quadratic residual at a viscosity and a full state. -/
def involutionFullResidual (A D : Form[X]) (B : X →L[ℝ] Form[X]) (f : Dual[X])
    (ν : ℝ) (u : X) : Dual[X] :=
  A u + ν • D u + B u u - f

set_option maxHeartbeats 1000000 in
-- Expand the even and odd test evaluations of the physical quadratic.
/-- The even and odd rows are the exact evaluations of the physical equation
at a state with even part `x` and odd part `s • k`. -/
theorem involutionFullResidual_rows {S : X →L[ℝ] X} {A D : Form[X]}
    {B : X →L[ℝ] Form[X]} {f : Dual[X]} (h : IsQuadraticInvolution S A D B f)
    (ν s : ℝ) (x p : involutionEven S) (k m : involutionOdd S) :
    let d := involutionQuadraticData S A D B
    let r := involutionFullResidual A D B f ν ((x : X) + s • (k : X))
    r p = (d.evenEquation ν x + s ^ 2 • d.oddQuadratic k k -
      f.comp (involutionEven S).subtypeL) p ∧
    r m = s * d.oddJacobian ν x k m := by
  have hx := mem_involutionEven.mp x.property
  have hp := mem_involutionEven.mp p.property
  have hk := mem_involutionOdd.mp k.property
  have hm := mem_involutionOdd.mp m.property
  have hAkp : A k p = 0 := by
    simpa only [hk, hp, map_neg, neg_apply, neg_eq_self] using h.linear k p
  have hDkp : D k p = 0 := by
    simpa only [hk, hp, map_neg, neg_apply, neg_eq_self] using h.parameter k p
  have hAxm : A x m = 0 := by
    simpa only [hx, hm, map_neg, neg_eq_self] using h.linear x m
  have hDxm : D x m = 0 := by
    simpa only [hx, hm, map_neg, neg_eq_self] using h.parameter x m
  have hxkp : B x k p = 0 := by
    simpa only [hx, hk, hp, map_neg, neg_apply, neg_eq_self] using h.quadratic x k p
  have hkxp : B k x p = 0 := by
    simpa only [hx, hk, hp, map_neg, neg_apply, neg_eq_self] using h.quadratic k x p
  have hxxm : B x x m = 0 := by
    simpa only [hx, hm, map_neg, neg_eq_self] using h.quadratic x x m
  have hkkm : B k k m = 0 := by
    simpa only [hk, hm, map_neg, neg_apply, neg_neg, neg_eq_self] using h.quadratic k k m
  have hfm : f m = 0 := by
    simpa only [hm, map_neg, neg_eq_self] using h.load m
  dsimp [involutionFullResidual, involutionQuadraticData, SymmetryQuadraticData.evenEquation,
    SymmetryQuadraticData.oddJacobian, restrictThree]
  constructor <;>
    (simp only [map_add, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      compL_apply, comp_apply, bilinearComp_apply, flip_apply, Submodule.subtypeL_apply,
      hAkp, hDkp, hAxm, hDxm, hxkp, hkxp, hxxm, hkkm, hfm]; ring)

/-- A Galerkin state reconstructed from the augmented rows solves the full
equations on every test in the invariant trial space. -/
theorem involutionFullResidual_galerkin {S : X →L[ℝ] X} {A D : Form[X]}
    {B : X →L[ℝ] Form[X]} {f : Dual[X]} (h : IsQuadraticInvolution S A D B f)
    (V : Submodule ℝ X) (hV : ∀ x ∈ V, S x ∈ V)
    (ν s : ℝ) (x : involutionEven S) (k : involutionOdd S)
    (hx : (x : X) ∈ V) (hk : (k : X) ∈ V)
    (hEven : ∀ p : involutionEven S, (p : X) ∈ V →
      let d := involutionQuadraticData S A D B
      (d.evenEquation ν x + s ^ 2 • d.oddQuadratic k k) p = f p)
    (hOdd : ∀ m : involutionOdd S, (m : X) ∈ V →
      (involutionQuadraticData S A D B).oddJacobian ν x k m = 0) :
    ((x : X) + s • (k : X)) ∈ V ∧
      ∀ v : V, involutionFullResidual A D B f ν ((x : X) + s • (k : X)) v = 0 := by
  refine ⟨V.add_mem hx (V.smul_mem s hk), fun v => ?_⟩
  obtain ⟨p, m, hp, hm, he⟩ := involution_split S h.involutive V hV v.property
  have hr := involutionFullResidual_rows h ν s x p k m
  rw [← he, map_add, hr.1, hr.2, hOdd m hm, mul_zero, add_zero]
  exact sub_eq_zero.mpr (hEven p hp)

/-- Reconstruction exchanges the two signs of the odd amplitude. A nonzero
amplitude and a normalized odd component give a state outside the even space. -/
theorem involution_reconstruct {S : X →L[ℝ] X} (x : involutionEven S)
    (k : involutionOdd S) (l : Dual[involutionOdd S]) (s : ℝ) (hl : l k = 1) :
    S ((x : X) + s • (k : X)) = (x : X) + (-s) • (k : X) ∧
      (s ≠ 0 → ((x : X) + s • (k : X)) ∉ involutionEven S) := by
  have he := mem_involutionEven.mp x.property
  have ho := mem_involutionOdd.mp k.property
  have hs : S ((x : X) + s • (k : X)) = (x : X) + (-s) • (k : X) := by
    rw [map_add, map_smul, he, ho, smul_neg, neg_smul]
  refine ⟨hs, fun hn hmem => ?_⟩
  have hk : (k : X) ≠ 0 := by
    intro hk
    have hz : k = 0 := Subtype.ext hk
    simp [hz] at hl
  rw [mem_involutionEven, hs, add_left_cancel_iff] at hmem
  have hsk : (-s) • (k : X) - s • (k : X) = 0 := sub_eq_zero.mpr hmem
  rw [← sub_smul] at hsk
  rcases smul_eq_zero.mp hsk with heq | heq
  · exact hn (by linarith)
  · exact hk heq

/-- The normalization reads the signed amplitude directly from the odd
projection of the reconstructed state. -/
theorem involution_reconstruct_amplitude {S : X →L[ℝ] X} (hS : Function.Involutive S)
    (x : involutionEven S) (k : involutionOdd S) (l : Dual[involutionOdd S])
    (s : ℝ) (hl : l k = 1) :
    l (involutionOddProjection S hS ((x : X) + s • (k : X))) = s := by
  have h : involutionOddProjection S hS ((x : X) + s • (k : X)) = s • k := by
    apply Subtype.ext
    change (involutionOddProjection S hS ((x : X) + s • (k : X)) : X) = s • (k : X)
    rw [involutionOddProjection_coe, map_add, map_smul, mem_involutionEven.mp x.property,
      mem_involutionOdd.mp k.property]
    module
  rw [h, map_smul, hl, smul_eq_mul, mul_one]

/-- The augmented error bounds the reconstructed state error at a fixed amplitude. -/
theorem involution_reconstruct_error_le {S : X →L[ℝ] X} (s : ℝ)
    (x y : SymmetryState (involutionEven S) (involutionOdd S)) :
    ‖((y.2.1 : X) + s • (y.2.2 : X)) - ((x.2.1 : X) + s • (x.2.2 : X))‖ ≤
      (1 + |s|) * ‖y - x‖ := by
  have h : ((y.2.1 : X) + s • (y.2.2 : X)) - ((x.2.1 : X) + s • (x.2.2 : X)) =
      (y.2.1.val - x.2.1.val) + s • (y.2.2.val - x.2.2.val) := by
    rw [smul_sub]
    abel
  have hp : ‖y.2.1.val - x.2.1.val‖ ≤ ‖y - x‖ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hm : ‖y.2.2.val - x.2.2.val‖ ≤ ‖y - x‖ :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, add_mul, one_mul]
  exact add_le_add hp (mul_le_mul_of_nonneg_left hm (abs_nonneg _))

end
end NonlinearGalerkin
