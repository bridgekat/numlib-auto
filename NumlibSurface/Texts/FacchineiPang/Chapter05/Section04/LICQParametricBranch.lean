/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.ParametricCharts
import Numlib.Analysis.InnerProductSpace.Projection.ParametricBranch
import Numlib.Analysis.Convex.Saddle.Differential
import Numlib.Analysis.Calculus.ContDiff.LocalExtension
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability
import Numlib.Optimization.Constrained.ParametricKKTOrientation
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCNormalMap
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.ImplicitDirectionalAVI

/-!
# Implicit parametric KKT branches under LICQ and SCOC
-/

open Complementarity Complementarity.KKT Constrained ContinuousLinearMap Filter
  InnerProductSpace Matrix Numlib.Optimization Set Topology
open scoped ContDiff RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "M" => EuclideanSpace ℝ ι
local notation "Y" => EuclideanSpace ℝ (Fin n ⊕ Fin m)
local notation "J" => ((Fin n ⊕ Fin m) ⊕ ι)
local notation "X" => EuclideanSpace ℝ J

private noncomputable def pack (x : E) (p : P) (l : M) : X :=
  WithLp.toLp 2 (Sum.elim (Sum.elim (fun i => x i) (fun j => p j)) fun i => l i)

private noncomputable def vectorRows {k : Type*} [Fintype k] (B : k → X →L[ℝ] ℝ) :
    X →L[ℝ] EuclideanSpace ℝ k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : k => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi B)

private noncomputable def unpackPrimal : X →L[ℝ] E :=
  vectorRows fun i => EuclideanSpace.proj (Sum.inl (Sum.inl i))

private noncomputable def unpackParameter : X →L[ℝ] P :=
  vectorRows fun j => EuclideanSpace.proj (Sum.inl (Sum.inr j))

private noncomputable def unpackMultiplier : X →L[ℝ] M :=
  vectorRows fun i => EuclideanSpace.proj (Sum.inr i)

private noncomputable def unpackPair : X →L[ℝ] (E × P) :=
  unpackPrimal.prod unpackParameter

omit [Fintype ι] [DecidableEq ι] in
@[simp] private theorem unpackPrimal_apply (z : X) (i : Fin n) :
    unpackPrimal z i = z (Sum.inl (Sum.inl i)) := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] private theorem unpackParameter_apply (z : X) (i : Fin m) :
    unpackParameter z i = z (Sum.inl (Sum.inr i)) := rfl

omit [DecidableEq ι] in
@[simp] private theorem unpackMultiplier_apply (z : X) (i : ι) :
    unpackMultiplier z i = z (Sum.inr i) := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] private theorem unpackPair_apply (z : X) :
    unpackPair z = (unpackPrimal z, unpackParameter z) := rfl

private noncomputable def parametricLagrangian
    (F : E × P → E) (g : ι → E × P → ℝ) (l : M) (q : E × P) : E :=
  F q + ∑ i, l i • partialGradient (g i) q

private noncomputable def liftedFreeField (F : E × P → E) (g : ι → E × P → ℝ) (z : X) : Y :=
  WithLp.toLp 2 (Sum.elim
    (fun i => parametricLagrangian F g (unpackMultiplier z) (unpackPair z) i)
    (fun j => unpackParameter z j))

private noncomputable def liftedSlackField (g : ι → E × P → ℝ) (z : X) : M :=
  WithLp.toLp 2 (fun i => -g i (unpackPair z))

omit [DecidableEq ι] in
private theorem contDiff_liftedFreeField {F : E × P → E} {g : ι → E × P → ℝ}
    (hF : ContDiff ℝ 1 F) (hg : ∀ i, ContDiff ℝ 2 (g i)) :
    ContDiff ℝ 1 (liftedFreeField F g) := by
  have hstat : ContDiff ℝ 1 (fun z : X =>
      parametricLagrangian F g (unpackMultiplier z) (unpackPair z)) := by
    unfold parametricLagrangian
    refine (hF.comp (unpackPair : X →L[ℝ] E × P).contDiff).add (ContDiff.sum fun i _ => ?_)
    have hgrad : ContDiff ℝ 1 (partialGradient (g i)) :=
      contDiff_iff_contDiffAt.mpr fun q => contDiffAt_partialGradient_one (hg i).contDiffAt
    exact ((EuclideanSpace.proj i).contDiff.comp (unpackMultiplier : X →L[ℝ] M).contDiff).smul
      (hgrad.comp (unpackPair : X →L[ℝ] E × P).contDiff)
  refine (contDiff_piLp 2).mpr ?_
  rintro (i | i)
  · exact (EuclideanSpace.proj i).contDiff.comp hstat
  · exact (EuclideanSpace.proj i).contDiff.comp (unpackParameter : X →L[ℝ] P).contDiff

omit [DecidableEq ι] in
private theorem contDiff_liftedSlackField {g : ι → E × P → ℝ}
    (hg : ∀ i, ContDiff ℝ 2 (g i)) : ContDiff ℝ 1 (liftedSlackField g) := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  have hi : ContDiff ℝ 1 (g i) := (hg i).of_le (by norm_num)
  exact (hi.comp (unpackPair : X →L[ℝ] E × P).contDiff).neg

private theorem mixedFieldJacobian_apply_single (G : X → Y) (H : X → M) (z : X) (i j : J) :
    mixedFieldJacobian G H z i j = Sum.elim
      (fun i => fderiv ℝ G z (EuclideanSpace.single j 1) i)
      (fun i => fderiv ℝ H z (EuclideanSpace.single j 1) i) i := by
  let A := assembleResidualRows (Sum.elim (fun i => (EuclideanSpace.proj i).comp (fderiv ℝ G z))
    (fun i => (EuclideanSpace.proj i).comp (fderiv ℝ H z)))
  have h := congrArg (fun v : X => v i)
    (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply A.toLinearMap)
      (EuclideanSpace.single j 1))
  change ((mixedFieldJacobian G H z).toEuclideanLin (EuclideanSpace.single j 1)) i =
    (A (EuclideanSpace.single j 1)) i at h
  rw [Matrix.toEuclideanLin_apply] at h
  change ((mixedFieldJacobian G H z) *ᵥ Pi.single j 1) i = _ at h
  rw [Matrix.mulVec_single_one] at h
  rcases i with i | i
  · exact h
  · exact h

/-- The matrix of primal partial derivatives of the parametric Lagrangian,
in Euclidean coordinates. -/
noncomputable def parametricLagrangianPrimalJacobian
    (F : E × P → E) (g : ι → E × P → ℝ) (q : E × P) (l : M) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm
    ((fderiv ℝ (parametricLagrangian F g l) q).comp (ContinuousLinearMap.inl ℝ E P)).toLinearMap

private theorem liftedFields_jacobian {F : E × P → E} {g : ι → E × P → ℝ} {x : E} {p : P} {l : M}
    (hF : ContDiff ℝ 1 F) (hg : ∀ i, ContDiff ℝ 2 (g i)) :
    ∃ C : Matrix (Fin n) (Fin m) ℝ, ∃ D : Matrix ι (Fin m) ℝ,
      mixedFieldJacobian (liftedFreeField F g) (liftedSlackField g) (pack x p l) =
        liftedSignedKKTJacobian (parametricLagrangianPrimalJacobian F g (x, p) l)
          (fun i => partialGradient (g i) (x, p)) C D := by
  let z := pack x p l
  let q := (x, p)
  let G := liftedFreeField F g
  let H := liftedSlackField g
  let A := fderiv ℝ (parametricLagrangian F g l) q
  have hq : unpackPair z = q := by
    apply Prod.ext <;> ext i <;> rfl
  have hl : unpackMultiplier z = l := by ext i; rfl
  let row (i : ι) : X →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr i)
  have hrow (i : ι) : row i z = l i := rfl
  let Pstat : X →L[ℝ] E := A.comp unpackPair +
    ∑ i, (row i).smulRight (partialGradient (g i) q)
  have hgrad (i : ι) := ((contDiffAt_partialGradient_one
    ((hg i).contDiffAt (x := q))).differentiableAt one_ne_zero).hasFDerivAt
  have hA : A = fderiv ℝ F q + ∑ i, l i • fderiv ℝ (partialGradient (g i)) q := by
    exact (((hF.differentiable one_ne_zero q).hasFDerivAt).add
      (HasFDerivAt.fun_sum fun i _ => (hgrad i).const_smul (l i))).fderiv
  have hstat : HasFDerivAt
      (fun w : X => parametricLagrangian F g (unpackMultiplier w) (unpackPair w)) Pstat z := by
    have hQ : HasFDerivAt unpackPair unpackPair z := unpackPair.hasFDerivAt
    have hC (i : ι) : HasFDerivAt (fun w : X => partialGradient (g i) (unpackPair w))
        ((fderiv ℝ (partialGradient (g i)) q).comp unpackPair) z := by
      have h' : HasFDerivAt (partialGradient (g i)) (fderiv ℝ (partialGradient (g i)) q)
          (unpackPair z) := by rw [hq]; exact hgrad i
      exact h'.comp z hQ
    have hF₀ : HasFDerivAt F (fderiv ℝ F q) (unpackPair z) := by
      rw [hq]
      exact (hF.differentiable one_ne_zero q).hasFDerivAt
    have hF' := hF₀.comp z hQ
    have hS := hF'.add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (row i).hasFDerivAt.smul (hC i))
    refine hS.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [Pstat, hA, add_apply, ContinuousLinearMap.comp_apply,
      sum_apply, smul_apply, smulRight_apply, hq, hrow, Finset.sum_add_distrib, add_assoc]
  have hG₁ (i : Fin n) (v : X) : fderiv ℝ G z v (Sum.inl i) = Pstat v i := by
    have hleft := ((EuclideanSpace.proj (Sum.inl i) : Y →L[ℝ] ℝ).hasFDerivAt.comp z
      ((contDiff_liftedFreeField hF hg).differentiable one_ne_zero z).hasFDerivAt)
    have hright := (EuclideanSpace.proj i).hasFDerivAt.comp z hstat
    exact congrArg (fun T : X →L[ℝ] ℝ => T v) (hleft.unique hright)
  have hG₂ (i : Fin m) (v : X) : fderiv ℝ G z v (Sum.inr i) = unpackParameter v i := by
    have hleft := ((EuclideanSpace.proj (Sum.inr i) : Y →L[ℝ] ℝ).hasFDerivAt.comp z
      ((contDiff_liftedFreeField hF hg).differentiable one_ne_zero z).hasFDerivAt)
    have hright := (EuclideanSpace.proj i).hasFDerivAt.comp z
      (unpackParameter : X →L[ℝ] P).hasFDerivAt
    exact congrArg (fun T : X →L[ℝ] ℝ => T v) (hleft.unique hright)
  have hH (i : ι) (v : X) : fderiv ℝ H z v i = -fderiv ℝ (g i) q (unpackPair v) := by
    have hleft := ((EuclideanSpace.proj i : M →L[ℝ] ℝ).hasFDerivAt.comp z
      ((contDiff_liftedSlackField hg).differentiable one_ne_zero z).hasFDerivAt)
    have hg' : HasFDerivAt (g i) (fderiv ℝ (g i) q) (unpackPair z) := by
      rw [hq]
      exact ((hg i).differentiable (by norm_num) q).hasFDerivAt
    have hright := (hg'.comp z (unpackPair : X →L[ℝ] (E × P)).hasFDerivAt).neg
    exact congrArg (fun T : X →L[ℝ] ℝ => T v) (hleft.unique hright)
  have hPX (j : Fin n) :
      unpackPair (EuclideanSpace.single (Sum.inl (Sum.inl j)) 1 : X) =
        ((EuclideanSpace.single j 1 : E), 0) := by
    apply Prod.ext <;> ext i <;> simp [unpackPair_apply,
      EuclideanSpace.single, PiLp.single_apply]
  have hPM (j : ι) :
      unpackPair (EuclideanSpace.single (Sum.inr j) 1 : X) = 0 := by
    apply Prod.ext <;> ext i <;> simp [unpackPair_apply, EuclideanSpace.single]
  have hagr (i : ι) (j : Fin n) :
      fderiv ℝ (g i) q ((EuclideanSpace.single j 1 : E), 0) = partialGradient (g i) q j := by
    have hg' : DifferentiableAt ℝ (g i) (x, p) := (hg i).differentiable (by norm_num) _
    have hD : fderiv ℝ (fun y : E => g i (y, p)) x =
        (fderiv ℝ (g i) (x, p)).comp (ContinuousLinearMap.inl ℝ E P) :=
      (hg'.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const p x))).fderiv
    have h := show ⟪partialGradient (g i) (x, p), (EuclideanSpace.single j 1 : E)⟫ =
        fderiv ℝ (g i) (x, p) ((EuclideanSpace.single j 1 : E), 0) by
      rw [partialGradient, inner_gradient_left, hD]
      rfl
    simpa only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using h.symm
  have hB (i j : Fin n) :
      parametricLagrangianPrimalJacobian F g q l i j =
        A ((EuclideanSpace.single j 1 : E), 0) i := by
    have h := congrArg (fun v : E => v i)
      (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply
        (A.comp (ContinuousLinearMap.inl ℝ E P)).toLinearMap) (EuclideanSpace.single j 1))
    change ((parametricLagrangianPrimalJacobian F g q l).toEuclideanLin
      (EuclideanSpace.single j 1)) i = _ at h
    rw [Matrix.toEuclideanLin_apply] at h
    change (parametricLagrangianPrimalJacobian F g q l *ᵥ Pi.single j 1) i = _ at h
    rwa [Matrix.mulVec_single_one] at h
  let C : Matrix (Fin n) (Fin m) ℝ := fun i j =>
    Pstat (EuclideanSpace.single (Sum.inl (Sum.inr j)) 1) i
  let D : Matrix ι (Fin m) ℝ := fun i j =>
    -fderiv ℝ (g i) q (unpackPair (EuclideanSpace.single (Sum.inl (Sum.inr j)) 1 : X))
  refine ⟨C, D, ?_⟩
  ext i j
  rw [mixedFieldJacobian_apply_single]
  rcases i with (i | i) | i <;> rcases j with (j | j) | j
  · rw [Sum.elim_inl, hG₁]
    change Pstat (EuclideanSpace.single (Sum.inl (Sum.inl j)) 1) i =
      parametricLagrangianPrimalJacobian F g q l i j
    rw [hB]
    simp [Pstat, row, hPX, EuclideanSpace.single]
  · exact hG₁ _ _
  · rw [Sum.elim_inl, hG₁]
    simp [liftedSignedKKTJacobian, Pstat, row, hPM, EuclideanSpace.single,
      PiLp.single_apply, Finset.sum_ite_eq']
    rfl
  · rw [Sum.elim_inl, hG₂]
    simp [liftedSignedKKTJacobian, unpackParameter_apply, EuclideanSpace.single]
  · rw [Sum.elim_inl, hG₂]
    simp [liftedSignedKKTJacobian, unpackParameter_apply, EuclideanSpace.single, PiLp.single_apply,
      Matrix.one_apply]
  · rw [Sum.elim_inl, hG₂]
    simp [liftedSignedKKTJacobian, unpackParameter_apply, EuclideanSpace.single]
  · rw [Sum.elim_inr, hH, hPX, hagr]
    rfl
  · exact hH _ _
  · rw [Sum.elim_inr, hH, hPM, map_zero, neg_zero]
    rfl

/-- Stationarity with a constant field shift, primal feasibility, and
complementary nonnegative inequality multipliers. The first parameter
coordinate is the right-hand side of the stationarity equation. -/
def IsShiftedParametricKKT (F : E × P → E) (g : ι → E × P → ℝ)
    (q : E × P) (s : E × M) : Prop :=
  parametricLagrangian F g s.2 (s.1, q.2) = q.1 ∧
    ∀ i, 0 ≤ s.2 i ∧ g i (s.1, q.2) ≤ 0 ∧ s.2 i * g i (s.1, q.2) = 0

omit [DecidableEq ι] in
private theorem lifted_residual_iff (F : E × P → E) (g : ι → E × P → ℝ)
    (q : E × P) (z : X) :
    mixedFischerBurmeisterResidual (liftedFreeField F g) (liftedSlackField g) z = pack q.1 q.2 0 ↔
      unpackParameter z = q.2 ∧
        IsShiftedParametricKKT F g q (unpackPrimal z, unpackMultiplier z) := by
  constructor
  · intro he
    have hp : unpackParameter z = q.2 := by
      ext j
      exact congrArg (fun v : X => v (Sum.inl (Sum.inr j))) he
    have hq : unpackPair z = (unpackPrimal z, q.2) := by rw [unpackPair_apply, hp]
    refine ⟨hp, ?_, fun i => ?_⟩
    · rw [← hq]
      ext j
      exact congrArg (fun v : X => v (Sum.inl (Sum.inl j))) he
    · rw [← hq]
      have h : fischerBurmeister (unpackMultiplier z i) (-g i (unpackPair z)) = 0 :=
        congrArg (fun v : X => v (Sum.inr i)) he
      simpa only [neg_nonneg, mul_neg, neg_eq_zero] using fischerBurmeister_eq_zero_iff.mp h
  · rintro ⟨hp, hstat, hcomp⟩
    have hq : unpackPair z = (unpackPrimal z, q.2) := by rw [unpackPair_apply, hp]
    ext j
    rcases j with (j | j) | j
    · change parametricLagrangian F g (unpackMultiplier z) (unpackPair z) j = _
      rw [hq]
      exact congrArg (fun v : E => v j) hstat
    · exact congrArg (fun v : P => v j) hp
    · change fischerBurmeister (unpackMultiplier z j) (-g j (unpackPair z)) = 0
      rw [hq, fischerBurmeister_eq_zero_iff]
      simpa only [neg_nonneg, mul_neg, neg_eq_zero] using hcomp j

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_pack : Continuous (fun y : (E × P) × M => pack y.1.1 y.1.2 y.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  rintro ((i | i) | i)
  · exact (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_fst)
  · exact (EuclideanSpace.proj i).continuous.comp (continuous_snd.comp continuous_fst)
  · exact (EuclideanSpace.proj i).continuous.comp continuous_snd

set_option maxHeartbeats 1000000 in
-- Elaborate the packed KKT equations and their finite family of smooth selections.
/-- The LICQ and SCOC specialization of the moving branch in
**Theorem 5.4.12(a)** of [facchinei2003finite]. The locally unique
primal-dual branch is PC¹ jointly in the problem parameter and an
independent constant shift of the field. -/
theorem exists_piecewiseC1_shifted_parametric_kkt_of_licq_scoc
    {F : E × P → E} {g : ι → E × P → ℝ} {x : E} {p₀ : P} {ell : M}
    (hF : ContDiff ℝ 1 F) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hK : IsShiftedParametricKKT F g (0, p₀) (x, ell))
    (hind : LinearIndependent ℝ (fun i : {i // g i (x, p₀) = 0} =>
      partialGradient (g i) (x, p₀)))
    (hscoc : HasStrongCoherentOrientation {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀))
      (parametricLagrangianPrimalJacobian F g (x, p₀))) :
    ∃ (v : E × P → E × M) (S : Set (E × P)) (k : ℕ) (B : Fin k → E × P → E × M),
      IsOpen S ∧ (0, p₀) ∈ S ∧ v (0, p₀) = (x, ell) ∧ IsPiecewiseC1WithOn v B S ∧
      (∀ᶠ q in 𝓝 (0, p₀), IsShiftedParametricKKT F g q (v q)) ∧
      ∀ᶠ w : (E × P) × (E × M) in 𝓝 ((0, p₀), (x, ell)),
        IsShiftedParametricKKT F g w.1 w.2 ↔ w.2 = v w.1 := by
  let z := pack x p₀ ell
  let G := liftedFreeField F g
  let H := liftedSlackField g
  let target (q : E × P) : X := pack q.1 q.2 0
  let out : X →L[ℝ] (E × M) := unpackPrimal.prod unpackMultiplier
  have hz : out z = (x, ell) := rfl
  have hT : ContDiff ℝ 1 target := by
    apply (contDiff_piLp 2).mpr
    rintro ((i | i) | i)
    · exact (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj i : P →L[ℝ] ℝ).contDiff.comp contDiff_snd
    · exact contDiff_const
  have hT₀ : target (0, p₀) = mixedFischerBurmeisterResidual G H z :=
    ((lifted_residual_iff F g (0, p₀) z).mpr ⟨rfl, hK⟩).symm
  have hmem : ell ∈ inequalityMultiplierSet {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀)) :=
    ⟨fun i => (hK.2 i).1, fun i hi => (mul_eq_zero.mp (hK.2 i).2.2).resolve_right hi, hK.1⟩
  have hstrong : hasExtendedStrongStabilityAt G H z := by
    obtain ⟨C, D, hD⟩ := liftedFields_jacobian (x := x) (p := p₀) (l := ell) hF hg
    have he (i : ι) : -H z i = g i (x, p₀) := neg_neg _
    unfold hasExtendedStrongStabilityAt
    simp only [he, show (fun i : ι => z (Sum.inr i)) = ell from rfl, G, H, z, hD]
    exact hasExtendedStrongStability_liftedSignedKKTJacobian
      (fun i => g i (x, p₀)) _ _ _ C D ell (fun i => (hK.2 i).2.1) hmem hind hscoc
  obtain ⟨w, U, B, hU, h₀, hw₀, hpc, hw, hu⟩ := exists_piecewiseC1_branch_of_extendedStrongStability
    (contDiff_liftedFreeField hF hg) (contDiff_liftedSlackField hg) hstrong hT.contDiffAt
    hT₀ (fun _ _ => rfl)
  let e := Fintype.equivFin (AdmissibleActiveSetChart H z)
  let v (q : E × P) := out (w q)
  have hv : ∀ᶠ q in 𝓝 (0, p₀), IsShiftedParametricKKT F g q (v q) :=
    hw.mono fun q h => ((lifted_residual_iff F g q (w q)).mp h).2
  refine ⟨v, U, _, fun i q => out (B (e.symm i) q), hU, h₀, ?_, ?_, hv, ?_⟩
  · change out (w (0, p₀)) = _
    rw [hw₀, hz]
  · refine ⟨⟨out.continuous.comp_continuousOn hpc.1.1, fun q hq => ?_⟩, fun i => ?_⟩
    · obtain ⟨i, hi⟩ := hpc.1.2 q hq
      exact ⟨e i, by
        change out (w q) = out (B (e.symm (e i)) q)
        rw [e.symm_apply_apply]
        exact congrArg out (show w q = B i q from hi)⟩
    · exact out.contDiff.comp_contDiffOn (hpc.2 (e.symm i))
  let lift (q : (E × P) × (E × M)) : (E × P) × X :=
    (q.1, pack q.2.1 q.1.2 q.2.2)
  have hLift : Tendsto lift (𝓝 ((0, p₀), (x, ell))) (𝓝 ((0, p₀), z)) := by
    have hC : Continuous lift := continuous_fst.prodMk
      (continuous_pack.comp (((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)).prodMk (continuous_snd.comp continuous_snd)))
    exact hC.continuousAt
  have hclose : ∀ᶠ w : (E × P) × (E × M) in 𝓝 ((0, p₀), (x, ell)),
      IsShiftedParametricKKT F g w.1 (v w.1) :=
    (continuous_fst.continuousAt (x := ((0, p₀), (x, ell)))).tendsto.eventually hv
  filter_upwards [hLift.eventually hu, hclose] with q hq hsol
  refine ⟨fun h => ?_, fun h => h.symm ▸ hsol⟩
  have hres := (lifted_residual_iff F g q.1 (lift q).2).mpr ⟨rfl, h⟩
  exact congrArg out (hq.mp hres)



omit [Fintype ι] [DecidableEq ι] in
private theorem eventuallyEq_partialGradient {f g : E × P → ℝ} {q₀ : E × P}
    (he : f =ᶠ[𝓝 q₀] g) : partialGradient f =ᶠ[𝓝 q₀] partialGradient g := by
  have he' : {q | f q = g q} ∈ 𝓝 q₀ := he
  obtain ⟨U, hU, ho, h₀⟩ := _root_.mem_nhds_iff.mp he'
  filter_upwards [ho.mem_nhds h₀] with q hq
  have ht : Tendsto (fun z : E => (z, q.2)) (𝓝 q.1) (𝓝 q) := by
    exact (continuous_id.prodMk continuous_const).continuousAt
  have hs : (fun z : E => f (z, q.2)) =ᶠ[𝓝 q.1] (fun z => g (z, q.2)) :=
    (ht.eventually (ho.mem_nhds hq)).mono fun z hz => hU hz
  exact hs.gradient_eq

set_option maxHeartbeats 1000000 in
-- Match both the KKT system and its derivative data on the smooth germ.
/-- Local smoothness at the base pair suffices for the shifted parametric
KKT branch. The local C¹ field and C² constraints can be extended to
globally smooth functions with the same values and derivatives nearby. -/
theorem exists_piecewiseC1_shifted_parametric_kkt_of_licq_scoc_local
    {F : E × P → E} {g : ι → E × P → ℝ} {x : E} {p₀ : P} {ell : M}
    (hF : ContDiffAt ℝ 1 F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hK : IsShiftedParametricKKT F g (0, p₀) (x, ell))
    (hind : LinearIndependent ℝ (fun i : {i // g i (x, p₀) = 0} =>
      partialGradient (g i) (x, p₀)))
    (hscoc : HasStrongCoherentOrientation {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀))
      (parametricLagrangianPrimalJacobian F g (x, p₀))) :
    ∃ (v : E × P → E × M) (S : Set (E × P)) (k : ℕ) (B : Fin k → E × P → E × M),
      IsOpen S ∧ (0, p₀) ∈ S ∧ v (0, p₀) = (x, ell) ∧ IsPiecewiseC1WithOn v B S ∧
      (∀ᶠ q in 𝓝 (0, p₀), IsShiftedParametricKKT F g q (v q)) ∧
      ∀ᶠ w : (E × P) × (E × M) in 𝓝 ((0, p₀), (x, ell)),
        IsShiftedParametricKKT F g w.1 w.2 ↔ w.2 = v w.1 := by
  obtain ⟨F', hF', hFe⟩ := hF.exists_contDiff_eventuallyEq (k := 1)
  choose g' hg' hge using fun i => (hg i).exists_contDiff_eventuallyEq (k := 2)
  have hGrad (i : ι) := eventuallyEq_partialGradient (hge i)
  have hG₀ : (fun i => g' i (x, p₀)) = (fun i => g i (x, p₀)) :=
    funext fun i => (hge i).self_of_nhds
  have hA₀ : (fun i => partialGradient (g' i) (x, p₀)) =
      (fun i => partialGradient (g i) (x, p₀)) :=
    funext fun i => (hGrad i).self_of_nhds
  have hLag : ∀ᶠ z in 𝓝 (x, p₀), ∀ l : M,
      parametricLagrangian F' g' l z = parametricLagrangian F g l z := by
    filter_upwards [hFe, eventually_all.mpr hGrad] with z hf hz
    intro l
    simp only [parametricLagrangian, hf, hz]
  have hB₀ : parametricLagrangianPrimalJacobian F' g' (x, p₀) =
      parametricLagrangianPrimalJacobian F g (x, p₀) := by
    funext l
    have he : parametricLagrangian F' g' l =ᶠ[𝓝 (x, p₀)] parametricLagrangian F g l :=
      hLag.mono fun z hz => hz l
    rw [parametricLagrangianPrimalJacobian, parametricLagrangianPrimalJacobian, he.fderiv_eq]
  have hBoth : ∀ᶠ z in 𝓝 (x, p₀),
      (∀ i, g' i z = g i z) ∧
        ∀ l : M, parametricLagrangian F' g' l z = parametricLagrangian F g l z :=
    (eventually_all.mpr hge).and hLag
  have hEq (q : E × P) (s : E × M)
      (hv : ∀ i, g' i (s.1, q.2) = g i (s.1, q.2))
      (hL : ∀ l : M, parametricLagrangian F' g' l (s.1, q.2) =
        parametricLagrangian F g l (s.1, q.2)) :
      IsShiftedParametricKKT F' g' q s ↔ IsShiftedParametricKKT F g q s := by
    simp only [IsShiftedParametricKKT, hv, hL]
  have hK' : IsShiftedParametricKKT F' g' (0, p₀) (x, ell) :=
    (hEq (0, p₀) (x, ell) hBoth.self_of_nhds.1 hBoth.self_of_nhds.2).mpr hK
  have hind' : LinearIndependent ℝ (fun i : {i // g' i (x, p₀) = 0} =>
      partialGradient (g' i) (x, p₀)) := by
    let e (i : {i // g' i (x, p₀) = 0}) : {i // g i (x, p₀) = 0} :=
      ⟨i, (congrFun hG₀ i).symm ▸ i.property⟩
    have hi : Function.Injective e := fun i j hh =>
      Subtype.ext (congrArg (fun k : {i // g i (x, p₀) = 0} => (k : ι)) hh)
    convert hind.comp e hi using 1
    funext i
    exact congrFun hA₀ i
  have hscoc' : HasStrongCoherentOrientation {i | g' i (x, p₀) = 0}
      (fun i => partialGradient (g' i) (x, p₀)) (F' (x, p₀))
      (parametricLagrangianPrimalJacobian F' g' (x, p₀)) := by
    rw [hB₀, hA₀, hFe.self_of_nhds]
    have he : {i | g' i (x, p₀) = 0} = {i | g i (x, p₀) = 0} := by
      ext i
      change g' i (x, p₀) = 0 ↔ g i (x, p₀) = 0
      rw [congrFun hG₀ i]
    rwa [he]
  obtain ⟨v, S, k, B, hS, h₀, hbase, hPC, hV, hUniq⟩ :=
    exists_piecewiseC1_shifted_parametric_kkt_of_licq_scoc hF' hg' hK' hind' hscoc'
  have ht : Tendsto (fun q : E × P => ((v q).1, q.2)) (𝓝 (0, p₀)) (𝓝 (x, p₀)) := by
    have hvC := ((hPC.1.1 (0, p₀) h₀).continuousAt (hS.mem_nhds h₀)).fst
    simpa only [hbase] using (hvC.prodMk continuous_snd.continuousAt).tendsto
  have ht' : Tendsto (fun w : (E × P) × (E × M) => (w.2.1, w.1.2))
      (𝓝 ((0, p₀), (x, ell))) (𝓝 (x, p₀)) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.prodMk_nhds
      (continuous_snd.comp continuous_fst).continuousAt.tendsto
  refine ⟨v, S, k, B, hS, h₀, hbase, hPC, ?_, ?_⟩
  · filter_upwards [hV, ht.eventually hBoth] with q hq he
    exact (hEq q (v q) he.1 he.2).mp hq
  · filter_upwards [hUniq, ht'.eventually hBoth] with w hw he
    exact (hEq w.1 w.2 he.1 he.2).symm.trans hw

omit [DecidableEq ι] in
private theorem shiftedKKT_isVI {F : E × P → E} {g : ι → E × P → ℝ}
    {q : E × P} {s : E × M} (hK : IsShiftedParametricKKT F g q s)
    (hg : ∀ i, DifferentiableAt ℝ (g i) (s.1, q.2))
    (hconv : ∀ i, ConvexOn ℝ univ (fun y => g i (y, q.2))) :
    IsVariationalInequalitySolution (fun y => F (y, q.2) - q.1) 0 0
      {y | ∀ i, g i (y, q.2) ≤ 0} s.1 := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  refine ⟨fun i => (hK.2 i).2.1, fun y hy => ?_⟩
  have hsign (i : ι) :
      s.2 i * ⟪partialGradient (g i) (s.1, q.2), y - s.1⟫ ≤ 0 := by
    by_cases hi : s.2 i = 0
    · rw [hi, zero_mul]
    · have hzero := (mul_eq_zero.mp (hK.2 i).2.2).resolve_left hi
      let L := ContinuousLinearMap.inl ℝ E P
      have hd : HasFDerivAt (fun z : E => g i (z, q.2))
          ((fderiv ℝ (g i) (s.1, q.2)).comp L) s.1 :=
        (hg i).hasFDerivAt.comp s.1
          ((hasFDerivAt_id (𝕜 := ℝ) s.1).prodMk (hasFDerivAt_const q.2 s.1))
      have hineq := ConvexAnalysis.le_add_of_hasFDerivAt_of_convexOn
        isOpen_univ (hconv i) (mem_univ s.1) hd (mem_univ y)
      have hh : ⟪partialGradient (g i) (s.1, q.2), y - s.1⟫ ≤ 0 := by
        rw [partialGradient, inner_gradient_left, hd.fderiv]
        rw [hzero, zero_add] at hineq
        exact hineq.trans (hy i)
      exact mul_nonpos_of_nonneg_of_nonpos (hK.2 i).1 hh
  have he := congrArg (fun v : E => ⟪v, y - s.1⟫) hK.1
  change ⟪parametricLagrangian F g s.2 (s.1, q.2), y - s.1⟫ = ⟪q.1, y - s.1⟫ at he
  simp only [parametricLagrangian, inner_add_left, sum_inner, real_inner_smul_left] at he
  rw [inner_sub_left]
  linarith only [he, Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hsign i]

omit [DecidableEq ι] in
private theorem base_inequalityMultiplierSet_eq_singleton
    {F : E × P → E} {g : ι → E × P → ℝ} {x : E} {p₀ : P} {ell : M}
    (hK : IsShiftedParametricKKT F g (0, p₀) (x, ell))
    (hind : LinearIndependent ℝ (fun i : {i // g i (x, p₀) = 0} =>
      partialGradient (g i) (x, p₀))) :
    inequalityMultiplierSet {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀)) = {ell} := by
  classical
  let I := {i | g i (x, p₀) = 0}
  let A : Finset ι := Finset.univ.filter (fun i => g i (x, p₀) = 0)
  have hA : (A : Set ι) = I := by ext i; simp [I, A]
  have hIA : LinearIndependent ℝ (fun i : A => partialGradient (g i) (x, p₀)) := by
    let e : A → I := fun i => ⟨i, hA ▸ i.property⟩
    exact hind.comp e (fun i j hij => Subtype.ext (congrArg (fun l : I => (l : ι)) hij))
  have hEll : ell ∈ inequalityMultiplierSet I (fun i => partialGradient (g i) (x, p₀))
      (F (x, p₀)) :=
    ⟨fun i => (hK.2 i).1, fun i hi => (mul_eq_zero.mp (hK.2 i).2.2).resolve_right hi, hK.1⟩
  ext μ
  rw [mem_singleton_iff]
  refine ⟨fun hμ => ?_, fun hμ => hμ.symm ▸ hEll⟩
  change μ ∈ inequalityMultiplierSet I _ _ at hμ
  rw [← hA] at hEll hμ
  exact eq_multiplier_of_linearIndependent hEll hμ hIA

set_option maxHeartbeats 1000000 in
-- Identify the derivative from the existing branch and the unique signed affine KKT model.
/-- **Theorem 5.4.12(b)** of [facchinei2003finite] for an existing
parametric solution branch under LICQ and SCOC. The right directional
derivative is the unique solution of the AVI for every directionally
optimal multiplier. -/
theorem theorem_5_4_12_directional_identification_of_licq_scoc
    {F : E × P → E} {g : ι → E × P → ℝ} {u : P → E} {p₀ dp : P} {ell : M} {v : E}
    (hF : ContDiffAt ℝ 1 F (u p₀, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (u p₀, p₀))
    (hK : IsShiftedParametricKKT F g (0, p₀) (u p₀, ell))
    (hind : LinearIndependent ℝ (fun i : {i // g i (u p₀, p₀) = 0} =>
      partialGradient (g i) (u p₀, p₀)))
    (hscoc : HasStrongCoherentOrientation {i | g i (u p₀, p₀) = 0}
      (fun i => partialGradient (g i) (u p₀, p₀)) (F (u p₀, p₀))
      (parametricLagrangianPrimalJacobian F g (u p₀, p₀)))
    (hMFCQ : ∃ d : E, ∀ i, g i (u p₀, p₀) = 0 → ⟪partialGradient (g i) (u p₀, p₀), d⟫ < 0)
    (hD : HasRightLineDerivAt u v p₀ dp)
    (hbranch : ∀ᶠ p in 𝓝 p₀, IsVariationalInequalitySolution (fun y => F (y, p)) 0 0
      {y | ∀ i, g i (y, p) ≤ 0} (u p)) :
    let I := {i | g i (u p₀, p₀) = 0}
    let a := fun i => partialGradient (g i) (u p₀, p₀)
    let b := fun i => fderiv ℝ (g i) (u p₀, p₀) (0, dp)
    ∀ μ ∈ directionalCriticalMultipliers I a b (F (u p₀, p₀)), ∀ y,
      IsVariationalInequalitySolution
        (fun z => fderiv ℝ (parametricLagrangian F g μ) (u p₀, p₀) (z, dp))
        0 0 (directionalCriticalPrimalSet I a b (F (u p₀, p₀))) y ↔ y = v := by
  classical
  dsimp only
  intro μ hμ y
  have hv := theorem_5_4_10_of_unique_multiplier (mem_of_mem_nhds hbranch) hF hg hMFCQ
    hD hbranch (base_inequalityMultiplierSet_eq_singleton hK hind) μ hμ
  let A : Finset ι := Finset.univ.filter (fun i => g i (u p₀, p₀) = 0)
  let I := {i | g i (u p₀, p₀) = 0}
  have hA : (A : Set ι) = I := by ext i; simp [I, A]
  let e : A → I := fun i => ⟨i, hA ▸ i.property⟩
  have hIA : LinearIndependent ℝ (fun i : A => partialGradient (g i) (u p₀, p₀)) :=
    hind.comp e (fun i j hij => Subtype.ext (congrArg (fun l : I => (l : ι)) hij))
  let L := fderiv ℝ (parametricLagrangian F g μ) (u p₀, p₀)
  have hEq (z : E) :
      L (z, dp) = L (0, dp) +
        (parametricLagrangianPrimalJacobian F g (u p₀, p₀) μ).toEuclideanLin z := by
    have he := LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply
      (L.comp (ContinuousLinearMap.inl ℝ E P)).toLinearMap) z
    change (parametricLagrangianPrimalJacobian F g (u p₀, p₀) μ).toEuclideanLin z = L (z, 0) at he
    rw [he, ← map_add]
    simp
  have hn := theorem_5_4_12_directional_avi_of_licq_scoc A
    (fun i => partialGradient (g i) (u p₀, p₀)) (fun i => fderiv ℝ (g i) (u p₀, p₀) (0, dp))
    (F (u p₀, p₀)) (parametricLagrangianPrimalJacobian F g (u p₀, p₀)) μ
    (by rw [hA]; exact hμ) hIA (by rw [hA]; exact hscoc) (L (0, dp))
  have he : L ∘ (fun z : E => (z, dp)) =
      fun z => L (0, dp) + (parametricLagrangianPrimalJacobian F g (u p₀, p₀) μ).toEuclideanLin z :=
    funext hEq
  rw [hA, ← he] at hn
  obtain ⟨w, _, huniq⟩ := hn
  exact ⟨fun hy => (huniq y hy).trans (huniq v hv).symm, fun h => h.symm ▸ hv⟩


set_option maxHeartbeats 1000000 in
-- Compare nearby VI multipliers to the unique base multiplier in the KKT neighborhood.
/-- Local existence, uniqueness, and PC¹ dependence of the primal
solution under LICQ and SCOC, with the parameter and a constant field
shift varying jointly. This gives the moving branch in
**Theorem 5.4.12(a)** of [facchinei2003finite]. -/
theorem theorem_5_4_12_parametric_branch_of_licq_scoc
    {F : E × P → E} {g : ι → E × P → ℝ} {x : E} {p₀ : P} {ell : M}
    (hF : ContDiffAt ℝ 1 F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hconv : ∀ p i, ConvexOn ℝ univ (fun y => g i (y, p)))
    (hK : IsShiftedParametricKKT F g (0, p₀) (x, ell))
    (hind : LinearIndependent ℝ (fun i : {i // g i (x, p₀) = 0} =>
      partialGradient (g i) (x, p₀)))
    (hMFCQ : ∃ d : E, ∀ i, g i (x, p₀) = 0 → ⟪partialGradient (g i) (x, p₀), d⟫ < 0)
    (hscoc : HasStrongCoherentOrientation {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀))
      (parametricLagrangianPrimalJacobian F g (x, p₀))) :
    ∃ (u : E × P → E) (S : Set (E × P)) (k : ℕ) (B : Fin k → E × P → E),
      IsOpen S ∧ (0, p₀) ∈ S ∧ u (0, p₀) = x ∧ IsPiecewiseC1WithOn u B S ∧
      (∀ᶠ q in 𝓝 (0, p₀), IsVariationalInequalitySolution (fun y => F (y, q.2) - q.1)
        0 0 {y | ∀ i, g i (y, q.2) ≤ 0} (u q)) ∧
      ∀ᶠ w : E × (E × P) in 𝓝 (x, (0, p₀)),
        IsVariationalInequalitySolution (fun y => F (y, w.2.2) - w.2.1)
          0 0 {y | ∀ i, g i (y, w.2.2) ≤ 0} w.1 ↔ w.1 = u w.2 := by
  classical
  obtain ⟨v, S, k, B, hS, h₀, hv₀, hvPC, hv, hvUniq⟩ :=
    exists_piecewiseC1_shifted_parametric_kkt_of_licq_scoc_local hF hg hK hind hscoc
  let u (q : E × P) := (v q).1
  let base : E × (E × P) := (x, (0, p₀))
  have hu₀ : u (0, p₀) = x := congrArg Prod.fst hv₀
  have hvNear : Tendsto (fun q : E × P => (u q, q.2)) (𝓝 (0, p₀)) (𝓝 (x, p₀)) := by
    have hc := ((hvPC.1.1 (0, p₀) h₀).continuousAt (hS.mem_nhds h₀)).fst
    have ht : ContinuousAt (fun q : E × P => (u q, q.2)) (0, p₀) :=
      hc.prodMk continuous_snd.continuousAt
    have h₀' : (u (0, p₀), p₀) = (x, p₀) := by rw [hu₀]
    exact h₀' ▸ ht.tendsto
  have hgNear : ∀ᶠ q in 𝓝 (x, p₀), ∀ i, ContDiffAt ℝ 2 (g i) q :=
    eventually_all.mpr fun i => (hg i).eventually (by simp)
  have hu : ∀ᶠ q in 𝓝 (0, p₀), IsVariationalInequalitySolution
      (fun y => F (y, q.2) - q.1) 0 0 {y | ∀ i, g i (y, q.2) ≤ 0} (u q) := by
    filter_upwards [hv, hvNear.eventually hgNear] with q hq hq'
    exact shiftedKKT_isVI hq (fun i => (hq' i).differentiableAt (by norm_num)) (hconv q.2)
  refine ⟨u, S, k, fun i q => (B i q).1, hS, h₀, hu₀, ?_, hu, ?_⟩
  · refine ⟨⟨hvPC.1.1.fst, fun q hq => ?_⟩, fun i => (hvPC.2 i).fst⟩
    obtain ⟨i, hi⟩ := hvPC.1.2 q hq
    exact ⟨i, congrArg Prod.fst (show v q = B i q from hi)⟩
  let pull : E × (E × P) → E × P := fun q => (q.1, q.2.2)
  let F' (q : E × (E × P)) := F (pull q) - q.2.1
  let g' (i : ι) (q : E × (E × P)) := g i (pull q)
  have hPull : ContDiff ℝ 2 pull := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hF' : ContDiffAt ℝ 1 F' base := (hF.comp base ((hPull.of_le (by norm_num)).contDiffAt)).sub
    (contDiffAt_fst.comp base contDiffAt_snd)
  have hg' (i : ι) : ContDiffAt ℝ 2 (g' i) base := (hg i).comp base hPull.contDiffAt
  have hBase : IsVariationalInequalitySolution (fun y => F' (y, base.2)) 0 0
      {y | ∀ i, g' i (y, base.2) ≤ 0} base.1 := by
    rw [show base.1 = u (0, p₀) from hu₀.symm]
    exact mem_of_mem_nhds hu
  obtain ⟨c, hc, hclose⟩ := eventually_parametric_viInequalityMultipliers_close hBase
    (fun i => (hg' i).of_le (by norm_num)) hF'.continuousAt hMFCQ
  let a (w : E × (E × P)) (i : ι) := partialGradient (g' i) w
  let R (w : E × (E × P)) := ‖F' w - F' base‖ +
    ∑ i with g' i base = 0, ‖a w i - a base i‖
  have hR : ContinuousAt R base := by
    refine (hF'.continuousAt.sub continuousAt_const).norm.add ?_
    change Tendsto (fun w => ∑ i with g' i base = 0, ‖a w i - a base i‖) (𝓝 base) _
    refine tendsto_finsetSum _ fun i _ => ?_
    have hc : ContinuousAt (a · i) base :=
      continuousAt_partialGradient ((hg' i).of_le (by norm_num))
    exact ((hc.sub continuousAt_const).norm).tendsto
  have hR₀ : R base = 0 := by simp [R]
  obtain ⟨r, hr, hReg⟩ := Metric.eventually_nhds_iff.mp hvUniq
  have hrClose : ∀ᶠ w in 𝓝 base, c * R w < r := by
    have hh : ContinuousAt (fun w => c * R w) base := continuousAt_const.mul hR
    exact hh.eventually_lt continuousAt_const (by simpa only [hR₀, mul_zero] using hr)
  have hrBall : ∀ᶠ w in 𝓝 base, dist w base < r := Metric.ball_mem_nhds _ hr
  have hProj : ∀ᶠ w : E × (E × P) in 𝓝 base,
      IsVariationalInequalitySolution (fun y => F (y, w.2.2) - w.2.1) 0 0
        {y | ∀ i, g i (y, w.2.2) ≤ 0} (u w.2) :=
    (continuous_snd.continuousAt (x := base)).tendsto.eventually hu
  filter_upwards [hclose, hrClose, hrBall, hProj] with w hM hrM hw hsol
  refine ⟨fun h => ?_, fun he => he.symm ▸ hsol⟩
  obtain ⟨⟨μ, hμ⟩, hAll⟩ := hM h
  obtain ⟨ν, hν, hdist⟩ := hAll μ hμ
  have hSg := base_inequalityMultiplierSet_eq_singleton hK hind
  have hν' : ν ∈ inequalityMultiplierSet {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀)) := by
    change ν ∈ inequalityMultiplierSet {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀) - 0) at hν
    simpa only [sub_zero] using hν
  have hνell : ν = ell := by rwa [hSg, mem_singleton_iff] at hν'
  have hμr : dist μ ell < r := by
    rw [← hνell, dist_eq_norm]
    exact hdist.trans_lt hrM
  have hW : dist (w.2, w.1, μ) ((0, p₀), x, ell) < r := by
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff]
    rw [Prod.dist_eq, max_lt_iff] at hw
    exact ⟨hw.2, max_lt_iff.mpr ⟨hw.1, hμr⟩⟩
  have hK' : IsShiftedParametricKKT F g w.2 (w.1, μ) := by
    have hStat : F (w.1, w.2.2) - w.2.1 +
        ∑ i, μ i • partialGradient (g i) (w.1, w.2.2) = 0 := hμ.2.2
    refine ⟨?_, fun i => ⟨hμ.1 i, (isVariationalInequalitySolution_zero_zero_iff.mp h).1 i, ?_⟩⟩
    · change F (w.1, w.2.2) + (∑ i, μ i • partialGradient (g i) (w.1, w.2.2)) = w.2.1
      exact sub_eq_zero.mp (by rw [← hStat]; abel)
    · by_cases hi : g i (w.1, w.2.2) = 0
      · rw [hi, mul_zero]
      · rw [hμ.2.1 i hi, zero_mul]
  exact congrArg Prod.fst ((hReg hW).mp hK')


omit [Fintype ι] [DecidableEq ι] in
private theorem stronglyStable_of_shift_branch {K : Set E} {F : E → E} {x : E}
    {u : E → E} {D : Set E} {k : ℕ} {B : Fin k → E → E} (hF : Continuous F)
    (hD : IsOpen D) (h₀ : (0 : E) ∈ D) (hu₀ : u 0 = x)
    (hPC : IsPiecewiseC1WithOn u B D)
    (hU : ∀ᶠ q in 𝓝 (0 : E),
      IsVariationalInequalitySolution (fun y => q + F y) 0 0 K (u q))
    (huniq : ∀ᶠ w : E × E in 𝓝 (x, 0),
      IsVariationalInequalitySolution (fun y => w.2 + F y) 0 0 K w.1 ↔ w.1 = u w.2) :
    IsVIStronglyStableSolution K F x := by
  obtain ⟨s, hs, _, L, hL⟩ := hPC.exists_lipschitzOnWith hD h₀
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp huniq
  let c : ℝ := L + 1
  have hc : 0 < c := by positivity
  have huC : ContinuousAt u 0 := (hPC.1.1 0 h₀).continuousAt (hD.mem_nhds h₀)
  have hlim : Tendsto u (𝓝 0) (𝓝 x) := by simpa only [hu₀] using huC.tendsto
  have hUball : ∀ᶠ q in 𝓝 (0 : E), u q ∈ Metric.ball x r :=
    hlim.eventually (Metric.ball_mem_nhds _ hr)
  have hnear : ∀ᶠ q in 𝓝 (0 : E), ‖q‖ < min r s := by
    have h : ∀ᶠ q in 𝓝 (0 : E), q ∈ Metric.ball 0 (min r s) :=
      Metric.ball_mem_nhds _ (lt_min hr hs)
    exact h.mono fun q hq => by simpa only [Metric.mem_ball, dist_zero_right] using hq
  obtain ⟨ε, hε, hLoc⟩ := Metric.eventually_nhds_iff.mp ((hU.and hUball).and hnear)
  have hE (q : E) (hq : ‖q‖ < ε) :
      (IsVariationalInequalitySolution (fun y => q + F y) 0 0 K (u q) ∧
        u q ∈ Metric.ball x r) ∧ ‖q‖ < min r s :=
    hLoc (by simpa only [dist_zero_right] using hq)
  apply IsVIStronglyRegularSolution.isVIStronglyStableSolution hF
  refine ⟨?_, c, hc, r, hr, ε, hε, ?_, ?_⟩
  · simpa only [hu₀, zero_add] using hU.self_of_nhds
  · intro q hq
    exact ⟨u q, (hE q hq).1.2, (hE q hq).1.1⟩
  · intro q hq q' hq' y hy y' hy' hs₁ hs₂
    have hQ := (hE q hq).2
    have hQ' := (hE q' hq').2
    have he (z t : E) (hz : z ∈ Metric.ball x r) (ht : ‖t‖ < min r s)
        (h : IsVariationalInequalitySolution (fun w => t + F w) 0 0 K z) : z = u t := by
      apply (hb (y := (z, t)) ?_).mp h
      rw [Prod.dist_eq, dist_zero_right, max_lt_iff]
      exact ⟨hz, ht.trans_le (min_le_left _ _)⟩
    rw [he y q hy hQ hs₁, he y' q' hy' hQ' hs₂]
    have hqS : q ∈ Metric.ball 0 s := by
      simpa only [Metric.mem_ball, dist_zero_right] using hQ.trans_le (min_le_right _ _)
    have hq'S : q' ∈ Metric.ball 0 s := by
      simpa only [Metric.mem_ball, dist_zero_right] using hQ'.trans_le (min_le_right _ _)
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hL.dist_le_mul q hqS q' hq'S).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

set_option maxHeartbeats 1000000 in
-- Restrict the joint branch to the constant-shift and moving-parameter slices.
/-- The LICQ specialization of **Theorem 5.4.12** of
[facchinei2003finite] for locally smooth data. The fixed VI is strongly
stable, the moving VI has a unique local PC¹ branch, and the directional
derivatives are the unique solutions of the directional affine VIs. -/
theorem theorem_5_4_12_of_licq_scoc
    {F : E × P → E} {g : ι → E × P → ℝ} {x : E} {p₀ : P}
    (hF : ContDiffAt ℝ 1 F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hFfixed : Continuous (fun y => F (y, p₀)))
    (hconv : ∀ p i, ConvexOn ℝ univ (fun y => g i (y, p)))
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0
      {y | ∀ i, g i (y, p₀) ≤ 0} x)
    (hind : LinearIndependent ℝ (fun i : {i // g i (x, p₀) = 0} =>
      partialGradient (g i) (x, p₀)))
    (hMFCQ : ∃ d : E, ∀ i, g i (x, p₀) = 0 → ⟪partialGradient (g i) (x, p₀), d⟫ < 0)
    (hscoc : HasStrongCoherentOrientation {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀))
      (parametricLagrangianPrimalJacobian F g (x, p₀))) :
    IsVIStronglyStableSolution {y | ∀ i, g i (y, p₀) ≤ 0} (fun y => F (y, p₀)) x ∧
    ∃ (u : P → E) (S : Set P) (k : ℕ) (B : Fin k → P → E),
      IsOpen S ∧ p₀ ∈ S ∧ u p₀ = x ∧ IsPiecewiseC1WithOn u B S ∧
      (∀ᶠ p in 𝓝 p₀, IsVariationalInequalitySolution (fun y => F (y, p))
        0 0 {y | ∀ i, g i (y, p) ≤ 0} (u p)) ∧
      (∀ᶠ w : E × P in 𝓝 (x, p₀),
        IsVariationalInequalitySolution (fun y => F (y, w.2)) 0 0 {y | ∀ i, g i (y, w.2) ≤ 0} w.1
          ↔ w.1 = u w.2) ∧
      ∀ dp,
        let I := {i | g i (x, p₀) = 0}
        let a := fun i => partialGradient (g i) (x, p₀)
        let b := fun i => fderiv ℝ (g i) (x, p₀) (0, dp)
        ∀ μ ∈ directionalCriticalMultipliers I a b (F (x, p₀)), ∀ y,
          IsVariationalInequalitySolution
            (fun z => fderiv ℝ (parametricLagrangian F g μ) (x, p₀) (z, dp))
            0 0 (directionalCriticalPrimalSet I a b (F (x, p₀))) y ↔
            y = bouligandDerivative u p₀ dp := by
  obtain ⟨_, _, hm⟩ := eventually_parametric_viInequalityMultipliers_close hx
    (fun i => (hg i).of_le (by norm_num)) hF.continuousAt hMFCQ
  obtain ⟨ell, hell⟩ := (hm.self_of_nhds hx).1
  have hK : IsShiftedParametricKKT F g (0, p₀) (x, ell) := by
    have hfeas := (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
    refine ⟨hell.2.2, fun i => ⟨hell.1 i, hfeas i, ?_⟩⟩
    by_cases hi : g i (x, p₀) = 0
    · rw [hi, mul_zero]
    · rw [hell.2.1 i hi, zero_mul]
  obtain ⟨v, D, k, B, hD, h₀, hv₀, hvPC, hv, huniq⟩ :=
    theorem_5_4_12_parametric_branch_of_licq_scoc hF hg hconv hK hind hMFCQ hscoc
  let e (q : E) : E × P := (-q, p₀)
  let p (q : P) : E × P := (0, q)
  have he : ContDiff ℝ 1 e := contDiff_id.neg.prodMk contDiff_const
  have hp : ContDiff ℝ 1 p := contDiff_const.prodMk contDiff_id
  have hE₀ : e 0 = (0, p₀) := by simp [e]
  have hlim : Tendsto e (𝓝 0) (𝓝 (0, p₀)) := by
    simpa only [hE₀] using (he.continuous.continuousAt (x := 0)).tendsto
  have hlimP : Tendsto p (𝓝 p₀) (𝓝 (0, p₀)) := hp.continuous.continuousAt
  have hLP : Tendsto (fun w : E × P => (w.1, p w.2)) (𝓝 (x, p₀)) (𝓝 (x, (0, p₀))) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds
      (hlimP.comp continuous_snd.continuousAt.tendsto)
  have hLE : Tendsto (fun w : E × E => (w.1, e w.2)) (𝓝 (x, 0)) (𝓝 (x, (0, p₀))) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds
      (hlim.comp continuous_snd.continuousAt.tendsto)
  have hcomp {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {j : T → E × P}
      (hj : ContDiff ℝ 1 j) :
      IsPiecewiseC1WithOn (v ∘ j) (fun i => B i ∘ j) (j ⁻¹' D) := by
    refine ⟨⟨hvPC.1.1.comp hj.continuous.continuousOn (mapsTo_preimage j D), ?_⟩,
      fun i => (hvPC.2 i).comp hj.contDiffOn (mapsTo_preimage j D)⟩
    exact fun q hq => hvPC.1.2 (j q) hq
  have hstable : IsVIStronglyStableSolution {y | ∀ i, g i (y, p₀) ≤ 0} (fun y => F (y, p₀)) x := by
    apply stronglyStable_of_shift_branch (u := v ∘ e) (D := e ⁻¹' D) hFfixed
      (hD.preimage he.continuous) (by change e 0 ∈ D; rwa [hE₀])
      (by simpa [e] using hv₀) (hcomp (j := e) he)
    · simpa only [e, Function.comp_apply, sub_neg_eq_add, add_comm] using hlim.eventually hv
    · simpa only [e, Function.comp_apply, sub_neg_eq_add, add_comm] using hLE.eventually huniq
  let u := v ∘ p
  let S := p ⁻¹' D
  have hS : IsOpen S := hD.preimage hp.continuous
  have hu₀ : u p₀ = x := hv₀
  have hpc := hcomp (j := p) hp
  have obtained : ∀ᶠ q in 𝓝 p₀, IsVariationalInequalitySolution (fun y => F (y, q))
      0 0 {y | ∀ i, g i (y, q) ≤ 0} (u q) := by
    simpa only [p, u, Function.comp_apply, sub_zero] using hlimP.eventually hv
  refine ⟨hstable, u, S, k, fun i => B i ∘ p, hS, h₀, hu₀, hpc, obtained, ?_, ?_⟩
  · simpa only [p, u, Function.comp_apply, sub_zero] using hLP.eventually huniq
  have hB : HasBouligandDerivativeAt u (bouligandDerivative u p₀) p₀ :=
    (hpc.hasBouligandDerivativeAt hS h₀
      (fun i => (((hpc.2 i p₀ h₀).contDiffAt (hS.mem_nhds h₀)).differentiableAt
        one_ne_zero).hasFDerivAt)).1
  intro dp
  have hh := theorem_5_4_12_directional_identification_of_licq_scoc
    (u := u) (dp := dp) (by rwa [hu₀])
      (by rwa [hu₀]) (by rwa [hu₀])
      (by rwa [hu₀]) (by rwa [hu₀]) (by rwa [hu₀]) (hB.2 dp) obtained
  simpa only [hu₀] using hh

end FacchineiPang.Chapter05
