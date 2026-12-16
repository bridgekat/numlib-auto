/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Box.QiResidual
import Numlib.Analysis.Variational.Inequality.Box
import Numlib.Analysis.Variational.Inequality.Existence

/-!
# The Qi merit function for box variational inequalities
-/

open Bornology Filter Set Topology
open scoped NNReal

namespace BoxVI

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "K[" a "," b "]" => euclideanBox (fun i ↦ (a i : EReal)) (fun i ↦ (b i : EReal))

/-- The vector Qi residual applies the scalar Qi formula at each coordinate
with its own finite bounds. -/
noncomputable def qiBoxResidual (a b : E) (F : E → E) (x : E) : E :=
  WithLp.toLp 2 (fun i ↦ qiResidual (a i) (b i) (x i, F x i))

/-- The squared-residual merit for the finite box. -/
noncomputable def qiBoxMerit (a b : E) (F : E → E) (x : E) : ℝ :=
  ‖qiBoxResidual a b F x‖ ^ 2 / 2

private theorem mem_finiteBox_iff {a b x : E} :
    x ∈ K[a,b] ↔ ∀ i, x i ∈ Icc (a i) (b i) := by
  simp [euclideanBox]

/-- The Qi residual vanishes exactly at solutions of the finite box VI. -/
theorem qiBoxResidual_eq_zero_iff {a b : E} (hab : ∀ i, a i ≤ b i) (F : E → E) (x : E) :
    qiBoxResidual a b F x = 0 ↔ IsVariationalInequalitySolution F 0 0 (K[a,b]) x := by
  classical
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · intro h
    have hcoord (i : ι) := (qiResidual_eq_zero_iff (hab i)).mp
      (congrArg (fun v : E ↦ v i) h)
    refine ⟨mem_finiteBox_iff.mpr (fun i ↦ (hcoord i).1), fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]
    apply Finset.sum_nonneg
    intro i _
    simpa only [PiLp.sub_apply, Real.inner_apply, mul_comm] using
      (hcoord i).2 _ ((mem_finiteBox_iff.mp hy) i)
  · rintro ⟨hx, h⟩
    ext i
    apply (qiResidual_eq_zero_iff (hab i)).mpr
    refine ⟨(mem_finiteBox_iff.mp hx) i, fun z hz ↦ ?_⟩
    let w : E := PiLp.single 2 i (z - x i)
    have hy : x + w ∈ K[a,b] := by
      apply mem_finiteBox_iff.mpr
      intro j
      by_cases hji : j = i
      · subst j
        simpa [w, PiLp.single_apply] using hz
      · simpa [w, PiLp.single_apply, hji, Ne.symm hji] using (mem_finiteBox_iff.mp hx) j
    have h' := h (x + w) hy
    rw [add_sub_cancel_left, EuclideanSpace.inner_single_right] at h'
    simpa only [mul_comm, RCLike.conj_to_real] using h'

/-- The vector Qi residual is semismooth for continuously differentiable fields. -/
theorem isSemismoothAt_qiBoxResidual (a b : E) {F : E → E} (hF : ContDiff ℝ 1 F) (x : E) :
    IsSemismoothAt (qiBoxResidual a b F) x := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
  let R (z : E) (i : ι) := qiResidual (a i) (b i) (z i, F z i)
  have hR : IsSemismoothAt R x := by
    refine IsSemismoothAt.pi fun i ↦ ?_
    let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hi : ContDiff ℝ 1 (fun z : E ↦ (z i, F z i)) := P.contDiff.prodMk (P.contDiff.comp hF)
    have h := IsSemismoothAt.comp (g := qiResidual (a i) (b i)) (f := fun z : E ↦ (z i, F z i))
      (isStronglySemismoothAt_qiResidual (a i) (b i) (x i, F x i)).isSemismoothAt
      hi.contDiffAt.isSemismoothAt
    exact h
  exact (L.contDiff.contDiffAt.isSemismoothAt (a := R x)).comp hR

/-- A locally Lipschitz field Jacobian gives strong semismoothness of
the vector Qi residual. -/
theorem isStronglySemismoothAt_qiBoxResidual (a b : E) {F : E → E} (hF : ContDiff ℝ 1 F)
    (hJF : LocallyLipschitz (fderiv ℝ F)) (x : E) :
    IsStronglySemismoothAt (qiBoxResidual a b F) x := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
  let R (z : E) (i : ι) := qiResidual (a i) (b i) (z i, F z i)
  obtain ⟨C, W, hW, hL⟩ := hJF x
  have hFx := hF.contDiffAt.isStronglySemismoothAt_of_lipschitzOnWith_fderiv hW hL
  have hR : IsStronglySemismoothAt R x := by
    refine IsStronglySemismoothAt.pi fun i ↦ ?_
    let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hi : IsStronglySemismoothAt (fun z : E ↦ (z i, F z i)) x :=
      (P.isStronglySemismoothAt x).prodMk ((P.isStronglySemismoothAt (F x)).comp hFx)
    have h := IsStronglySemismoothAt.comp (g := qiResidual (a i) (b i))
      (f := fun z : E ↦ (z i, F z i))
      (isStronglySemismoothAt_qiResidual (a i) (b i) (x i, F x i)) hi
    exact h
  exact (L.isStronglySemismoothAt (R x)).comp hR

private theorem isBounded_qiBoxMerit_sublevel {a b : E} (hab : ∀ i, a i ≤ b i) (F : E → E) (r : ℝ) :
    IsBounded {x | qiBoxMerit a b F x ≤ r} := by
  let C := ‖a‖ + ‖b‖ + Real.sqrt (2 * r)
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (∑ _ : ι, C ^ 2), fun x hx ↦ ?_⟩
  have hx' : ‖qiBoxResidual a b F x‖ ≤ Real.sqrt (2 * r) := by
    apply Real.le_sqrt_of_sq_le
    change ‖qiBoxResidual a b F x‖ ^ 2 / 2 ≤ r at hx
    linarith
  have hmax (i : ι) : max |a i| |b i| ≤ ‖a‖ + ‖b‖ :=
    max_le ((PiLp.norm_apply_le a i).trans (le_add_of_nonneg_right (norm_nonneg _)))
      ((PiLp.norm_apply_le b i).trans (le_add_of_nonneg_left (norm_nonneg _)))
  have hC (i : ι) : |x i| ≤ C :=
    (abs_le_max_abs_add_abs_qiResidual (hab i)).trans
      (add_le_add (hmax i) ((PiLp.norm_apply_le (qiBoxResidual a b F x) i).trans hx'))
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (abs_nonneg _) (hC i) 2)

/-- The Qi merit is coercive at infinity for every field. -/
theorem qiBoxMerit_tendsto_cobounded {a b : E} (hab : ∀ i, a i ≤ b i) (F : E → E) :
    Tendsto (qiBoxMerit a b F) (cobounded E) atTop := by
  apply tendsto_atTop.mpr
  intro r
  have h := isBounded_qiBoxMerit_sublevel hab F r
  exact (show ∀ᶠ x in cobounded E, ¬ qiBoxMerit a b F x ≤ r from h).mono
    (fun _ hx ↦ (lt_of_not_ge hx).le)

private theorem isCompact_realBox (a b : E) : IsCompact (K[a,b]) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  have he : K[a,b] = L '' (Set.pi univ fun i ↦ Icc (a i) (b i)) := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ ↦ (mem_finiteBox_iff.mp hx) i, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact mem_finiteBox_iff.mpr fun i ↦ hy i (mem_univ i)
  rw [he]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image L.continuous

private theorem convex_realBox (a b : E) : Convex ℝ (K[a,b]) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have he : K[a,b] = L ⁻¹' (Set.pi univ fun i ↦ Icc (a i) (b i)) := by
    ext x
    rw [mem_finiteBox_iff, mem_preimage, mem_univ_pi]
    rfl
  rw [he]
  exact (convex_pi fun i _ ↦ convex_Icc (a i) (b i)).linear_preimage L.toLinearMap

/-- On a nonempty finite box with continuous field there is a global
Qi merit minimizer, and the global minimizers are precisely the VI solutions. -/
theorem qiBoxMerit_minimizers_eq_solutions {a b : E} (hab : ∀ i, a i ≤ b i) {F : E → E}
    (hF : Continuous F) :
    (∃ x, IsMinOn (qiBoxMerit a b F) univ x) ∧
      ∀ x, IsMinOn (qiBoxMerit a b F) univ x ↔
        IsVariationalInequalitySolution F 0 0 (K[a,b]) x := by
  obtain ⟨u, hu⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution
    ⟨a, mem_finiteBox_iff.mpr (fun i ↦ ⟨le_rfl, hab i⟩)⟩
    (isCompact_realBox a b) (convex_realBox a b) hF.continuousOn).1
  have hzero (x : E) (hx : IsVariationalInequalitySolution F 0 0 (K[a,b]) x) :
      qiBoxMerit a b F x = 0 := by
    simp [qiBoxMerit, (qiBoxResidual_eq_zero_iff hab F x).mpr hx]
  have hmin (x : E) (hx : IsVariationalInequalitySolution F 0 0 (K[a,b]) x) :
      IsMinOn (qiBoxMerit a b F) univ x := by
    intro y _
    change qiBoxMerit a b F x ≤ qiBoxMerit a b F y
    rw [hzero x hx]
    change 0 ≤ ‖qiBoxResidual a b F y‖ ^ 2 / 2
    positivity
  refine ⟨⟨u, hmin u hu⟩, fun x ↦ ⟨?_, hmin x⟩⟩
  intro hx
  have hle : qiBoxMerit a b F x ≤ qiBoxMerit a b F u := hx (mem_univ u)
  rw [hzero u hu] at hle
  apply (qiBoxResidual_eq_zero_iff hab F x).mp
  apply norm_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := 2)
  change ‖qiBoxResidual a b F x‖ ^ 2 / 2 ≤ 0 at hle
  exact le_antisymm (by linarith) (sq_nonneg _)

end BoxVI
