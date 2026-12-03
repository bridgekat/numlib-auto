/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.FromRegularHomotopy
import Numlib.Topology.Degree.RegularIntegral

/-!
# Reduction of regular homotopy invariance to a Jacobian integral

It suffices to conserve the integral of the signed spatial determinant
against a smooth test function supported away from the side boundary.
The regular endpoint formulas then use a single normalized test function.
-/

open Bornology MeasureTheory Metric Set Topology
open scoped ContDiff

namespace BrouwerDegree

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Conservation of the localized signed Jacobian integral along smooth
homotopies. The support radius is strictly below the boundary clearance. -/
def SmoothJacobianIntegralInvariance (κ : Type*) [Fintype κ] : Prop :=
  ∀ {U : Set (EuclideanSpace ℝ κ)} {H : ℝ × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ},
    IsOpen U → IsBounded U → ContDiff ℝ ∞ H →
    ∀ {r : ℝ}, 0 < r → (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, r < ‖H (t, x)‖) →
    ∀ {w : EuclideanSpace ℝ κ → ℝ}, ContDiff ℝ ∞ w → (∀ y ∉ ball 0 r, w y = 0) →
    ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      (∫ x in closure U, (fderiv ℝ (fun y ↦ H (s, y)) x).det * w (H (s, x))) =
        ∫ x in closure U, (fderiv ℝ (fun y ↦ H (t, y)) x).det * w (H (t, x))

/-- Conservation of the localized Jacobian integral implies equality of
signed counts between any two regular slices, including when intermediate
slices are singular. -/
theorem smoothRegularHomotopyInvariance_of_jacobianIntegral
    (hInv : SmoothJacobianIntegralInvariance ι) : SmoothRegularHomotopyInvariance ι := by
  intro U H ho hb hH hav s t hs ht hsreg htreg
  have hK := hb.isCompact_closure
  have hroot (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ closure U)
      (he : H (v, x) = 0) : x ∈ U := by
    by_contra hn
    exact hav v hv x (by rw [frontier, ho.interior_eq]; exact ⟨hx, hn⟩) he
  have hloc (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1)
      (hreg : ∀ x ∈ U, H (v, x) = 0 → (fderiv ℝ (fun y ↦ H (v, y)) x).det ≠ 0) :=
    exists_regularSignedCount_eq_integral hK
      ((hH.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
      (fun x hx he ↦ (ho.subset_interior_iff.mpr subset_closure) (hroot v hv x hx he))
      (fun x hx he ↦ hreg x (hroot v hv x hx he) he)
  obtain ⟨rₛ, hₛ, hIₛ⟩ := hloc s hs hsreg
  obtain ⟨rₜ, hₜ, hIₜ⟩ := hloc t ht htreg
  have hfront : IsCompact (frontier U) :=
    hK.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hside : IsCompact (Icc (0 : ℝ) 1 ×ˢ frontier U) := isCompact_Icc.prod hfront
  obtain ⟨δ, hδ, hsep⟩ := hside.exists_forall_le' hH.continuous.norm.continuousOn
    (fun z hz ↦ norm_pos_iff.mpr (hav z.1 hz.1 z.2 hz.2))
  let r := min (δ / 2) (min rₛ rₜ)
  have hr : 0 < r := lt_min (half_pos hδ) (lt_min hₛ hₜ)
  let b : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let w := b.normed volume
  have hw : ContDiff ℝ ∞ w := b.contDiff_normed
  have hzero (y : E) (hy : y ∉ ball (0 : E) r) : w y = 0 := by
    have he : Function.support w = ball (0 : E) r := b.support_normed_eq
    exact Function.notMem_support.mp (he.symm ▸ hy)
  have hwint : ∫ y, w y = 1 := b.integral_normed
  have hclear (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier U) :
      r < ‖H (v, x)‖ :=
    ((min_le_left _ _).trans_lt (half_lt_self hδ)).trans_le (hsep (v, x) ⟨hv, hx⟩)
  have hI := hInv ho hb hH hr hclear hw hzero hs ht
  have hzs (y : E) (hy : y ∉ ball (0 : E) rₛ) : w y = 0 :=
    hzero y (fun hb ↦ hy (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hb))
  have hzt (y : E) (hy : y ∉ ball (0 : E) rₜ) : w y = 0 :=
    hzero y (fun hb ↦ hy (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hb))
  have hsI := hIₛ w hw.continuous hzs
  have htI := hIₜ w hw.continuous hzt
  simp only [Function.comp_def, id_eq] at hsI htI
  rw [hsI, htI, hwint, mul_one, mul_one] at hI
  have hcount (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      regularSignedCount (fun x ↦ H (v, x)) U 0 =
        regularSignedCount (fun x ↦ H (v, x)) (closure U) 0 := by
    unfold regularSignedCount
    have he : {x ∈ U | H (v, x) = 0} = {x ∈ closure U | H (v, x) = 0} := by
      ext x
      exact ⟨fun hx ↦ ⟨subset_closure hx.1, hx.2⟩, fun hx ↦ ⟨hroot v hv x hx.1 hx.2, hx.2⟩⟩
    rw [he]
  rw [hcount s hs, hcount t ht]
  exact_mod_cast hI

end BrouwerDegree
