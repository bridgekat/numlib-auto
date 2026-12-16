/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.ConeDual
import Numlib.Analysis.Convex.Polyhedral.Recession
import Numlib.Analysis.Variational.Inequality.AffineCopositiveExistence

/-!
# Range and domain of affine variational inequalities

The range is contained in the domain, which is convex on a convex feasible
set. A closed convex cone problem with a convex range and solid kernel dual
has equality of the range, domain and a shifted kernel dual under copositivity.
For a polyhedron, copositivity plus on the recession cone identifies that
shifted kernel dual with the domain.
-/

open Set ConvexAnalysis
open scoped Pointwise

namespace AffineVI

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Set V} {A : V →ₗ[ℝ] V}
local notation:max "D" s:max => (PointedCone.dual (innerₗ V) s : Set V)

/-- The domain is convex when the feasible set is convex. -/
theorem convex_domain (hK : Convex ℝ K) : Convex ℝ (domain K A) :=
  ((PointedCone.dual (innerₗ V) (rayDirections K) : ConvexCone ℝ V).convex).sub
    (hK.linear_image A)

/-- A solvable shift belongs to the domain for a closed convex feasible set. -/
theorem range_subset_domain (hK : Convex ℝ K) (hcl : IsClosed K) : range K A ⊆ domain K A := by
  rintro q ⟨x, hx⟩
  obtain ⟨hxK, hVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  unfold domain
  refine ⟨q + A x, ?_, A x, mem_image_of_mem _ hxK, add_sub_cancel_right _ _⟩
  rw [rayDirections_eq_recessionCone hK hcl ⟨x, hxK⟩]
  intro d hd
  rw [innerₗ_apply_apply, real_inner_comm]
  have h := hVI (x + d) (add_mem_of_mem_recessionCone hd hxK)
  rwa [add_sub_cancel_left] at h

/-- The domain is contained in the kernel dual minus the linear image of the feasible set. -/
theorem domain_subset_dual_kernel_sub_image : domain K A ⊆ D (kernel K A) - A '' K := by
  apply sub_subset_sub_right
  exact PointedCone.dual_anti fun _ hd => (isVariationalInequalitySolution_zero_zero_iff.mp hd).1

private theorem smul_mem_range (C : PointedCone ℝ V) {q : V}
    (h : q ∈ range (C : Set V) A) {t : ℝ} (ht : 0 ≤ t) :
    t • q ∈ range (C : Set V) A := by
  obtain ⟨x, hx⟩ := h
  have hCone : IsCone (C : Set V) := isCone_coe_pointedCone C
  obtain ⟨hxC, hd, ho⟩ := Complementarity.isSolution_iff.mp
    ((Complementarity.isVariationalInequalitySolution_iff hCone C.zero_mem).mp hx)
  refine ⟨t • x, (Complementarity.isVariationalInequalitySolution_iff hCone C.zero_mem).mpr ?_⟩
  apply Complementarity.isSolution_iff.mpr
  have he : t • q + A (t • x) = t • (q + A x) := by rw [map_smul, smul_add]
  refine ⟨C.smul_mem ht hxC, ?_, ?_⟩
  · rw [he]
    exact (PointedCone.dual (innerₗ V) (C : Set V)).smul_mem ht hd
  · rw [he, real_inner_smul_left, real_inner_smul_right, ho, mul_zero, mul_zero]

variable [FiniteDimensional ℝ V]

/-- Under copositivity, closedness of the range and solidity of the kernel dual,
the range-domain inclusion chain is an equality precisely when the range is convex. -/
theorem range_equalities_iff_convex_of_isCopositiveOn (C : PointedCone ℝ V)
    (hC : IsClosed (C : Set V)) (A : V →ₗ[ℝ] V) (hA : A.IsCopositiveOn (C : Set V))
    (hRange : IsClosed (range (C : Set V) A))
    (hDual : (interior (D(kernel (C : Set V) A))).Nonempty) :
    (range (C : Set V) A = convexHull ℝ (range (C : Set V) A) ∧
      convexHull ℝ (range (C : Set V) A) = domain (C : Set V) A ∧
      domain (C : Set V) A = D (kernel (C : Set V) A) - A '' (C : Set V)) ↔
    Convex ℝ (range (C : Set V) A) := by
  constructor
  · rintro ⟨he, -, -⟩
    rw [he]
    exact convex_convexHull ℝ _
  · intro hconv
    have hCover := dual_kernel_subset_range_of_isClosed C hC A hA hRange hDual
    have hsub : D (kernel (C : Set V) A) - A '' (C : Set V) ⊆ range (C : Set V) A := by
      rintro _ ⟨p, hp, _, ⟨x, hx, rfl⟩, rfl⟩
      have hneg : -A x ∈ range (C : Set V) A := neg_image_subset_range ⟨x, hx, rfl⟩
      have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (-A x) ∈ range (C : Set V) A :=
        hconv (hCover hp) hneg (by norm_num) (by norm_num) (by norm_num)
      have h := smul_mem_range C hmid (show (0 : ℝ) ≤ 2 by norm_num)
      rwa [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        one_smul, one_smul, ← sub_eq_add_neg] at h
    have hRD := range_subset_domain (A := A) (C : ConvexCone ℝ V).convex hC
    have hDS := domain_subset_dual_kernel_sub_image (A := A) (K := (C : Set V))
    rw [hconv.convexHull_eq]
    exact ⟨rfl, subset_antisymm hRD (hDS.trans hsub), subset_antisymm hDS (hsub.trans hRD)⟩

/-- If a linear map is copositive plus on the recession cone of a polyhedron,
the domain is the dual of the homogeneous kernel minus the feasible image. -/
theorem domain_eq_dual_kernel_sub_image_of_isCopositivePlusOn (hK : Polyhedral K)
    (hA : A.IsCopositivePlusOn (recessionCone K)) :
    domain K A = D (kernel K A) - A '' K := by
  have := FiniteDimensional.completeSpace ℝ V
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [domain]
  let C := recessionPointedCone K
  let E := C.map (-A)
  have hC : PolyhedralCone (C : Set V) := hK.polyhedralCone_recessionCone hne
  have hE' : Polyhedral (E : Set V) := hC.polyhedral.image (-A)
  have hE := hE'.polyhedralCone_recessionCone ⟨0, E.zero_mem⟩
  rw [recessionCone_coe_pointedCone] at hE
  have hR := rayDirections_eq_recessionCone hK.convex hK.isClosed hne
  have hKer : kernel K A = (C : Set V) ∩ D (E : Set V) := by
    have hCcl : IsClosed (C : Set V) := hC.polyhedral.isClosed
    have hEqK : kernel K A = kernel (C : Set V) A := by
      simp only [kernel, hR, rayDirections_coe_pointedCone C hCcl]
      rfl
    rw [hEqK, kernel_eq_cpKernel C hCcl]
    obtain ⟨-, he, hs⟩ := cpKernel_characterization_of_isCopositiveOn C hA.1
    rw [hs.mpr hA.isCopositiveStarOn, he]
    rfl
  have hDE : PolyhedralCone (D (E : Set V)) := by
    have hp := (polyhedral_dual_of_polyhedralCone hE).polyhedralCone_recessionCone
      ⟨0, (PointedCone.dual (innerₗ V) (E : Set V)).zero_mem⟩
    rwa [recessionCone_coe_pointedCone] at hp
  let E' := PointedCone.dual (innerₗ V) (E : Set V)
  have hDouble : D (E' : Set V) = E := by
    have h := neg_polarCone_neg_polarCone_pointedCone (B := innerₗ V) E hE'.isClosed
    simpa only [E', flip_innerₗ, polarCone_eq_neg_dual, neg_neg] using h
  have hDual : D (kernel K A) = D (C : Set V) + (E : Set V) := by
    rw [hKer, dual_inter_eq_add_of_polyhedralCone C E' hC hDE, hDouble]
  apply subset_antisymm domain_subset_dual_kernel_sub_image
  change D (kernel K A) = D (C : Set V) + ((-A) '' (C : Set V)) at hDual
  rw [hDual]
  rintro q ⟨_, ⟨p, hp, d, ⟨v, hv, rfl⟩, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
  rw [domain, hR]
  refine ⟨p, hp, A (x + v), mem_image_of_mem _ (add_mem_of_mem_recessionCone hv hx), ?_⟩
  simp only [LinearMap.neg_apply, map_add]
  abel

end AffineVI
