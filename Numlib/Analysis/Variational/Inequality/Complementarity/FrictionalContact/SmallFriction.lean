/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Coercive
import Numlib.Analysis.Variational.Inequality.AffineCopositiveExistence
import Numlib.Analysis.Variational.Inequality.AffinePolyhedral
import Numlib.Analysis.Variational.Inequality.Complementarity.FrictionalContact.Reduction

/-!
# Solvability with small friction

The leading-block quadratic form of the reduced LCP stays coercive under
small friction. The remaining quadratic term is nonnegative on the orthant.
Consequently the first two blocks of every homogeneous solution vanish,
placing the contact offset in the dual of the homogeneous kernel.
-/

open Set ConvexAnalysis

namespace FrictionalContact

variable {ι : Type*} [Fintype ι]
local notation "X" => EuclideanSpace ℝ ι
local notation "Z" => ReducedState ι
local notation "Orthant" => Complementarity.nonnegOrthant (ι ⊕ (ι ⊕ ι))

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

private theorem reducedLinearMap_inner (N T : U →ₗ[ℝ] X) (R : U →ₗ[ℝ] U) (μ : ℝ)
    (x : Z) :
    inner ℝ (reducedLinearMap N T R μ x) x =
      inner ℝ (R (contactLoad N T μ x)) (N.adjoint (normalBlock x) - T.adjoint (slackBlock x)) +
        (2 * μ) * inner ℝ (slipBlock x) (normalBlock x) := by
  rw [real_inner_comm x (reducedLinearMap N T R μ x), reducedLinearMap_apply, inner_pack]
  rw [inner_add_right, inner_neg_right, inner_sub_right (slipBlock x),
    real_inner_smul_right, inner_sub_right, N.adjoint_inner_right, T.adjoint_inner_right,
    real_inner_comm (N (R (contactLoad N T μ x))) (normalBlock x),
    real_inner_comm (T (R (contactLoad N T μ x))) (slackBlock x),
    real_inner_comm (slipBlock x) (slackBlock x)]
  ring

private theorem inner_blocks_nonneg {x : Z} (hx : x ∈ Orthant) :
    0 ≤ inner ℝ (slipBlock x) (normalBlock x) := by
  obtain ⟨hp, _, hl⟩ := mem_nonnegOrthant_iff.mp hx
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hl i)

/-- With independent contact columns and coercive inverse stiffness, small
nonnegative friction gives a copositive reduced LCP. The first two blocks of
each homogeneous solution vanish. -/
theorem exists_small_friction (N T : U →ₗ[ℝ] X) (R : U →ₗ[ℝ] U)
    (hR : R.IsCoercive) (hRank : fullRowRank N T) :
    ∃ μMax > (0 : ℝ), ∀ μ ∈ Icc (0 : ℝ) μMax,
      (reducedLinearMap N T R μ).IsCopositiveOn Orthant ∧
        ∀ x : Z, Complementarity.IsNonlinearSolution (reducedLinearMap N T R μ) x →
          normalBlock x = 0 ∧ slackBlock x = 0 := by
  obtain ⟨c, hc, hcoer⟩ := hR
  let P : X × X →ₗ[ℝ] U :=
    N.adjoint.comp (LinearMap.fst ℝ X X) - T.adjoint.comp (LinearMap.snd ℝ X X)
  have hP (p v : X) : P (p, v) = N.adjoint p - T.adjoint v := rfl
  have hPinj : Function.Injective P := by
    intro x y h
    change N.adjoint x.1 - T.adjoint x.2 = N.adjoint y.1 - T.adjoint y.2 at h
    have he : (x.1, -x.2) = (y.1, -y.2) := hRank (by
      simpa only [map_neg, ← sub_eq_add_neg] using h)
    have hfst := congrArg (fun z : X × X => z.1) he
    have hsnd := congrArg (fun z : X × X => z.2) he
    exact Prod.ext hfst (neg_inj.mp hsnd)
  obtain ⟨k, _, hk⟩ := P.injective_iff_antilipschitz.mp hPinj
  have hpnorm (p v : X) : ‖p‖ ≤ (k : ℝ) * ‖N.adjoint p - T.adjoint v‖ := by
    have h := hk.le_mul_dist (p, v) 0
    rw [dist_zero_right, map_zero, dist_zero_right, hP] at h
    exact (norm_fst_le (p, v)).trans h
  let B := (R.comp T.adjoint).toContinuousLinearMap
  let b := ‖B‖ * (k : ℝ)
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) k.2
  let μMax := c / (2 * (1 + b))
  have hden : 0 < 2 * (1 + b) := by positivity
  refine ⟨μMax, div_pos hc hden, fun μ hμ => ?_⟩
  have hμmul : μ * (2 * (1 + b)) ≤ c := (le_div_iff₀ hden).mp hμ.2
  have hμb : μ * b ≤ c / 2 := by nlinarith only [hμmul, hμ.1]
  have hLower (x : Z) :
      let z := N.adjoint (normalBlock x) - T.adjoint (slackBlock x)
      (c / 2) * ‖z‖ ^ 2 ≤ inner ℝ (R (contactLoad N T μ x)) z := by
    let p := normalBlock x
    let v := slackBlock x
    let z := N.adjoint p - T.adjoint v
    have hload : contactLoad N T μ x = z + μ • T.adjoint p := by
      rw [contactLoad_apply]
      change N.adjoint p + μ • T.adjoint p - T.adjoint v = _
      dsimp only [z]
      abel
    have hnorm : ‖R (T.adjoint p)‖ ≤ b * ‖z‖ := by
      change ‖B p‖ ≤ _
      exact ((B.le_opNorm p).trans
        (mul_le_mul_of_nonneg_left (hpnorm p v) (norm_nonneg B))).trans_eq
          (mul_assoc ‖B‖ (k : ℝ) ‖z‖).symm
    have habs : |inner ℝ (R (T.adjoint p)) z| ≤ b * ‖z‖ ^ 2 := by
      calc
        |inner ℝ (R (T.adjoint p)) z| ≤ ‖R (T.adjoint p)‖ * ‖z‖ := abs_real_inner_le_norm _ _
        _ ≤ (b * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ = b * ‖z‖ ^ 2 := by ring
    have hpair := mul_le_mul_of_nonneg_left (neg_le_of_abs_le habs) hμ.1
    have hbound := mul_le_mul_of_nonneg_right hμb (sq_nonneg ‖z‖)
    have hmain := hcoer z
    change c * ‖z‖ ^ 2 ≤ inner ℝ (R z) z at hmain
    change (c / 2) * ‖z‖ ^ 2 ≤ inner ℝ (R (contactLoad N T μ x)) z
    rw [hload, map_add, map_smul, inner_add_left, real_inner_smul_left]
    nlinarith only [hpair, hbound, hmain]
  have hquad (x : Z) (hx : x ∈ Orthant) :
      (c / 2) * ‖N.adjoint (normalBlock x) - T.adjoint (slackBlock x)‖ ^ 2 ≤
        inner ℝ (reducedLinearMap N T R μ x) x := by
    rw [reducedLinearMap_inner]
    have hs := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hμ.1)
      (inner_blocks_nonneg hx)
    exact (hLower x).trans (le_add_of_nonneg_right hs)
  refine ⟨fun x hx => (mul_nonneg (by positivity) (sq_nonneg _)).trans (hquad x hx), ?_⟩
  intro x hx
  have hz : inner ℝ (reducedLinearMap N T R μ x) x = 0 :=
    (real_inner_comm x _).trans hx.2
  have hpz : P (normalBlock x, slackBlock x) = 0 := by
    rw [hP]
    by_contra hne
    have hpos := mul_pos (by positivity : 0 < c / 2)
      (sq_pos_of_pos (norm_pos_iff.mpr hne))
    exact (hpos.trans_le (hquad x hx.1.1)).ne' hz
  have hpair : (normalBlock x, slackBlock x) = 0 := hPinj (hpz.trans P.map_zero.symm)
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

private def orthantCone (κ : Type*) [Fintype κ] : PointedCone ℝ (EuclideanSpace ℝ κ) where
  carrier := Complementarity.nonnegOrthant κ
  zero_mem' := fun i => by simp
  add_mem' := by
    intro x y hx hy i
    change 0 ≤ (x + y) i
    rw [PiLp.add_apply]
    exact add_nonneg (hx i) (hy i)
  smul_mem' := by
    intro c x hx i
    change 0 ≤ ((c : ℝ) • x) i
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg c.2 (hx i)

private theorem orthant_polyhedral (κ : Type*) [Fintype κ] :
    Polyhedral (Complementarity.nonnegOrthant κ) := by
  let r (i : κ) : EuclideanSpace ℝ κ →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : κ => ℝ) i
  have he : Complementarity.nonnegOrthant κ = ⋂ i, {x | (-r i) x ≤ 0} := by
    ext x
    simp only [Complementarity.mem_nonnegOrthant_iff, mem_iInter, mem_ofPred_eq,
      LinearMap.neg_apply, neg_nonpos, r, PiLp.projₗ_apply]
  rw [he]
  exact polyhedral_iInter fun i => polyhedral_halfSpace (-r i) 0

private theorem orthant_interior_nonempty (κ : Type*) [Fintype κ] :
    (interior (Complementarity.nonnegOrthant κ)).Nonempty := by
  let O := ⋂ i : κ, {x : EuclideanSpace ℝ κ | 0 < x i}
  have hO : IsOpen O :=
    isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  have hsub : O ⊆ Complementarity.nonnegOrthant κ :=
    fun x hx i => (show 0 < x i from mem_iInter.mp hx i).le
  refine ⟨WithLp.toLp 2 (fun _ : κ => (1 : ℝ)), interior_mono hsub ?_⟩
  rw [hO.interior_eq]
  exact mem_iInter.mpr fun i => show (0 : ℝ) < 1 from zero_lt_one

/-- For a copositive reduced contact map, vanishing of the first two blocks
in every homogeneous solution implies solvability for the contact offset. -/
theorem exists_reduced_solution_of_kernel_zero_blocks (N T : U →ₗ[ℝ] X) (R : U →ₗ[ℝ] U)
    (μ : ℝ) (hcop : (reducedLinearMap N T R μ).IsCopositiveOn Orthant)
    (hzero : ∀ x : Z, Complementarity.IsNonlinearSolution (reducedLinearMap N T R μ) x →
      normalBlock x = 0 ∧ slackBlock x = 0) (f : U) (g : X) (uRef : U) :
    ∃ x : Z, Complementarity.IsNonlinearSolution
      (fun y => reducedOffset N T R f g uRef + reducedLinearMap N T R μ y) x := by
  let K := orthantCone (ι ⊕ (ι ⊕ ι))
  let A := reducedLinearMap N T R μ
  let q := reducedOffset N T R f g uRef
  have hK : Polyhedral (K : Set Z) := orthant_polyhedral _
  have hkernel : AffineVI.kernel (K : Set Z) A ⊆ (K : Set Z) := by
    rw [AffineVI.kernel_eq_cpKernel K hK.isClosed]
    intro x hx
    exact (show Complementarity.IsSolution (K : Set Z) A x from hx).1.1
  have hKd : (PointedCone.dual (innerₗ Z) (K : Set Z) : Set Z) = K :=
    Complementarity.dual_nonnegOrthant
  have hint : (interior (PointedCone.dual (innerₗ Z) (AffineVI.kernel (K : Set Z) A) :
      Set Z)).Nonempty := by
    have hsub : (K : Set Z) ⊆ PointedCone.dual (innerₗ Z) (AffineVI.kernel (K : Set Z) A) := by
      intro x hx
      have hxD : x ∈ PointedCone.dual (innerₗ Z) (K : Set Z) := by
        change x ∈ (PointedCone.dual (innerₗ Z) (K : Set Z) : Set Z)
        rwa [hKd]
      exact PointedCone.dual_anti hkernel hxD
    exact (orthant_interior_nonempty _).mono (interior_mono hsub)
  have hdual : q ∈ PointedCone.dual (innerₗ Z) (AffineVI.kernel (K : Set Z) A) := by
    rw [PointedCone.mem_dual]
    intro x hx
    rw [AffineVI.kernel_eq_cpKernel K hK.isClosed] at hx
    obtain ⟨hp, hv⟩ := hzero x (show Complementarity.IsNonlinearSolution A x from hx)
    simp only [innerₗ_apply_apply, q, reducedOffset, inner_pack, hp, hv,
      inner_zero_left, inner_zero_right, add_zero, le_refl]
  have hrange := AffineVI.dual_kernel_subset_range_of_isClosed K hK.isClosed A hcop
    (AffineVI.piecewisePolyhedral_range hK A).isClosed hint hdual
  obtain ⟨x, hx⟩ := hrange
  exact ⟨x, (Complementarity.isVariationalInequalitySolution_iff
    (isCone_coe_pointedCone K) K.zero_mem).mp hx⟩

end FrictionalContact
