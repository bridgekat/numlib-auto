/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Orientation
import Numlib.Analysis.Variational.Inequality.AffineUniqueSolvability
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.LinearAlgebra.Matrix.Block.ProjectionSaddle
import Numlib.Optimization.Constrained.StrongCoherentOrientation
import Numlib.Optimization.Constrained.DirectionalKKT

/-!
# Coherent orientation of a polyhedral normal map from signed KKT determinants
-/

open ConvexAnalysis Matrix Set
open scoped RealInnerProductSpace

namespace Constrained

variable {ι κ : Type*}
local notation "E" => EuclideanSpace ℝ κ

private theorem det_toEuclideanLin [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ) :
    A.toEuclideanLin.det = A.det := by
  rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

private theorem vecMul_injective_of_linearIndependent [Finite κ] (a : ι → E) (J : Finset ι)
    (ha : LinearIndependent ℝ (fun i : J => a i)) :
    Function.Injective (fun w : J → ℝ => w ᵥ* (fun (i : J) (j : κ) => a i j)) := by
  classical
  let := Fintype.ofFinite κ
  let G : Matrix J κ ℝ := fun i j => a i j
  have he (v : J → ℝ) : WithLp.toLp 2 (v ᵥ* G) = ∑ i : J, v i • a i := by
    simpa only [toEuclideanLin_toLp, transpose_transpose, mulVec_transpose] using
      toEuclideanLin_apply_eq_sum Gᵀ v
  intro x y h
  change x ᵥ* G = y ᵥ* G at h
  have hxy := congrArg (WithLp.toLp 2) h
  rw [he, he] at hxy
  have h0 : ∑ i : J, (x i - y i) • a i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hxy, sub_self]
  exact funext fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ha _ h0 i)

set_option maxHeartbeats 1500000 in
-- The proof constructs the finite projector pieces, using all active rows at each projected point.
/-- If the signed KKT determinants on all independent active blocks
containing the mandatory rows have a common nonzero sign, the normal map of
the polyhedral affine constraint system is coherently oriented. -/
theorem isCoherentlyOriented_normalMap_of_scoc
    [Finite ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A S : Finset ι) (hSA : S ⊆ A) (a : ι → E) (b : ι → ℝ) (B : Matrix κ κ ℝ)
    (hind : LinearIndependent ℝ (fun i : S => a i))
    {K : Set E} (hK : K = {z | (∀ i : S, ⟪z, a i⟫ + b i = 0) ∧
      ∀ i : ↥(A \ S), ⟪z, a i⟫ + b i ≤ 0})
    (hpoly : Polyhedral K) (hne : K.Nonempty)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hsign : ∀ J : Finset ι, S ⊆ J → J ⊆ A → LinearIndependent ℝ (fun i : J => a i) →
      0 < σ * (signedKKTMatrix (J := J) B a).det) :
    IsCoherentlyOriented (variationalInequalityNormalMap K B.toEuclideanLin) := by
  classical
  let := Fintype.ofFinite ι
  let T := A \ S
  let 𝒥 := {J : Finset ι // S ⊆ J ∧ J ⊆ A ∧ LinearIndependent ℝ (fun i : J => a i)}
  let G (J : Finset ι) : Matrix J κ ℝ := fun i j => a i j
  let W (J : Finset ι) := (G J)ᵀ * (G J * (G J)ᵀ)⁻¹
  let R (J : Finset ι) := W J * G J
  let c (J : Finset ι) : E := (W J).toEuclideanLin (WithLp.toLp 2 (fun i : J => -b i))
  have hG (J : Finset ι) (i : J) (p : E) : (G J).toEuclideanLin p i = ⟪p, a i⟫ := by
    change ((G J) *ᵥ p.ofLp) i = _
    simp [G, mulVec, dotProduct, PiLp.inner_apply]
  have hcover (z : E) : ∃ J : 𝒥, bestApprox K z = (1 - R J.1).toEuclideanLin z + c J.1 := by
    let p := bestApprox K z
    have hp : p ∈ K := bestApprox_mem hne hpoly.isClosed hpoly.convex z
    have hVI : IsVariationalInequalitySolution (fun y => y - z) 0 0
        {y | (∀ i : S, ⟪y, a i⟫ + b i = 0) ∧ ∀ i : T, ⟪y, a i⟫ + b i ≤ 0} p := by
      rw [← hK, isVariationalInequalitySolution_zero_zero_iff]
      refine ⟨hp, fun y hy => ?_⟩
      rw [← neg_sub z p, inner_neg_left, neg_nonneg]
      exact inner_sub_bestApprox_le_zero hne hpoly.isClosed hpoly.convex z y hy
    obtain ⟨μ, ell, he, hi, hstat⟩ := (isVariationalInequalitySolution_iff_exists_directionalKKT
      (fun y => y - z) (fun i : S => a i) (fun i : T => a i)
      (fun i : S => b i) (fun i : T => b i) p).mp hVI
    let I := {i ∈ (A : Set ι) | ⟪p, a i⟫ + b i = 0}
    have hSI : (S : Set ι) ⊆ I := fun i hi => ⟨hSA hi, he ⟨i, hi⟩⟩
    have hli : LinearIndepOn ℝ a (S : Set ι) := hind
    let e := hli.extend hSI
    let J := (Set.toFinite e).toFinset
    have hJe : (J : Set ι) = e := Set.Finite.coe_toFinset _
    have hSJ : S ⊆ J := by simpa only [← Finset.coe_subset, hJe] using hli.subset_extend hSI
    have hJI : (J : Set ι) ⊆ I := by rw [hJe]; exact hli.extend_subset hSI
    have hJA : J ⊆ A := fun i hi => (hJI hi).1
    have hJind : LinearIndependent ℝ (fun i : J => a i) := by
      change LinearIndepOn ℝ a (J : Set ι)
      rw [hJe]
      exact hli.linearIndepOn_extend hSI
    let V := (G J)ᵀ.toEuclideanLin
    have hV : V.range = Submodule.span ℝ (a '' (J : Set ι)) := by
      rw [range_toEuclideanLin_eq_span_col]
      congr 1
      ext v
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j, j.2, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, hj⟩, rfl⟩
    have hspan (i : ι) (h : i ∈ I) : a i ∈ V.range := by
      rw [hV, hJe]
      exact hli.image_subset_span_image_extend hSI ⟨i, h, rfl⟩
    have hnorm : z - p ∈ V.range := by
      rw [show z - p = (∑ i : S, μ i • a i) + ∑ i : T, ell i • a i by
        rw [← neg_sub p z]
        exact (eq_neg_of_add_eq_zero_right (by simpa only [← add_assoc] using hstat)).symm]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_)
        (Submodule.sum_mem _ fun i _ => ?_)
      · exact Submodule.smul_mem _ _ (hspan i (hSI i.2))
      · rcases mul_eq_zero.mp (hi i).2.2 with hh | hh
        · simp [hh]
        · exact Submodule.smul_mem _ _ (hspan i ⟨(Finset.mem_sdiff.mp i.2).1, hh⟩)
    have hgram : (G J * (G J)ᵀ).PosDef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        Matrix.PosDef.mul_conjTranspose_self (G J) (vecMul_injective_of_linearIndependent a J hJind)
    have hRG : R J * (G J)ᵀ = (G J)ᵀ := by
      have h := nonsing_inv_mul_cancel_right (G J * (G J)ᵀ) (G J)ᵀ
        ((Matrix.isUnit_iff_isUnit_det _).mp hgram.isUnit)
      simpa only [R, W, Matrix.mul_assoc] using h
    have hfix : (R J).toEuclideanLin (z - p) = z - p := by
      obtain ⟨w, hw⟩ := hnorm
      rw [← hw, show V = (G J)ᵀ.toEuclideanLin by rfl, ← toEuclideanLin_mul_apply, hRG]
    have hc : (R J).toEuclideanLin p = c J := by
      change (W J * G J).toEuclideanLin p = _
      rw [toEuclideanLin_mul_apply]
      congr 1
      ext i
      rw [hG]
      exact eq_neg_of_add_eq_zero_left ((hJI i.2).2)
    refine ⟨⟨J, hSJ, hJA, hJind⟩, ?_⟩
    rw [map_sub, Matrix.toEuclideanLin_one, LinearMap.sub_apply, LinearMap.id_apply, ← hc]
    rw [map_sub] at hfix
    change p = z - (R J).toEuclideanLin z + (R J).toEuclideanLin p
    calc
      p = z - (z - p) := by abel
      _ = z - ((R J).toEuclideanLin z - (R J).toEuclideanLin p) := by rw [hfix]
      _ = _ := by abel
  let L := B.toEuclideanLin.toContinuousLinearMap.toContinuousAffineMap
  let Id := (ContinuousLinearMap.id ℝ E).toContinuousAffineMap
  let P (J : 𝒥) := (1 - R J.1).toEuclideanLin.toContinuousLinearMap.toContinuousAffineMap +
    ContinuousAffineMap.const ℝ E (c J.1)
  let N (J : 𝒥) := L.comp (P J) + Id - P J
  have hN (J : 𝒥) : (N J).toAffineMap.linear.det = (B * (1 - R J.1) + R J.1).det := by
    rw [← det_toEuclideanLin]
    congr 1
    change (N J).contLinear.toLinearMap = _
    simp only [N, L, Id, P, ContinuousAffineMap.sub_contLinear,
      ContinuousAffineMap.add_contLinear, ContinuousAffineMap.comp_contLinear,
      ContinuousAffineMap.const_contLinear, add_zero]
    change B.toEuclideanLin.comp (1 - R J.1).toEuclideanLin + LinearMap.id -
      (1 - R J.1).toEuclideanLin = _
    rw [map_add, toEuclideanLin_mul, map_sub, Matrix.toEuclideanLin_one]
    abel
  have hs (J : 𝒥) : 0 < σ * (N J).toAffineMap.linear.det := by
    rw [hN]
    have hJ := hsign J.1 J.2.1 J.2.2.1 J.2.2.2
    have hdet := det_projectionSaddle B (G J.1)
      (vecMul_injective_of_linearIndependent a J.1 J.2.2.2)
    change (signedKKTMatrix (J := J.1) B a).det =
      (G J.1 * (G J.1)ᵀ).det * (B * (1 - R J.1) + R J.1).det at hdet
    rw [hdet, mul_left_comm] at hJ
    have hg : (G J.1 * (G J.1)ᵀ).PosDef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.PosDef.mul_conjTranspose_self
        (G J.1) (vecMul_injective_of_linearIndependent a J.1 J.2.2.2)
    exact pos_of_mul_pos_right hJ hg.det_pos.le
  let := Fintype.ofFinite 𝒥
  refine ⟨(AffineVI.isPiecewiseAffine_normalMap B.toEuclideanLin hpoly hne).1,
    Finset.univ.image N, fun z => ?_, ?_⟩
  · obtain ⟨J, hJ⟩ := hcover z
    refine ⟨N J, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    unfold variationalInequalityNormalMap
    rw [hJ]
    rfl
  · rcases hσ with rfl | rfl
    · left
      intro Q hQ
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hQ
      simpa only [one_mul] using hs J
    · right
      intro Q hQ
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hQ
      simpa only [neg_one_mul, neg_pos] using hs J

end Constrained
