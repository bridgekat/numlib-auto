/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.FiniteElement.NodalMass
import Numlib.FiniteElement.SpatialNodalMass
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralNodalSpaces

/-!
# Mass matrices for conforming tetrahedral elements

The local affine mass estimates assemble into the cubic coefficient bounds
of (1.117) on quasi-uniform tetrahedral families. The matrices are the
volume Gram matrices of the homogeneous conforming nodal bases.
-/

namespace ElmanSilvesterWathen.Chapter01.PoissonTetrahedralMesh

open Approximation EuclideanSpace MvPolynomial SobolevMultiIndex
open MeasureTheory Set TopologicalSpace Matrix
open scoped ContDiff ENNReal InnerProductSpace Matrix

noncomputable section

universe u

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Kref" => EuclideanSpace.referenceTetrahedron

private theorem referenceTetraVolume_pos : 0 < (volume (Kref : Set V)).toReal := by
  have hb := toReal_volume_ge_of_closedBall_subset isBounded_referenceTetrahedron
    (show 0 ≤ (1 / 16 : ℝ) by norm_num) closedBall_subset_referenceTetrahedron
  exact (by positivity : 0 < (4 * Real.pi / 3) * (1 / 16 : ℝ) ^ 3).trans_le hb

private theorem tetraNodalFamily_volume_bounds {I : Type u} [Fintype I]
    (node : I → Fin 3 → ℝ) (shape : I → MvPolynomial (Fin 3) ℝ)
    (hN : IsNodalBasis node (fun i x => eval x (shape i)))
    (hnode : ∀ i, node i ∈ SimplexLagrange.referenceSimplex 3) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (T : V ≃L[ℝ] V) (b : V) (a : I → ℝ),
      let K := poissonAffineTetrahedron T b
      c * (volume (K : Set V)).toReal * (∑ i, a i ^ 2) ≤
        (∫ x in (K : Set V), (∑ i, a i * eval (fun j => T.symm (x - b) j) (shape i)) ^ 2) ∧
      (∫ x in (K : Set V), (∑ i, a i * eval (fun j => T.symm (x - b) j) (shape i)) ^ 2) ≤
        C * (volume (K : Set V)).toReal * ∑ i, a i ^ 2 := by
  let y (i : I) : V := WithLp.toLp 2 (node i)
  let φ (i : I) (x : V) := eval (fun j => x j) (shape i)
  have hNy : IsNodalBasis y φ := hN.comp (F := WithLp.toLp 2) (G := WithLp.ofLp)
    (fun z => WithLp.ofLp_toLp 2 z)
  let L := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  have hc (i : I) : ContDiff ℝ ∞ (φ i) := (MvPolynomial.contDiff_eval _).comp L.contDiff
  obtain ⟨c, C, hc', hC, hh⟩ := FiniteElement.affineNodalMass_bounds y φ hNy
    (fun i => poissonTetrahedronReferencePoint_mem_closure (hnode i)) (fun i => (hc i).continuous)
    (fun i => by
      have h : ContDiff ℝ 1 (φ i) := (hc i).of_le (by simp)
      exact (h.memSobolev_of_isBounded isBounded_referenceTetrahedron 2).memLp)
    referenceTetraVolume_pos
  exact ⟨c, C, hc', hC, fun T b a =>
    hh T b (poissonAffineTetrahedron T b) (poissonAffineTetrahedron_image T b) a⟩

private theorem tetraGlobalNodalMassBounds {J : Type*} [Fintype J]
    (node : J → Fin 3 → ℝ) (shape : J → MvPolynomial (Fin 3) ℝ)
    (hN : IsNodalBasis node (fun i x => eval x (shape i)))
    (hnode : ∀ i, node i ∈ SimplexLagrange.referenceSimplex 3)
    (hc : ∀ {Ω : Opens V} {I : Type u} (M : PoissonTetrahedralMesh Ω I) v,
      M.partition.Compatible (fun i =>
        poissonTetrahedronNodalInterpolate node shape (M.linear i) (M.origin i) v))
    (hm : ∀ {Ω : Opens V} {I : Type u} (M : PoissonTetrahedralMesh Ω I) [Finite I]
      (v : V → ℝ),
      MemSobolev (M.partition.glue (fun i =>
        poissonTetrahedronNodalInterpolate node shape (M.linear i) (M.origin i) v)) 1 2 Ω volume)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type u}
      (M : PoissonTetrahedralMesh Ω I) [Fintype I]
      [Fintype (M.freeNodes node)] (h : ℝ), 0 < h →
      ∀ (s : I → V) (ρ : I → ℝ), (∀ i, θ * h ≤ ρ i) →
        (∀ i, Metric.closedBall (s i) (ρ i / 2) ⊆ M.partition.cell i) →
        (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
        ∀ a : M.freeNodes node → ℝ,
        let g := M.partition.glue (fun i => poissonTetrahedronNodalInterpolate node shape
          (M.linear i) (M.origin i) (tetraNodalDataL (M.freeNodes node) a))
        c * h ^ 3 * (∑ i, a i ^ 2) ≤ (∫ x in (Ω : Set V), g x ^ 2) ∧
          (∫ x in (Ω : Set V), g x ^ 2) ≤ C * h ^ 3 * ∑ i, a i ^ 2 := by
  obtain ⟨c, C, hc₀, hC₀, hMass⟩ := tetraNodalFamily_volume_bounds node shape hN hnode
  let η := (4 * Real.pi / 3) * (θ / 2) ^ 3
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨c * η, C * (4 * Real.pi / 3), mul_pos hc₀ hη, by positivity, ?_⟩
  intro Ω I M _ _ h hh s ρ hρ hball hdiam a g
  let S := M.freeNodes node
  let coeff := tetraNodalDataL S a
  let P (i : I) (j : J) : V := M.linear i (WithLp.toLp 2 (node j)) + M.origin i
  let gᵢ (i : I) := poissonTetrahedronNodalInterpolate node shape (M.linear i) (M.origin i) coeff
  have hC : M.partition.Compatible gᵢ := hc M coeff
  have hG : MemSobolev g 1 2 Ω volume := hm M coeff
  have hg : Integrable (fun x => g x ^ 2) (volume.restrict (Ω : Set V)) := by
    have hEq : (fun x => g x ^ 2) = g * g := by funext x; simp [pow_two]
    rw [hEq]
    exact hG.memLp.integrable_mul hG.memLp
  have hp (i : I) (j : J) : P i j ∈ closure (M.partition.cell i : Set V) := by
    apply (mem_poissonAffineTetrahedron_closure (M.linear i) (M.origin i) _).2
    dsimp only [P]
    rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
    exact poissonTetrahedronReferencePoint_mem_closure (hnode j)
  have hpI (i : I) : Function.Injective (P i) := by
    intro j k hjk
    have he : node j = node k :=
      WithLp.toLp_injective _ ((M.linear i).injective (add_right_cancel hjk))
    by_contra hne
    have h1 := hN.eval_self j
    have h0 := hN.eval_of_ne j k hne
    rw [← he] at h0
    exact one_ne_zero (h1.symm.trans h0)
  have hVol (i : I) : η * h ^ 3 ≤ (volume (M.partition.cell i : Set V)).toReal := by
    have hpos : 0 < ρ i := (mul_pos hθ hh).trans_le (hρ i)
    have hCell := toReal_volume_ge_of_closedBall_subset
      (M.bounded.subset (SetLike.coe_subset_coe.2 (M.cell_le i)))
      (div_nonneg hpos.le (by norm_num)) (hball i)
    calc
      _ = (4 * Real.pi / 3) * (θ * h / 2) ^ 3 := by dsimp [η]; ring
      _ ≤ (4 * Real.pi / 3) * (ρ i / 2) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (hρ i) (by norm_num)) _) (by positivity)
      _ ≤ _ := hCell
  have hRep (i : I) :
      (∫ x in (M.partition.cell i : Set V), g x ^ 2) =
        ∫ x in (M.partition.cell i : Set V),
          (∑ j, coeff (P i j) *
            eval (fun k => (M.linear i).symm (x - M.origin i) k) (shape j)) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx
    change M.partition.glue gᵢ x ^ 2 = _
    rw [M.partition.glue_eqOn hC i (subset_closure hx)]
    simp only [gᵢ, P, poissonTetrahedronNodalInterpolate, nodalInterp_apply,
      smul_eq_mul, mul_comm]
  refine M.partition.spatialNodalMass_bounds_of_local P hpI hp
    (fun x => ?_) hh.le hc₀.le hC₀ hdiam hVol a coeff g
    (tetraNodalDataL_at S a) (tetraNodalDataL_eqOn_zero disjoint_compl_right a) hg ?_ ?_
  · obtain ⟨⟨i, j⟩, he⟩ := x.property.1
    exact ⟨i, j, he⟩
  · intro i
    rw [hRep i]
    exact (hMass (M.linear i) (M.origin i) (fun j => coeff (P i j))).1
  · intro i
    rw [hRep i]
    exact (hMass (M.linear i) (M.origin i) (fun j => coeff (P i j))).2


variable {Ω : Opens V} {I : Type u} (M : PoissonTetrahedralMesh Ω I)

local notation "H" => SobolevEuclidean 3 1 2 Ω
local notation "H₀" => SobolevEuclideanZero 3 1 2 Ω
local notation "N₁" => M.freeNodes SimplexLagrange.p1Node
local notation "N₂" => M.freeNodes SimplexLagrange.p2Node

private def embedZeroBasis {N : Type*} {S : Submodule ℝ H₀} (B : Module.Basis N ℝ S) :
    Module.Basis N ℝ (S.map (H₀).subtype) :=
  B.map (Submodule.equivMapOfInjective (H₀).subtype Subtype.val_injective S)

/-- The volume Gram matrix of the conforming linear tetrahedral basis. -/
def p1MassMatrix [Finite I] : Matrix N₁ N₁ ℝ :=
  poissonMassMatrix (embedZeroBasis M.p1NodalBasis)

/-- The volume Gram matrix of the conforming quadratic tetrahedral basis. -/
def p2MassMatrix [Finite I] : Matrix N₂ N₂ ℝ :=
  poissonMassMatrix (embedZeroBasis M.p2NodalBasis)

private theorem nodalMassQuadratic {N : Type*} [Fintype N] [DecidableEq N]
    {S : Submodule ℝ H₀} (B : Module.Basis N ℝ S) (F : (N → ℝ) →ₗ[ℝ] H₀)
    (hb : ∀ i, (B i).val = F (Pi.single i 1)) (a : N → ℝ) (g : V → ℝ)
    (hg : fn (F a).val =ᵐ[volume.restrict (Ω : Set V)] g) :
    a ⬝ᵥ (poissonMassMatrix (embedZeroBasis B) *ᵥ a) = ∫ x in (Ω : Set V), g x ^ 2 := by
  have he : (∑ i, a i • (embedZeroBasis B i : H)) = (F a).val := by
    have ha : (∑ i, a i • Pi.single i (1 : ℝ)) = a := by
      simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℝ N).sum_repr a
    let L := (H₀).subtype.comp F
    calc
      _ = ∑ i, a i • L (Pi.single i 1) := by
        apply Finset.sum_congr rfl
        intro i _
        change a i • (B i).val.val = a i • (F (Pi.single i 1)).val
        rw [hb]
      _ = L a := by simp only [← map_smul, ← map_sum, ha]
      _ = _ := rfl
  rw [poissonMassMatrix_quadratic, he, ← real_inner_self_eq_norm_sq, poissonL2_inner]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  change fn (F a).val x * fn (F a).val x = _
  rw [hx, pow_two]

/-- The linear mass quadratic form integrates the squared homogeneous nodal expansion. -/
theorem p1MassMatrix_quadratic [Finite I] [Fintype N₁] (a : N₁ → ℝ) :
    a ⬝ᵥ (M.p1MassMatrix *ᵥ a) =
      ∫ x in (Ω : Set V), (M.p1Interpolate (tetraNodalDataL N₁ a) x) ^ 2 := by
  classical
  exact nodalMassQuadratic M.p1NodalBasis M.p1FreeExpansion M.p1NodalBasis_apply
    a _ (M.p1FreeExpansion_ae_eq a)

/-- The $P_2$ mass quadratic form integrates the squared homogeneous nodal expansion. -/
theorem p2MassMatrix_quadratic [Finite I] [Fintype N₂] (a : N₂ → ℝ) :
    a ⬝ᵥ (M.p2MassMatrix *ᵥ a) =
      ∫ x in (Ω : Set V), (M.p2Interpolate (tetraNodalDataL N₂ a) x) ^ 2 := by
  classical
  exact nodalMassQuadratic M.p2NodalBasis M.p2FreeExpansion M.p2NodalBasis_apply
    a _ (M.p2FreeExpansion_ae_eq a)

/-- Equation (1.117) for homogeneous tetrahedral $P_1$ elements. The fixed
inscribed diameter fraction $\theta$ determines uniform constants for the family. -/
theorem quasiUniformMassBounds_tetrahedralP1 {θ : ℝ} (hθ : 0 < θ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Opens V} {I : Type u}
      (M : PoissonTetrahedralMesh Ω I) [Fintype I]
      [Fintype (M.freeNodes SimplexLagrange.p1Node)] (h : ℝ), 0 < h →
      ∀ (s : I → V) (ρ : I → ℝ), (∀ i, θ * h ≤ ρ i) →
        (∀ i, Metric.closedBall (s i) (ρ i / 2) ⊆ M.partition.cell i) →
        (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
        ∀ a : M.freeNodes SimplexLagrange.p1Node → ℝ,
          c * h ^ 3 * (a ⬝ᵥ a) ≤ a ⬝ᵥ (M.p1MassMatrix *ᵥ a) ∧
            a ⬝ᵥ (M.p1MassMatrix *ᵥ a) ≤ C * h ^ 3 * (a ⬝ᵥ a) := by
  obtain ⟨c, C, hc, _, hM⟩ := tetraGlobalNodalMassBounds
    SimplexLagrange.p1Node SimplexLagrange.bary (SimplexLagrange.p1_isNodal 3)
    SimplexLagrange.p1Node_mem (fun M v => M.p1_compatible v)
    (fun M _ v => M.p1Interpolate_memSobolev v 2) hθ
  refine ⟨c, max C 1, hc, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro Ω I M _ _ h hh s ρ hρ hb hd a
  rw [M.p1MassMatrix_quadratic]
  obtain ⟨hlow, hupp⟩ := hM M h hh s ρ hρ hb hd a
  have hu := hupp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hh.le 3))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simpa only [p1Interpolate, poissonTetrahedronP1Interpolate, pow_two, dotProduct]
    using And.intro hlow hu

/-- Equation (1.117) for homogeneous tetrahedral $P_2$ elements. The fixed
inscribed diameter fraction $\theta$ determines uniform constants for the family. -/
theorem quasiUniformMassBounds_tetrahedralP2 {θ : ℝ} (hθ : 0 < θ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Opens V} {I : Type u}
      (M : PoissonTetrahedralMesh Ω I) [Fintype I]
      [Fintype (M.freeNodes SimplexLagrange.p2Node)] (h : ℝ), 0 < h →
      ∀ (s : I → V) (ρ : I → ℝ), (∀ i, θ * h ≤ ρ i) →
        (∀ i, Metric.closedBall (s i) (ρ i / 2) ⊆ M.partition.cell i) →
        (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
        ∀ a : M.freeNodes SimplexLagrange.p2Node → ℝ,
          c * h ^ 3 * (a ⬝ᵥ a) ≤ a ⬝ᵥ (M.p2MassMatrix *ᵥ a) ∧
            a ⬝ᵥ (M.p2MassMatrix *ᵥ a) ≤ C * h ^ 3 * (a ⬝ᵥ a) := by
  obtain ⟨c, C, hc, _, hM⟩ := tetraGlobalNodalMassBounds
    SimplexLagrange.p2Node SimplexLagrange.p2Shape (SimplexLagrange.p2_isNodal 3)
    SimplexLagrange.p2Node_mem (fun M v => M.p2_compatible v)
    (fun M _ v => M.p2Interpolate_memSobolev v 2) hθ
  refine ⟨c, max C 1, hc, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro Ω I M _ _ h hh s ρ hρ hb hd a
  rw [M.p2MassMatrix_quadratic]
  obtain ⟨hlow, hupp⟩ := hM M h hh s ρ hρ hb hd a
  have hu := hupp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hh.le 3))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simpa only [p2Interpolate, poissonTetrahedronP2Interpolate, pow_two, dotProduct]
    using And.intro hlow hu

end
end ElmanSilvesterWathen.Chapter01.PoissonTetrahedralMesh
