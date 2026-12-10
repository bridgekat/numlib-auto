/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Inequality.Poincare
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareWeakMultiplication

/-!
# Elman, Silvester and Wathen, Chapter 7: Homogeneous square nodal reconstruction and density

This module accompanies Chapter 7 of [elman2014finite]. Reconstruction sums the physical hats at the
free vertices.
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" n "," h "]" => SobolevEuclidean 2 1 2 (poissonUniformSquareDomain n h)
local notation "Z[" n "," h "]" => SobolevEuclideanZero 2 1 2 (poissonUniformSquareDomain n h)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- Reconstruction sums the physical hats at the free vertices. -/
theorem squareQ1LineNodalMap_eq_sum {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) (x : Fin n × Fin n → ℝ) :
    squareQ1LineNodalMap M x = ∑ i, x i •
      (poissonQ1MassBasis M.mesh (M.interiorEmbedding i) : H[n,h]) := by
  classical
  simp only [squareQ1LineNodalMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact Module.Basis.coe_span_apply _ i

/-- Physical coefficient reconstruction in the homogeneous Dirichlet Sobolev space. -/
def squareQ1DirichletNodalMap {n : ℕ} {h : ℝ} {hh : 0 < h} (M : PoissonUniformSquareMesh n hh) :
    (Fin n × Fin n → ℝ) →ₗ[ℝ] Z[n,h] :=
  (squareQ1LineNodalMap M).codRestrict _ fun x => by
    rw [squareQ1LineNodalMap_eq_sum]
    exact Submodule.sum_mem _ fun i _ =>
      (SobolevEuclideanZero 2 1 2 (poissonUniformSquareDomain n h)).smul_mem
        (x i) (M.interiorNodalBasis_mem_zero i)

/-- The physical free nodal array is uniquely determined by its Sobolev function. -/
theorem squareQ1DirichletNodalMap_injective {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) : Function.Injective (squareQ1DirichletNodalMap M) := by
  classical
  let φ := poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding
  let L (x : Fin n × Fin n → ℝ) := ∑ i, x i • φ i
  intro x y he
  have he' : (L x : H[n,h]) = (L y : H[n,h]) := by
    have he'' := congrArg Subtype.val he
    change squareQ1LineNodalMap M x = squareQ1LineNodalMap M y at he''
    simpa only [L, squareQ1LineNodalMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, Submodule.coe_sum, Submodule.coe_smul] using he''
  have hl (x : Fin n × Fin n → ℝ) : φ.equivFun.symm x = L x :=
    Module.Basis.equivFun_symm_apply φ x
  have hL : L x = L y := Subtype.ext he'
  exact φ.equivFun.symm.injective ((hl x).trans (hL.trans (hl y).symm))

private theorem q1NodalInterpolation_value {D : Opens V} {E : Type*}
    (M : PoissonRectangleQ1Mesh D E) (g : V → ℝ) :
    (M.q1NodalInterpolation (fun v => g v.val)).val = M.q1Interp g := by
  classical
  change M.q1Interp (fun x => if x ∈ M.vertexSet then g x else 0) = M.q1Interp g
  apply M.q1Interp_congr_vertices
  intro x hx
  simp only [ite_eq_left hx]

/-- The physical interpolant of zero-boundary data is the reconstructed free
nodal array obtained by sampling that data at the interior vertices. -/
theorem squareQ1DirichletNodalMap_interpolate {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) (g : V → ℝ)
    (hg : Set.EqOn g 0 (frontier (poissonUniformSquareDomain n h : Set V))) :
    (squareQ1DirichletNodalMap M (fun i => g (M.interiorEmbedding i).val)).val =
      M.mesh.q1Interp g := by
  classical
  let φ := poissonQ1MassBasis M.mesh
  let iv := M.mesh.q1NodalInterpolation (fun v => g v.val)
  have hcoeff (i : M.mesh.Vertex) : φ.repr iv i = g i.val := by
    simp only [φ, poissonQ1MassBasis, Module.Basis.ofEquivFun_repr_apply, iv,
      LinearEquiv.symm_apply_apply]
  have hs : (∑ j : M.mesh.Vertex, g j.val • (φ j : H[n,h])) = M.mesh.q1Interp g := by
    have he := congrArg Subtype.val (φ.sum_repr iv)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, hcoeff, iv, q1NodalInterpolation_value]
      using he
  change squareQ1LineNodalMap M _ = _
  rw [squareQ1LineNodalMap_eq_sum, ← hs]
  let F (j : M.mesh.Vertex) := g j.val • (φ j : H[n,h])
  change (∑ i, F (M.interiorEmbedding i)) = ∑ j, F j
  rw [← Finset.sum_map (f := F) Finset.univ M.interiorEmbedding]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have houter : j.val ∈ frontier (poissonUniformSquareDomain n h : Set V) := by
    by_contra hn
    have hj' : j ∈ Set.range M.interiorEmbedding := by
      rw [M.range_interiorEmbedding]
      exact hn
    obtain ⟨i, rfl⟩ := hj'
    exact hj (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)
  change g j.val • (φ j : H[n,h]) = 0
  rw [hg houter, Pi.zero_apply, zero_smul]

set_option maxHeartbeats 1700000 in
-- Apply the physical interpolation bound to a smooth test function and then use Poincaré.
/-- The actual homogeneous square (Q_1) spaces approximate every
(H^1_0) function as the physical mesh width tends to zero. -/
theorem squareQ1DirichletNodalMap_eventually_approximate {Ω : Opens V}
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (n : ℕ → ℕ) (h : ℕ → ℝ) (hpos : ∀ j, 0 < h j)
    (hlim : Tendsto h atTop (𝓝 0))
    (D : ∀ j, poissonUniformSquareDomain (n j) (h j) = Ω)
    (M : ∀ j, PoissonUniformSquareMesh (n j) (hpos j))
    (u : SobolevEuclideanZero 2 1 2 Ω) {δ : ℝ} (hδ : 0 < δ) :
    let U (j : ℕ) : (Fin (n j) × Fin (n j) → ℝ) →ₗ[ℝ] SobolevEuclideanZero 2 1 2 Ω :=
      D j ▸ squareQ1DirichletNodalMap (M j)
    ∀ᶠ j in atTop, ∃ x, ‖u - U j x‖ < δ := by
  intro U
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let T := testFunctions ℝ B 1 2 Ω volume
  have hu : u.val ∈ closure (T : Set (SobolevEuclidean 2 1 2 Ω)) := u.property
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.1 hu (δ / 2) (half_pos hδ)
  have hvzero : v ∈ SobolevEuclideanZero 2 1 2 Ω := subset_closure hv
  obtain ⟨g, hg⟩ := mem_testFunctions.1 hv
  obtain ⟨w, _, hw⟩ := g.exists_mem_sobolevMultiIndex_testFunctions (b := B) (k := 2)
    (p := 2) (μ := volume)
  have hwv : poissonH2ToH1 w = v := ext_of_fn_ae_eq (hw.trans hg.symm)
  have hboundary : Set.EqOn (g : V → ℝ) 0 (frontier (Ω : Set V)) := by
    intro x hx
    change g x = 0
    by_contra hn
    exact (Ω.isOpen.frontier_eq ▸ hx).2 (g.tsupport_subset (subset_closure hn))
  obtain ⟨C, _, hI⟩ := poissonQ1Interpolation_gradNorm_le
  have hGrad (j : ℕ) :
      ∃ x, gradNorm (v - (U j x).val) ≤ C * 1 * h j * Real.sqrt (poissonHessianSq w) := by
    have hlocal (Z : Opens V) (hZ : poissonUniformSquareDomain (n j) (h j) = Z)
        (z : SobolevEuclidean 2 2 2 Z) (f : V → ℝ)
        (hf : fn z =ᵐ[volume.restrict (Z : Set V)] f)
        (hfc : ContinuousOn f (closure (Z : Set V)))
        (hf0 : Set.EqOn f 0 (frontier (Z : Set V))) :
        let L : (Fin (n j) × Fin (n j) → ℝ) →ₗ[ℝ] SobolevEuclideanZero 2 1 2 Z :=
          hZ ▸ squareQ1DirichletNodalMap (M j)
        ∃ x, gradNorm (poissonH2ToH1 z - (L x).val) ≤
          C * 1 * h j * Real.sqrt (poissonHessianSq z) := by
      subst Z
      dsimp only
      refine ⟨fun i => f ((M j).interiorEmbedding i).val, ?_⟩
      rw [squareQ1DirichletNodalMap_interpolate (M j) f hf0]
      refine hI (M j).mesh.toPoissonRectanglePartition z f hf hfc
        ((M j).mesh.q1Interp f) ((M j).mesh.fn_q1Interp_on_cell f)
        1 (h j) zero_le_one (hpos j).le (fun i => ?_) (fun i => ?_)
      · rw [(M j).cells_eq i]
        simp [PoissonRectangle.aspect, poissonUniformSquareCell, (hpos j).ne']
      · rw [(M j).cells_eq i]
        simp [PoissonRectangle.size, poissonUniformSquareCell]
    simpa only [hwv, U] using
      hlocal Ω (D j) w g hw g.contDiff.continuous.continuousOn hboundary
  obtain ⟨R, hR⟩ := hbounded.subset_ball (0 : V)
  let Q := max R 1
  have hQ : 0 ≤ Q := zero_le_one.trans (le_max_right R 1)
  have hball : (Ω : Set V) ⊆ Metric.ball 0 Q := hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  let P := Real.sqrt (1 + (2 * Q) ^ 2)
  have ht : Tendsto (fun j => P * (C * 1 * h j * Real.sqrt (poissonHessianSq w))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((hlim.const_mul (C * 1)).mul_const (Real.sqrt (poissonHessianSq w))).const_mul P
  filter_upwards [ht.eventually (Iio_mem_nhds (half_pos hδ))] with j hj
  obtain ⟨x, hx⟩ := hGrad j
  let v₀ : SobolevEuclideanZero 2 1 2 Ω := ⟨v, hvzero⟩
  have hP := SobolevEuclideanZero.norm_le_gradNorm (p := 2) ENNReal.ofNat_ne_top hQ hball
    (v₀ - U j x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow] at hP
  change ‖v - (U j x).val‖ ≤ P * gradNorm (v - (U j x).val) at hP
  refine ⟨x, ?_⟩
  change ‖u.val - (U j x).val‖ < δ
  have hclose : ‖u.val - v‖ < δ / 2 := by simpa only [dist_eq_norm] using huv
  have herror : ‖v - (U j x).val‖ < δ / 2 :=
    (hP.trans (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))).trans_lt hj
  exact (norm_sub_le_norm_sub_add_norm_sub u.val v (U j x).val).trans_lt (by linarith)

end
end ElmanSilvesterWathen.Chapter07
