/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Module.NormEquivalence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularRedMacroelement

/-!
# Reference-cell energy estimate for red resampling

The corrected midpoint data define a linear map into the three affine
coefficients of each red child. The map preserves constants, so a norm
comparison on the quadratic data with one anchored value controls its
gradient by the quadratic gradient.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Approximation.SimplexLagrange Chapter01 EuclideanSpace
open MeasureTheory MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H" => SobolevEuclidean 2 1 2 referenceTriangle
local notation "N" => Fin (Fintype.card (P2Index 2))
local notation "Data" => N → ℝ
local notation "μ" => volume.restrict (referenceTriangle : Set V)

/-- The quadratic nodal interpolant on the reference triangle. -/
def stokesRedReferenceQuadratic (a : Data) (x : V) : ℝ :=
  ∑ j, quadraticTriangleShape j x * a j

private def quadPolynomial (a : Data) : MvPolynomial (Fin 2) ℝ :=
  ∑ j, a j • p2Shape ((Fintype.equivFin (P2Index 2)).symm j)

private theorem quadPolynomial_eval (a : Data) (x : V) :
    eval (fun j => x j) (quadPolynomial a) = stokesRedReferenceQuadratic a x := by
  simp only [quadPolynomial, stokesRedReferenceQuadratic, map_sum, smul_eval,
    mul_comm, quadraticTriangleShape]
  rfl

private def affPolynomial (a : Fin 3 → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ j, a j • bary j

/-- The affine nodal interpolant on the reference triangle. -/
def stokesRedReferenceAffine (a : Fin 3 → ℝ) (x : V) : ℝ :=
  ∑ j, baryCoord j x * a j

private theorem eval_bary_ref (j : Fin 3) (x : V) :
    eval (fun l => x l) (bary j) = baryCoord j x := by
  fin_cases j
  · change eval (fun l => x l) (1 - ∑ l : Fin 2, X l) = 1 - x 0 - x 1
    simp [Fin.sum_univ_two]
    ring
  · exact eval_X _
  · exact eval_X _

private theorem affPolynomial_eval (a : Fin 3 → ℝ) (x : V) :
    eval (fun j => x j) (affPolynomial a) = stokesRedReferenceAffine a x := by
  simp only [affPolynomial, stokesRedReferenceAffine, map_sum, smul_eval,
    eval_bary_ref, mul_comm]

private def polynomialH1 : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] H where
  toFun := SobolevEuclidean.ofPolynomial isBounded_referenceTriangle
  map_add' := SobolevEuclidean.ofPolynomial_add isBounded_referenceTriangle
  map_smul' := SobolevEuclidean.ofPolynomial_smul isBounded_referenceTriangle

private def polynomialData {J : Type*} [Fintype J] (p : J → MvPolynomial (Fin 2) ℝ) :
    (J → ℝ) →ₗ[ℝ] MvPolynomial (Fin 2) ℝ :=
  ∑ j, (LinearMap.proj j).smulRight (p j)

/-- The Sobolev realization of the reference quadratic interpolation. -/
def stokesRedReferenceQuadraticH1 : Data →ₗ[ℝ] H :=
  polynomialH1.comp (polynomialData (fun j => p2Shape ((Fintype.equivFin (P2Index 2)).symm j)))

/-- The Sobolev realization of the reference affine interpolation. -/
def stokesRedReferenceAffineH1 : (Fin 3 → ℝ) →ₗ[ℝ] H :=
  polynomialH1.comp (polynomialData bary)

private theorem polynomialData_apply {J : Type*} [Fintype J]
    (p : J → MvPolynomial (Fin 2) ℝ) (a : J → ℝ) :
    polynomialData p a = ∑ j, a j • p j := by
  simp only [polynomialData, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]

/-- The quadratic Sobolev element has the nodal polynomial as representative. -/
theorem stokesRedReferenceQuadraticH1_ae (a : Data) :
    fn (stokesRedReferenceQuadraticH1 a) =ᵐ[μ] stokesRedReferenceQuadratic a := by
  change fn (polynomialH1 (polynomialData _ a)) =ᵐ[μ] _
  rw [polynomialData_apply]
  exact (SobolevEuclidean.fn_ofPolynomial isBounded_referenceTriangle (quadPolynomial a)).mono
    fun x h => h.trans (quadPolynomial_eval a x)

/-- The affine Sobolev element has the nodal polynomial as representative. -/
theorem stokesRedReferenceAffineH1_ae (a : Fin 3 → ℝ) :
    fn (stokesRedReferenceAffineH1 a) =ᵐ[μ] stokesRedReferenceAffine a := by
  change fn (polynomialH1 (polynomialData _ a)) =ᵐ[μ] _
  rw [polynomialData_apply]
  exact (SobolevEuclidean.fn_ofPolynomial isBounded_referenceTriangle (affPolynomial a)).mono
    fun x h => h.trans (affPolynomial_eval a x)

private def quadValue (x : V) : Data →ₗ[ℝ] ℝ :=
  ∑ j, (quadraticTriangleShape j x) • LinearMap.proj j

private theorem quadValue_apply (x : V) (a : Data) :
    quadValue x a = stokesRedReferenceQuadratic a x := by
  simp only [quadValue, stokesRedReferenceQuadratic, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

private def correctedValue (x y : V) : Data →ₗ[ℝ] ℝ :=
  (4 / 3 : ℝ) • quadValue (midpoint ℝ x y) - (1 / 6 : ℝ) • (quadValue x + quadValue y)

local notation "v₀" => referenceTriangleVertex 0
local notation "v₁" => referenceTriangleVertex 1
local notation "v₂" => referenceTriangleVertex 2

/-- The three fine nodal values on a red child, after midpoint correction. -/
def stokesRedReferenceChildData (k : Fin 4) : Data →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi fun i =>
    (![quadValue v₀, quadValue v₁, quadValue v₂, correctedValue v₀ v₁,
      correctedValue v₁ v₂, correctedValue v₂ v₀] : Fin 6 → Data →ₗ[ℝ] ℝ)
      (redChildNode k i)

/-- The reference red data agree with the coarse node values at the vertices
and the integral-preserving midpoint correction on each side. -/
theorem stokesRedReferenceChildData_apply (k : Fin 4) (i : Fin 3) (a : Data) :
    stokesRedReferenceChildData k a i =
      (![stokesRedReferenceQuadratic a v₀, stokesRedReferenceQuadratic a v₁,
        stokesRedReferenceQuadratic a v₂,
        (4 / 3) * stokesRedReferenceQuadratic a (midpoint ℝ v₀ v₁) -
          (stokesRedReferenceQuadratic a v₀ + stokesRedReferenceQuadratic a v₁) / 6,
        (4 / 3) * stokesRedReferenceQuadratic a (midpoint ℝ v₁ v₂) -
          (stokesRedReferenceQuadratic a v₁ + stokesRedReferenceQuadratic a v₂) / 6,
        (4 / 3) * stokesRedReferenceQuadratic a (midpoint ℝ v₂ v₀) -
          (stokesRedReferenceQuadratic a v₂ + stokesRedReferenceQuadratic a v₀) / 6] : Fin 6 → ℝ)
        (redChildNode k i) := by
  rw [stokesRedReferenceChildData, LinearMap.pi_apply]
  generalize redChildNode k i = j
  fin_cases j <;> simp [correctedValue, quadValue_apply, smul_eq_mul, div_eq_mul_inv,
    mul_comm, mul_add]

private theorem quad_const (c : ℝ) (x : V) :
    stokesRedReferenceQuadratic (fun _ => c) x = c := by
  unfold stokesRedReferenceQuadratic
  rw [← Finset.sum_mul]
  have he : (∑ j : N, quadraticTriangleShape j x) = 1 := by
    change (∑ j : N, eval (fun l => x l)
      (p2Shape ((Fintype.equivFin (P2Index 2)).symm j))) = _
    exact (Equiv.sum_comp (Fintype.equivFin (P2Index 2)).symm
      (fun j => eval (fun l => x l) (p2Shape j))).trans (sum_p2Shape (fun l => x l))
  rw [he, one_mul]

private theorem refChild_const (k : Fin 4) (c : ℝ) :
    stokesRedReferenceChildData k (fun _ => c) = fun _ => c := by
  funext i
  rw [stokesRedReferenceChildData_apply]
  generalize redChildNode k i = j
  fin_cases j <;> simp [quad_const] <;> ring

private theorem refAff_const (c : ℝ) (x : V) :
    stokesRedReferenceAffine (fun _ => c) x = c := by
  rw [stokesRedReferenceAffine, ← Finset.sum_mul, sum_baryCoord, one_mul]

private theorem grad_of_const {u : H} {c : ℝ} (h : fn u =ᵐ[μ] fun _ => c) :
    grad u = 0 := by
  apply WithLp.ofLp_injective
  funext j
  change weakDeriv u (MultiIndexLE.single j) = 0
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hd := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn
    referenceTriangle contDiffOn_const h j
  exact hd.mono fun x hx => by simpa using hx

private def gradLinear : H →ₗ[ℝ] WithLp 2 (Fin 2 → Lp ℝ 2 μ) where
  toFun := grad
  map_add' := grad_add
  map_smul' := grad_smul

private def anchored : Submodule ℝ Data :=
  (LinearMap.proj (triangleP2VertexIndex 0)).ker

/-- The reference quadratic interpolant recovers all of its nodal data. -/
theorem stokesRedReferenceQuadratic_node (a : Data) (j : N) :
    stokesRedReferenceQuadratic a (quadraticTriangleNode j) = a j := by
  unfold stokesRedReferenceQuadratic
  rw [Finset.sum_eq_single j]
  · have h : quadraticTriangleShape j (quadraticTriangleNode j) = 1 :=
      (p2_isNodal 2).eval_self ((Fintype.equivFin (P2Index 2)).symm j)
    rw [h, one_mul]
  · intro i _ hi
    have h : quadraticTriangleShape i (quadraticTriangleNode j) = 0 :=
      (p2_isNodal 2).eval_of_ne _ _ (fun h => hi ((Fintype.equivFin (P2Index 2)).symm.injective h))
    rw [h, zero_mul]
  · simp

private theorem anchored_grad_definite (a : anchored)
    (h : grad (stokesRedReferenceQuadraticH1 a.val) = 0) : a = 0 := by
  let u := stokesRedReferenceQuadraticH1 a.val
  have htop : topSeminorm ℝ (basisFun (Fin 2) ℝ).toBasis (0 + 1)
      (2 : ℝ≥0∞) referenceTriangle volume u = 0 := by
    exact (topSeminorm_one_eq_gradNorm u).trans
      (by rw [gradNorm, show grad u = 0 from h, norm_zero])
  let _ : Fact (1 ≤ ((2 : NNReal) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨q, hq, he⟩ :=
    SobolevEuclidean.exists_mem_restrictTotalDegree_ae_eq_of_topSeminorm_eq_zero
      (k := 0) (p := (2 : NNReal)) convex_referenceTriangle.isPreconnected htop
  have hq' : q = C (q.coeff 0) :=
    (totalDegree_eq_zero_iff_eq_C).mp
      (Nat.le_zero.mp ((mem_restrictTotalDegree _ _ _).mp hq))
  have hc : fn u =ᵐ[μ] fun _ => q.coeff 0 := he.mono fun x hx => by
    exact hx.trans ((congrArg (eval (fun j => x j)) hq').trans (eval_C _))
  have hf : Continuous (stokesRedReferenceQuadratic a.val) := by
    rw [← funext (quadPolynomial_eval a.val)]
    exact (MvPolynomial.continuous_eval _).comp (PiLp.continuous_ofLp 2 _)
  have hconst := hf.continuousOn.eqOn_closure_of_ae_eq referenceTriangle.isOpen
    continuousOn_const ((stokesRedReferenceQuadraticH1_ae a.val).symm.trans hc)
  have ha (j : N) : a.val j = q.coeff 0 := by
    rw [← stokesRedReferenceQuadratic_node a.val j]
    apply hconst
    have h (i : Fin 3) : 0 ≤ baryCoord i (quadraticTriangleNode j) := by
      rw [← eval_bary_ref]
      exact p2Node_mem ((Fintype.equivFin (P2Index 2)).symm j) i
    apply mem_closure_referenceTriangle
    exact ⟨h 1, h 2, by have h0 := h 0; change 0 ≤ 1 - _ - _ at h0; linarith⟩
  have hzero : a.val (triangleP2VertexIndex 0) = 0 := a.property
  apply Subtype.ext
  funext j
  exact (ha j).trans ((ha (triangleP2VertexIndex 0)).symm.trans hzero)

/-- There is one reference gradient bound for every red child.
The child affine polynomial is expressed in its own standard triangle chart. -/
theorem exists_stokesRedReference_gradNorm_bound :
    ∃ B > 0, ∀ (a : Data) (k : Fin 4),
      gradNorm (stokesRedReferenceAffineH1 (stokesRedReferenceChildData k a)) ≤
        B * gradNorm (stokesRedReferenceQuadraticH1 a) := by
  let Q := gradLinear.comp stokesRedReferenceQuadraticH1
  let S (k : Fin 4) := gradLinear.comp (stokesRedReferenceAffineH1.comp
    (stokesRedReferenceChildData k))
  let p := (normSeminorm ℝ _).comp (Q.comp anchored.subtype)
  obtain ⟨b, hb, hbnd⟩ := p.exists_mul_norm_le (fun a ha =>
    anchored_grad_definite a (norm_eq_zero.mp ha))
  let L (k : Fin 4) : anchored →L[ℝ] _ :=
    (S k).comp anchored.subtype |>.toContinuousLinearMap
  let B := (∑ k : Fin 4, ‖L k‖) / b + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos
    (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hb.le) one_pos
  refine ⟨B, hB, fun a k => ?_⟩
  let c : Data := fun _ => a (triangleP2VertexIndex 0)
  let z : anchored := ⟨a - c, sub_self _⟩
  have hz : z.val + c = a := sub_add_cancel _ _
  have hq : Q c = 0 := grad_of_const ((stokesRedReferenceQuadraticH1_ae c).mono
    fun x h => h.trans (quad_const _ x))
  have hs : S k c = 0 := by
    change grad (stokesRedReferenceAffineH1 (stokesRedReferenceChildData k c)) = 0
    rw [refChild_const]
    exact grad_of_const ((stokesRedReferenceAffineH1_ae _).mono fun x h =>
      h.trans (refAff_const _ x))
  have hQ : Q z.val = Q a := by rw [← hz, map_add, hq, add_zero]
  have hS : S k z.val = S k a := by rw [← hz, map_add, hs, add_zero]
  have hn : ‖z‖ ≤ ‖Q a‖ / b := (le_div_iff₀ hb).mpr (by
    have h := hbnd z
    change b * ‖z‖ ≤ ‖Q z.val‖ at h
    rw [hQ, mul_comm] at h
    exact h)
  change ‖S k a‖ ≤ B * ‖Q a‖
  rw [← hS]
  calc
    ‖L k z‖ ≤ ‖L k‖ * ‖z‖ := (L k).le_opNorm z
    _ ≤ (∑ j : Fin 4, ‖L j‖) * (‖Q a‖ / b) :=
      mul_le_mul (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ k))
        hn (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ = ((∑ j : Fin 4, ‖L j‖) / b) * ‖Q a‖ := by ring
    _ ≤ B * ‖Q a‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end
end ElmanSilvesterWathen.Chapter03
