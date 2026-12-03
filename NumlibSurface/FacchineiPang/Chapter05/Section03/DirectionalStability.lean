/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineCopositiveExistence
import Numlib.Analysis.Variational.Inequality.Sensitivity.DirectionalCriticalModel
import Numlib.Analysis.Variational.Inequality.Sensitivity.NormalResidualStability

/-!
# Weighted directional stability criteria for fixed feasible sets

The statements take the weighted projection representation explicitly.
The representation by one extreme multiplier can fail, as shown by the
counterexample to Proposition 4.4.4.
-/

open AffineVI Bornology ConvexAnalysis Metric Set
open scoped NNReal

namespace FacchineiPang.Chapter05

variable {n : ℕ} {ι : Type*}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
  {A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
  {G : ι → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
  {K : Set (EuclideanSpace ℝ (Fin n))}
  {F P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {a : EuclideanSpace ℝ (Fin n)}

/-- The factorization in **Lemma 5.3.8** of [facchinei2003finite]. The
direction-dependent weighted projection representation is supplied as a
loaded variational inequality. -/
theorem lemma_5_3_8_factorization (hcl : IsClosed (C : Set E))
    (hRep : ∀ v, ∃ i, IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v)) (v : E) :
    ∃ i, IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v) ∧
      directionalNormalModel A P v =
        variationalInequalityNormalMap (C : Set E)
          ((A + G i - 1 : E →ₗ[ℝ] E) : E → E) (P v - G i (P v) + v) := by
  obtain ⟨i, hi⟩ := hRep v
  exact ⟨i, hi, directionalNormalModel_eq_normalMap_comp hcl hi⟩

/-- **Lemma 5.3.9** of [facchinei2003finite] from the weighted projection
representation. The witness may depend on the shift and direction. -/
theorem lemma_5_3_9_of_weighted_projection (d : BrouwerDegree E) (hcl : IsClosed (C : Set E))
    (hp0 : P 0 = 0) (hPc : Continuous P)
    (hRep : ∀ τ ≥ (0 : ℝ), ∀ v, ∃ i,
      IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v) ∧
      IsRZero (C : Set E) (A + G i - 1 + τ • G i)) (z : E) :
    (∀ v, directionalNormalModel A P v = 0 ↔ v = 0) ∧
      d.index (fun y => directionalNormalModel A P (y - z)) z = 1 :=
  directionalNormalModel_index_eq_one d hcl hp0 hPc hRep z

/-- **Theorem 5.3.11** of [facchinei2003finite] from the weighted
representation of the Bouligand model. The representation and the shifted
R₀ test may use a direction-dependent multiplier. Under MFCQ and CRCQ,
the common representation allows one multiplier for each shift. -/
theorem theorem_5_3_11_of_weighted_projection (d : BrouwerDegree E)
    (hcl : IsClosed K) (hcv : Convex ℝ K) (hF : Continuous F)
    (ha : IsVariationalInequalitySolution F 0 0 K a) (hC : IsClosed (C : Set E))
    (hp0 : P 0 = 0) (hPc : Continuous P)
    (hB : HasBouligandDerivativeAt (variationalInequalityNormalMap K F)
      (directionalNormalModel A P) (a - F a))
    (hRep : ∀ τ ≥ (0 : ℝ), ∀ v, ∃ i,
      IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v) ∧
      IsRZero (C : Set E) (A + G i - 1 + τ • G i)) :
    IsVIStableSolution K F a := by
  obtain ⟨hk, hi⟩ := directionalNormalModel_index_eq_one d hC hp0 hPc hRep (a - F a)
  exact hB.isVIStableSolution_of_normalMap_index_ne_zero d hcl hcv hF ha
    (fun v => (hk v).mp) (hi.symm ▸ one_ne_zero)

/-- **Lemma 5.3.12** of [facchinei2003finite] from the weighted projection
representation, with the translated model centered at the normal coordinate. -/
theorem lemma_5_3_12_of_weighted_projection (d : BrouwerDegree E) (hcl : IsClosed (C : Set E))
    (hp0 : P 0 = 0) (hRep : ∀ v, ∃ i, IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v))
    (hG : ∀ i, (G i).IsCoercive) (hcop : ∀ i, (A + G i - 1).IsCopositiveOn (C : Set E))
    (z : E) : d.HasNonvanishingAt univ (fun y => directionalNormalModel A P (y - z)) z :=
  directionalNormalModel_hasNonvanishingAt d hcl hp0 hRep hG hcop z

/-- **Lemma 5.3.13(a) ⇒ (b)** of [facchinei2003finite]. The implication uses
only local Lipschitz continuity and the Bouligand derivative of the normal map. -/
theorem lemma_5_3_13_a_implies_b (hcl : IsClosed K) (hcv : Convex ℝ K) (hF : Continuous F)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hL : LipschitzOnWith L F (ball a δ))
    {B : E → E}
    (hB : HasBouligandDerivativeAt (variationalInequalityNormalMap K F) B (a - F a))
    (h : IsVIStableSolution K F a) : ∀ v, B v = 0 → v = 0 :=
  h.1.bouligandDerivative_normalMap_kernel_eq_zero hcl hcv hF hδ hL hB

/-- **Lemma 5.3.13(b) ⇔ (c)** of [facchinei2003finite], taking the common
projection representation from CRCQ or a singleton set of extreme multipliers
as a hypothesis. -/
theorem lemma_5_3_13_b_iff_c_of_weighted_projection [Nonempty ι]
    (hcl : IsClosed (C : Set E)) (hp0 : P 0 = 0) (hG : ∀ i, (G i).IsCoercive)
    (hRep : ∀ i v, IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v)) :
    (∀ v, directionalNormalModel A P v = 0 ↔ v = 0) ↔
      ∀ i, IsRZero (C : Set E) (A + G i - 1) :=
  directionalNormalModel_zero_iff_isRZero hcl hp0 hG hRep

private theorem norm_bound_iff_rZero {B : E →ₗ[ℝ] E} (hC : IsClosed (C : Set E))
    (hcop : B.IsCopositiveOn (C : Set E)) :
    (∃ c > (0 : ℝ), ∀ q : E,
      {x | Complementarity.IsSolution (C : Set E) (fun y => q + B y) x}.Nonempty ∧
      ∀ x, Complementarity.IsSolution (C : Set E) (fun y => q + B y) x → ‖x‖ ≤ c * ‖q‖) ↔
      IsRZero (C : Set E) B := by
  have hcp {J : E → E} {x : E} : IsVariationalInequalitySolution J 0 0 (C : Set E) x ↔
      Complementarity.IsSolution (C : Set E) J x :=
    Complementarity.isVariationalInequalitySolution_iff (isCone_coe_pointedCone C) C.zero_mem
  rw [isRZero_iff_exists_norm_bound C hC]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun q x hx => (h q).2 x (hcp.mp hx)⟩
  · rintro ⟨c, hc, h⟩
    have hker : kernel (C : Set E) B = {0} :=
      (isRZero_iff_exists_norm_bound C hC B).mpr ⟨c, hc, h⟩
    have hdual : (PointedCone.dual (innerₗ E) ({0} : Set E) : Set E) = univ := by
      ext y
      simp
    refine ⟨c, hc, fun q => ⟨?_, fun x hx => h q x (hcp.mpr hx)⟩⟩
    obtain ⟨x, hx⟩ := (compact_nonempty_solutions_of_isCopositiveOn C hC B q hcop
      (by rw [hker, hdual, interior_univ]; exact mem_univ q)).1
    exact ⟨x, hcp.mp hx⟩

/-- **Theorem 5.3.14** of [facchinei2003finite] from an explicit weighted
projection model. The additional terms in a critical map are weighted
Hessians, so a symmetric Jacobian gives symmetric critical maps. The common
projection representation is the condition supplied by CRCQ or a singleton
extreme multiplier set. -/
theorem theorem_5_3_14_of_weighted_projection (d : BrouwerDegree E) [Nonempty ι]
    (hcl : IsClosed K) (hcv : Convex ℝ K) (hF : Continuous F)
    (ha : IsVariationalInequalitySolution F 0 0 K a) (hC : IsClosed (C : Set E))
    (hp0 : P 0 = 0) (hPc : Continuous P)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hL : LipschitzOnWith L F (ball a δ))
    (hB : HasBouligandDerivativeAt (variationalInequalityNormalMap K F)
      (directionalNormalModel A P) (a - F a))
    (hRep : ∀ v, ∃ i, IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v))
    (hG : ∀ i, (G i).IsCoercive) (hcop : ∀ i, (A + G i - 1).IsCopositiveOn (C : Set E)) :
    let B := fun i => A + G i - 1
    let S := fun i (q : E) => {x | Complementarity.IsSolution (C : Set E) (fun y => q + B i y) x}
    let p := ∀ i, (B i).IsStrictlyCopositiveOn (C : Set E)
    let q := ∀ i, ∃ c > (0 : ℝ), ∀ w : E, (S i w).Nonempty ∧ ∀ x ∈ S i w, ‖x‖ ≤ c * ‖w‖
    let r := ∀ i w, (S i w).Nonempty ∧ IsBounded (S i w)
    let s := ∀ i, IsRZero (C : Set E) (B i)
    let t := IsVIStableSolution K F a
    (p → q) ∧ (q ↔ r) ∧ (r ↔ s) ∧ (s → t) ∧
      ((∀ i, (B i).IsSymmetric) → (s → p)) ∧
      ((∀ i v, IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v)) → (t → s)) := by
  dsimp only
  let B := fun i => A + G i - 1
  let S := fun i (q : E) => {x | Complementarity.IsSolution (C : Set E) (fun y => q + B i y) x}
  have hs_q (h : ∀ i, IsRZero (C : Set E) (B i)) (i : ι) :
      ∃ c > (0 : ℝ), ∀ w : E, (S i w).Nonempty ∧ ∀ x ∈ S i w, ‖x‖ ≤ c * ‖w‖ :=
    (norm_bound_iff_rZero hC (hcop i)).mpr (h i)
  have hq_r (h : ∀ i, ∃ c > (0 : ℝ), ∀ w : E, (S i w).Nonempty ∧
      ∀ x ∈ S i w, ‖x‖ ≤ c * ‖w‖) (i : ι) (w : E) : (S i w).Nonempty ∧ IsBounded (S i w) := by
    obtain ⟨c, _, h⟩ := h i
    exact ⟨(h w).1, isBounded_closedBall.subset fun x hx =>
      mem_closedBall_zero_iff.mpr ((h w).2 x hx)⟩
  have hr_s (h : ∀ i w, (S i w).Nonempty ∧ IsBounded (S i w)) (i : ι) :
      IsRZero (C : Set E) (B i) := by
    have hb := (h i 0).2
    rw [IsRZero, kernel_eq_cpKernel C hC]
    ext u
    rw [mem_singleton_iff]
    constructor
    · intro hu
      obtain ⟨hU, hd, hz⟩ := Complementarity.isSolution_iff.mp hu
      have hRay : u ∈ rayDirections (S i 0) := by
        refine ⟨0, fun t ht => ?_⟩
        change Complementarity.IsSolution (C : Set E) (fun y => 0 + B i y) (0 + t • u)
        simp only [zero_add, Complementarity.isSolution_iff, map_smul]
        exact ⟨C.smul_mem ht hU, (PointedCone.dual (innerₗ E) (C : Set E)).smul_mem ht hd,
          by rw [real_inner_smul_left, real_inner_smul_right, hz, mul_zero, mul_zero]⟩
      by_contra hn
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
      have hp := norm_pos_iff.mpr hn
      obtain ⟨x₀, hRay⟩ := hRay
      have ht' : 0 < (max (R + ‖x₀‖) 0 + 1) / ‖u‖ := by positivity
      let v := (max (R + ‖x₀‖) 0 + 1) / ‖u‖
      have hbound := (norm_sub_le (x₀ + v • u) x₀).trans
        (add_le_add (hR _ (hRay v ht'.le)) le_rfl)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht'.le,
        show v * ‖u‖ = max (R + ‖x₀‖) 0 + 1 from div_mul_cancel₀ _ hp.ne'] at hbound
      linarith only [hbound, le_max_left (R + ‖x₀‖) 0]
    · rintro rfl
      exact Complementarity.isSolution_iff.mpr ⟨C.zero_mem, by simp, by simp⟩
  refine ⟨fun h => hs_q fun i => isRZero_of_inner_apply_pos hC (h i),
    ⟨hq_r, fun h => hs_q (hr_s h)⟩, ⟨hr_s, fun h => hq_r (hs_q h)⟩, ?_, ?_, ?_⟩
  · intro hR
    refine theorem_5_3_11_of_weighted_projection (G := G) d hcl hcv hF ha hC hp0 hPc hB ?_
    intro τ hτ v
    obtain ⟨i, hi⟩ := hRep v
    refine ⟨i, hi, ?_⟩
    rcases hτ.eq_or_lt with he | hp
    · simpa only [← he, zero_smul, add_zero] using hR i
    · exact isRZero_add_pos_smul_of_isCopositiveOn hC (hcop i) (hG i) hp
  · intro hS hR i
    have he : kernel (C : Set E) (B i) = {0} := hR i
    rw [kernel_eq_cpKernel C hC] at he
    exact (cpKernel_eq_singleton_iff_of_isSymmetric C (hS i) (hcop i)).mp he
  · intro hall ht
    refine (directionalNormalModel_zero_iff_isRZero hC hp0 hG hall).mp ?_
    intro v
    refine ⟨lemma_5_3_13_a_implies_b hcl hcv hF hδ hL hB ht v, ?_⟩
    rintro rfl
    simp [directionalNormalModel, hp0]

end FacchineiPang.Chapter05
