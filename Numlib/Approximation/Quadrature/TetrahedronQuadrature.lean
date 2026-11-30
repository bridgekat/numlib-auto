/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Approximation.Quadrature.TriangleQuadrature
import Numlib.Analysis.Sobolev.Extension.TetrahedronExtension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-!
# Barycentric moments on tetrahedra

Successive real beta integrals give the factorial formula for every barycentric
monomial, with Euclidean volume on the closed reference tetrahedron.
-/

namespace Quadrature

open MeasureTheory Set Nat

noncomputable section

private theorem integral_Icc_beta_scaled {r : ℝ} (hr : 0 ≤ r) (a b : ℕ) :
    ∫ x in Icc 0 r, x ^ a * (r - x) ^ b =
      r ^ (a + b + 1) * ((a ! * b ! : ℝ) / (a + b + 1)!) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr]
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (fun x : ℝ => x ^ a * (r - x) ^ b) (a := 0) (b := 1) r
  simp only [mul_zero, mul_one, smul_eq_mul] at hscale
  rw [← hscale]
  have he : (∫ y in (0 : ℝ)..1, (r * y) ^ a * (r - r * y) ^ b) =
      ∫ y in (0 : ℝ)..1, (r ^ a * r ^ b) * (y ^ a * (1 - y) ^ b) := by
    apply intervalIntegral.integral_congr
    intro y _
    change (r * y) ^ a * (r - r * y) ^ b = (r ^ a * r ^ b) * (y ^ a * (1 - y) ^ b)
    rw [show r - r * y = r * (1 - y) by ring, mul_pow, mul_pow]
    ring
  rw [he, intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
  rw [pow_succ, pow_add]
  ring

private def closedTriangleAt (r : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ r}

private theorem isCompact_closedTriangleAt (r : ℝ) : IsCompact (closedTriangleAt r) := by
  refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (r, r))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro ⟨x, y⟩ ⟨hx, hy, hsum⟩
    exact ⟨⟨hx, hy⟩, ⟨by linarith, by linarith⟩⟩

private theorem closedTriangleAt_indicator_slice (r : ℝ) (g : ℝ × ℝ → ℝ) (x : ℝ) :
    (fun y => (closedTriangleAt r).indicator g (x, y)) =
      if x ∈ Icc 0 r then (Icc 0 (r - x)).indicator (fun y => g (x, y)) else 0 := by
  funext y
  by_cases hx : x ∈ Icc 0 r
  · rw [ite_eq_left hx]
    by_cases hy : y ∈ Icc 0 (r - x)
    · rw [indicator_of_mem hy, indicator_of_mem]
      exact ⟨hx.1, hy.1, by linarith [hy.2]⟩
    · rw [indicator_of_notMem hy, indicator_of_notMem]
      rintro ⟨_, h1, h2⟩
      exact hy ⟨h1, by linarith⟩
  · rw [ite_eq_right hx, Pi.zero_apply, indicator_of_notMem]
    rintro ⟨h1, h2, h3⟩
    exact hx ⟨h1, by linarith⟩

private theorem integral_closedTriangleAt_barycentric {r : ℝ} (hr : 0 ≤ r) (a b c : ℕ) :
    ∫ p in closedTriangleAt r, p.1 ^ a * p.2 ^ b * (r - p.1 - p.2) ^ c =
      r ^ (a + b + c + 2) * ((a ! * b ! * c ! : ℝ) / (a + b + c + 2)!) := by
  let g : ℝ × ℝ → ℝ := fun p => p.1 ^ a * p.2 ^ b * (r - p.1 - p.2) ^ c
  let d : ℝ := (b ! * c ! : ℝ) / (b + c + 1)!
  have hMeas : MeasurableSet (closedTriangleAt r) :=
    (isCompact_closedTriangleAt r).measurableSet
  have hInt : Integrable (closedTriangleAt r |>.indicator g) volume := by
    rw [integrable_indicator_iff hMeas]
    exact (by fun_prop : Continuous g).continuousOn.integrableOn_compact
      (isCompact_closedTriangleAt r)
  change (∫ p in closedTriangleAt r, g p) = _
  rw [← integral_indicator hMeas, Measure.volume_eq_prod,
    integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hInner (x : ℝ) :
      (∫ y, (closedTriangleAt r).indicator g (x, y)) =
        (Icc 0 r).indicator (fun x => (x ^ a * (r - x) ^ (b + c + 1)) * d) x := by
    rw [closedTriangleAt_indicator_slice]
    by_cases hx : x ∈ Icc 0 r
    · rw [ite_eq_left hx, indicator_of_mem hx, integral_indicator measurableSet_Icc]
      have he : (∫ y in Icc 0 (r - x), g (x, y)) =
          x ^ a * ∫ y in Icc 0 (r - x), y ^ b * (r - x - y) ^ c := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp [g]; ring)
      rw [he, integral_Icc_beta_scaled (sub_nonneg.mpr hx.2)]
      exact (mul_assoc _ _ _).symm
    · rw [ite_eq_right hx, indicator_of_notMem hx]
      exact integral_zero _ _
  rw [integral_congr_ae (Filter.Eventually.of_forall hInner), integral_indicator measurableSet_Icc,
    integral_mul_const, integral_Icc_beta_scaled hr]
  rw [show a + (b + c + 1) + 1 = a + b + c + 2 by omega]
  dsimp [d]
  have hb : (0 : ℝ) < ((b + c + 1)! : ℝ) := by positivity
  have ht : (0 : ℝ) < ((a + b + c + 2)! : ℝ) := by positivity
  field_simp [hb.ne', ht.ne']


open EuclideanSpace TopologicalSpace

private def closedTetraAt (r : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ r}

private theorem isCompact_closedTetraAt (r : ℝ) : IsCompact (closedTetraAt r) := by
  refine (isCompact_Icc (a := ((0 : ℝ), (0, 0))) (b := (r, (r, r)))).of_isClosed_subset ?_ ?_
  · have h₁ : Continuous (fun p : ℝ × (ℝ × ℝ) => p.1) := continuous_fst
    have h₂ : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.1) := continuous_fst.comp continuous_snd
    have h₃ : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.2) := continuous_snd.comp continuous_snd
    exact (isClosed_le continuous_const h₁).inter
      ((isClosed_le continuous_const h₂).inter ((isClosed_le continuous_const h₃).inter
        (isClosed_le (h₁.add h₂ |>.add h₃) continuous_const)))
  · rintro ⟨x, y, z⟩ ⟨hx, hy, hz, hsum⟩
    exact ⟨⟨hx, hy, hz⟩, ⟨by linarith, by linarith, by linarith⟩⟩

private theorem closedTetraAt_indicator_slice (r : ℝ) (f : ℝ × (ℝ × ℝ) → ℝ) (x : ℝ) :
    (fun q => (closedTetraAt r).indicator f (x, q)) =
      if x ∈ Icc 0 r then (closedTriangleAt (r - x)).indicator (fun q => f (x, q)) else 0 := by
  funext q
  rcases q with ⟨y, z⟩
  by_cases hx : x ∈ Icc 0 r
  · rw [ite_eq_left hx]
    by_cases hq : (y, z) ∈ closedTriangleAt (r - x)
    · rw [indicator_of_mem hq, indicator_of_mem]
      obtain ⟨hy, hz, hsum⟩ := hq
      exact ⟨hx.1, hy, hz, by linarith⟩
    · rw [indicator_of_notMem hq, indicator_of_notMem]
      rintro ⟨_, hy, hz, hsum⟩
      exact hq ⟨hy, hz, by linarith⟩
  · rw [ite_eq_right hx, Pi.zero_apply, indicator_of_notMem]
    rintro ⟨hx₀, hy, hz, hsum⟩
    exact hx ⟨hx₀, by linarith⟩

private theorem integral_closedTetraAt_barycentric {r : ℝ} (hr : 0 ≤ r) (a b c d : ℕ) :
    ∫ p in closedTetraAt r, p.1 ^ a * p.2.1 ^ b * p.2.2 ^ c * (r - p.1 - p.2.1 - p.2.2) ^ d =
      r ^ (a + b + c + d + 3) * ((a ! * b ! * c ! * d ! : ℝ) / (a + b + c + d + 3)!) := by
  let f : ℝ × (ℝ × ℝ) → ℝ :=
    fun p => p.1 ^ a * p.2.1 ^ b * p.2.2 ^ c * (r - p.1 - p.2.1 - p.2.2) ^ d
  let D : ℝ := (b ! * c ! * d ! : ℝ) / (b + c + d + 2)!
  have hMeas : MeasurableSet (closedTetraAt r) := (isCompact_closedTetraAt r).measurableSet
  have hInt : Integrable ((closedTetraAt r).indicator f) volume := by
    rw [integrable_indicator_iff hMeas]
    exact (by fun_prop : Continuous f).continuousOn.integrableOn_compact (isCompact_closedTetraAt r)
  change (∫ p in closedTetraAt r, f p) = _
  rw [← integral_indicator hMeas, Measure.volume_eq_prod,
    integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hInner (x : ℝ) :
      (∫ q, (closedTetraAt r).indicator f (x, q)) =
        (Icc 0 r).indicator (fun x => (x ^ a * (r - x) ^ (b + c + d + 2)) * D) x := by
    rw [closedTetraAt_indicator_slice]
    by_cases hx : x ∈ Icc 0 r
    · rw [ite_eq_left hx, indicator_of_mem hx,
        integral_indicator (isCompact_closedTriangleAt (r - x)).measurableSet]
      have he : (∫ q in closedTriangleAt (r - x), f (x, q)) =
          x ^ a * ∫ q in closedTriangleAt (r - x), q.1 ^ b * q.2 ^ c * (r - x - q.1 - q.2) ^ d := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp [f]; ring)
      rw [he, integral_closedTriangleAt_barycentric (sub_nonneg.mpr hx.2)]
      exact (mul_assoc _ _ _).symm
    · rw [ite_eq_right hx, indicator_of_notMem hx]
      exact integral_zero _ _
  rw [integral_congr_ae (Filter.Eventually.of_forall hInner), integral_indicator measurableSet_Icc,
    integral_mul_const, integral_Icc_beta_scaled hr]
  rw [show a + (b + c + d + 2) + 1 = a + b + c + d + 3 by omega]
  dsimp [D]
  have hb : (0 : ℝ) < ((b + c + d + 2)! : ℝ) := by positivity
  have ht : (0 : ℝ) < ((a + b + c + d + 3)! : ℝ) := by positivity
  field_simp [hb.ne', ht.ne']

private def tetraCoordinates : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))

private theorem tetraCoordinates_apply (x : EuclideanSpace ℝ (Fin 3)) :
    tetraCoordinates x = (x 0, (x 1, x 2)) := by
  rfl

private theorem tetraCoordinates_measurePreserving : MeasurePreserving tetraCoordinates := by
  have h₀ := measurePreserving_piFinSuccAbove (α := fun _ : Fin 3 => ℝ)
    (fun _ => (volume : Measure ℝ)) 0
  have h₁ := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_finTwoArrow (volume : Measure ℝ))
  refine (PiLp.volume_preserving_ofLp (Fin 3)).trans (h₀.trans ?_)
  change MeasurePreserving (Prod.map id MeasurableEquiv.finTwoArrow) _ volume
  simpa only [Measure.volume_eq_prod] using h₁


private theorem closure_referenceTetrahedron_eq_preimage :
    closure (referenceTetrahedron : Set (EuclideanSpace ℝ (Fin 3))) =
      tetraCoordinates ⁻¹' closedTetraAt 1 := by
  ext x
  rw [mem_closure_referenceTetrahedron_iff, Set.mem_preimage, tetraCoordinates_apply]
  change (∀ i : Fin 3, 0 ≤ x i) ∧ x 0 + x 1 + x 2 ≤ 1 ↔
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨h 0, h 1, h 2, hs⟩
  · rintro ⟨h₀, h₁, h₂, hs⟩
    refine ⟨fun i => ?_, hs⟩
    fin_cases i <;> assumption

/-- The barycentric moment on the closed Euclidean reference tetrahedron. -/
theorem integral_closedReferenceTetrahedron_barycentric (a b c d : ℕ) :
    ∫ x in closure (referenceTetrahedron : Set (EuclideanSpace ℝ (Fin 3))),
      x 0 ^ a * x 1 ^ b * x 2 ^ c * (1 - x 0 - x 1 - x 2) ^ d =
        (a ! * b ! * c ! * d ! : ℝ) / (a + b + c + d + 3)! := by
  rw [closure_referenceTetrahedron_eq_preimage]
  have h := tetraCoordinates_measurePreserving.setIntegral_preimage_emb
    tetraCoordinates.measurableEmbedding
    (fun p : ℝ × (ℝ × ℝ) => p.1 ^ a * p.2.1 ^ b * p.2.2 ^ c *
      (1 - p.1 - p.2.1 - p.2.2) ^ d) (closedTetraAt 1)
  simp only [tetraCoordinates_apply] at h
  rw [h, integral_closedTetraAt_barycentric zero_le_one, one_pow, one_mul]

end
end Quadrature
