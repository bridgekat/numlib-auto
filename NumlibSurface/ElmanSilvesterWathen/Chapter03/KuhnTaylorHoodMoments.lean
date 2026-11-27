/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.KuhnTaylorHoodEdges
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodMoments

/-! # Transverse pressure tests at the physical Kuhn body midpoints -/

namespace ElmanSilvesterWathen.Chapter03.KuhnTaylorHood

open Approximation.SimplexLagrange Chapter01 Chapter02.KuhnTetrahedra EuclideanSpace
  Filter MeasureTheory MvPolynomial Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Ω" => unitCube
local notation "H" => SobolevEuclidean 3 1 2

private def bodyData {N : ℕ} (hN : 0 < N) (a : Fin 3 → Fin N) (d : V) (k : Fin 3)
    (x : (mesh hN).freeNodes (p2Node (d := 3))) : ℝ := by
  classical
  exact if x.val = boxCenter a then d k else 0

/-- The actual homogeneous quadratic velocity with value $d$ at the
Cartesian body midpoint and zero at all other free nodes. -/
def bodyVelocity {N : ℕ} (hN : 0 < N) (a : Fin 3 → Fin N) (d : V) :
    stokesTetrahedronP2Velocity (mesh hN) :=
  ⟨stokesTetrahedronP2VelocityExpansion (mesh hN) (bodyData hN a d),
    LinearMap.mem_range_self _ _⟩

/-- The physical body test is the local body-edge polynomial on the six
tetrahedra of its Cartesian box and vanishes on every other open cell. -/
theorem bodyVelocity_ae {N : ℕ} (hN : 0 < N) (a : Fin 3 → Fin N) (d : V)
    (i : CellIndex N) (k : Fin 3) :
    fn ((bodyVelocity hN a d).val k) =ᵐ[volume.restrict (cell hN i : Set V)]
      fun x => if i.1 = a then stokesTetrahedronP2EdgeShape (mesh hN) i bodyEdge x * d k
      else 0 := by
  classical
  let M := mesh hN
  let A := bodyData hN a d k
  let data := PoissonTetrahedralMesh.tetraNodalDataL (M.freeNodes (p2Node (d := 3))) A
  have hglobal : fn (M.p2FreeExpansion A).val =ᵐ[volume.restrict (Ω : Set V)]
      M.p2Interpolate data := M.p2FreeExpansion_ae_eq A
  change fn (M.p2FreeExpansion A).val =ᵐ[volume.restrict (cell hN i : Set V)] _
  have hμ : volume.restrict (cell hN i : Set V) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (cell_le_unitCube hN i) le_rfl
  refine Filter.EventuallyEq.trans (ae_mono hμ hglobal) ?_
  filter_upwards [ae_restrict_mem (cell hN i).isOpen.measurableSet] with x hx
  rw [M.p2Interpolate_eqOn data i (subset_closure hx)]
  change (∑ q : P2Index 3,
    eval (fun j => (M.linear i).symm (x - M.origin i) j) (p2Shape q) •
      data (stokesTetrahedronP2Node M i q)) = _
  have hdata (q : P2Index 3) : data (stokesTetrahedronP2Node M i q) =
      if i.1 = a ∧ q = .inr bodyEdge then d k else 0 := by
    by_cases he : stokesTetrahedronP2Node M i q = boxCenter a
    · have hf : stokesTetrahedronP2Node M i q ∈ M.freeNodes (p2Node (d := 3)) :=
        he ▸ bodyNode_free hN a
      rw [show data (stokesTetrahedronP2Node M i q) = A ⟨_, hf⟩ from
        PoissonTetrahedralMesh.tetraNodalDataL_at _ A ⟨_, hf⟩]
      rw [ite_eq_left ((bodyNode_eq_iff hN a i q).1 he)]
      simp [A, bodyData, he]
    · have hn : ¬ (i.1 = a ∧ q = .inr bodyEdge) := fun hh =>
        he ((bodyNode_eq_iff hN a i q).2 hh)
      rw [ite_eq_right hn]
      by_cases hf : stokesTetrahedronP2Node M i q ∈ M.freeNodes (p2Node (d := 3))
      · rw [show data (stokesTetrahedronP2Node M i q) = A ⟨_, hf⟩ from
          PoissonTetrahedralMesh.tetraNodalDataL_at _ A ⟨_, hf⟩]
        simp [A, bodyData, he]
      · simp [data, PoissonTetrahedralMesh.tetraNodalDataL, hf]
  simp only [hdata, smul_eq_mul]
  by_cases hi : i.1 = a
  · simp [hi, mul_ite, stokesTetrahedronP2EdgeShape, M]
  · simp [hi]

private theorem directions_sum (d : V) : ∑ k : Fin 3, d k • single k (1 : ℝ) = d := by
  ext k
  simp [WithLp.ofLp_sum, EuclideanSpace.single, Pi.single_apply, smul_eq_mul]

/-- Weak integration by parts on the actual Kuhn mesh gives the exact
signed transverse midpoint moment, with one fifth of each physical cell volume. -/
theorem bodyVelocity_pressureForm {N : ℕ} (hN : 0 < N)
    (a : Fin 3 → Fin N) (d : V) (p : V → ℝ) (w : H Ω)
    (hw : fn w =ᵐ[volume.restrict (Ω : Set V)] (mesh hN).p1Interpolate p) :
    stokesPressureForm Ω (weakDeriv w 0) (bodyVelocity hN a d).val =
      -(∑ s : Equiv.Perm (Fin 3), volume.real (cell hN (a, s) : Set V) / 5 *
        stokesTetrahedronP1Derivative (mesh hN) p (a, s) d) := by
  classical
  let M := mesh hN
  let u : stokesZeroBoundaryVelocity Ω :=
    ⟨(bodyVelocity hN a d).val, stokesTetrahedronP2Velocity_le_zeroBoundary M
      (bodyVelocity hN a d).property⟩
  change stokesPressureForm Ω (weakDeriv w 0) u.val = _
  rw [stokesTetrahedronP1PressureForm_cell_integrals M p w hw u]
  have h (i : CellIndex N) :
      (∑ k : Fin 3, ∫ x in (cell hN i : Set V),
          stokesTetrahedronP1Derivative M p i (single k 1) * fn (u.val k) x) =
        if i.1 = a then volume.real (cell hN i : Set V) / 5 *
          stokesTetrahedronP1Derivative M p i d else 0 := by
    let D := stokesTetrahedronP1Derivative M p i
    change (∑ k : Fin 3, ∫ x in (cell hN i : Set V), D (single k 1) * fn (u.val k) x) =
      if i.1 = a then volume.real (cell hN i : Set V) / 5 * D d else 0
    have hi (k : Fin 3) :
        (fun x => D (single k 1) * fn (u.val k) x) =ᵐ[volume.restrict (cell hN i : Set V)]
          fun x => D (single k 1) *
            (if i.1 = a then stokesTetrahedronP2EdgeShape M i bodyEdge x * d k else 0) := by
      filter_upwards [bodyVelocity_ae hN a d i k] with x hx
      change fn (u.val k) x = _ at hx
      rw [hx]
    simp_rw [integral_congr_ae (hi _)]
    by_cases ha : i.1 = a
    · simp only [ha, ite_true]
      have he (k : Fin 3) :
          (∫ x in (cell hN i : Set V),
            D (single k 1) * (stokesTetrahedronP2EdgeShape M i bodyEdge x * d k)) =
          volume.real (cell hN i : Set V) / 5 * (d k * D (single k 1)) := by
        calc
          _ = ∫ x in (cell hN i : Set V),
              stokesTetrahedronP2EdgeShape M i bodyEdge x * (d k * D (single k 1)) := by
            congr 1
            funext x
            ring
          _ = _ := by
            rw [integral_mul_const]
            exact congrArg (· * (d k * D (single k 1)))
              (stokesTetrahedronP2EdgeShape_integral M i bodyEdge)
      simp_rw [he]
      rw [← Finset.mul_sum]
      congr 1
      conv_rhs => rw [← directions_sum d, map_sum]
      simp only [map_smul, smul_eq_mul]
    · simp [ha]
  congr 1
  change (∑ i : CellIndex N, ∑ k : Fin 3, ∫ x in (cell hN i : Set V),
    stokesTetrahedronP1Derivative M p i (single k 1) * fn (u.val k) x) = _
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  have hs (b : Fin 3 → Fin N) :
      (∑ s : Equiv.Perm (Fin 3), if b = a then
        volume.real (cell hN (b, s) : Set V) / 5 * stokesTetrahedronP1Derivative M p (b, s) d
        else 0) = if b = a then ∑ s : Equiv.Perm (Fin 3),
          volume.real (cell hN (b, s) : Set V) / 5 * stokesTetrahedronP1Derivative M p (b, s) d
          else 0 := by
    by_cases hb : b = a <;> simp [hb]
  simp only [hs, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- Any directional body moment is bounded by the physical pressure
dual norm times the norm of the actual assembled homogeneous test. -/
theorem abs_bodyMoment_le {N : ℕ} (hN : 0 < N) (a : Fin 3 → Fin N) (d : V)
    (p : V → ℝ) (w : H Ω)
    (hw : fn w =ᵐ[volume.restrict (Ω : Set V)] (mesh hN).p1Interpolate p) :
    |∑ s : Equiv.Perm (Fin 3), volume.real (cell hN (a, s) : Set V) / 5 *
      stokesTetrahedronP1Derivative (mesh hN) p (a, s) d| ≤
      ‖(stokesPressureForm Ω (weakDeriv w 0)).comp
        (stokesTetrahedronP2Velocity (mesh hN)).subtypeL‖ * ‖bodyVelocity hN a d‖ := by
  have h := ((stokesPressureForm Ω (weakDeriv w 0)).comp
    (stokesTetrahedronP2Velocity (mesh hN)).subtypeL).le_opNorm (bodyVelocity hN a d)
  change ‖stokesPressureForm Ω (weakDeriv w 0) (bodyVelocity hN a d).val‖ ≤ _ at h
  simpa only [bodyVelocity_pressureForm hN a d p w hw, Real.norm_eq_abs, abs_neg] using h

end
end ElmanSilvesterWathen.Chapter03.KuhnTaylorHood
