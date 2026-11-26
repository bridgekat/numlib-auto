/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularFortinTransfer
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularP2StarBubbleEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularPMinusOnePressure

/-!
# Uniform inf–sup stability of the triangular $P_{2^*}$–$P_{-1}$ pair

For [elman2014finite], §3.3.3 and Figure 3.18, the cubic interior bubbles control
the orthogonal $L^2$ fluctuation from the cellwise constants. The conforming
quadratic velocity controls the mean-zero cell constants. A common minimum
angle bound gives a mesh-independent constant for their combined test.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} (T : Triangulation Ω)

/-- The conforming homogeneous quadratic velocity enriched by the two
independent amplitudes of the normalized cubic on each triangle. -/
def stokesTriangleP2StarVelocity (hfront : T.FrontierSubsetEdges) :
    Submodule ℝ (StokesVelocity Ω) :=
  stokesTriangleP2Velocity T hfront ⊔
    Submodule.span ℝ (Set.range fun ia : T.elems × V =>
      (stokesTriangleBubbleVelocity T ia.1 ia.2).val)

/-- Every homogeneous quadratic velocity is an enriched velocity. -/
theorem stokesTriangleP2Velocity_le_p2Star (hfront : T.FrontierSubsetEdges) :
    stokesTriangleP2Velocity T hfront ≤ stokesTriangleP2StarVelocity T hfront :=
  le_sup_left

/-- The enriched velocity space has homogeneous Sobolev boundary values. -/
theorem stokesTriangleP2StarVelocity_le_zeroBoundary (hfront : T.FrontierSubsetEdges) :
    stokesTriangleP2StarVelocity T hfront ≤ stokesZeroBoundaryVelocity Ω :=
  sup_le (stokesTriangleP2Velocity_le_zeroBoundary T hfront)
    (Submodule.span_le.mpr (by
      rintro _ ⟨⟨i, a⟩, rfl⟩
      exact (stokesTriangleBubbleVelocity T i a).property))

/-- A single physical bubble velocity belongs to the enriched space. -/
theorem stokesTriangleBubbleVelocity_mem_p2Star (hfront : T.FrontierSubsetEdges)
    (i : T.elems) (a : V) :
    (stokesTriangleBubbleVelocity T i a).val ∈ stokesTriangleP2StarVelocity T hfront :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨(i, a), rfl⟩)

/-- The sum of physical cell bubble velocities belongs to the enriched space. -/
theorem stokesTriangleBubbleSum_mem_p2Star (hfront : T.FrontierSubsetEdges) (a : T.elems → V) :
    (stokesTriangleBubbleSum T a).val ∈ stokesTriangleP2StarVelocity T hfront := by
  rw [stokesTriangleBubbleSum, Submodule.coe_sum]
  exact Submodule.sum_mem _ fun i _ => stokesTriangleBubbleVelocity_mem_p2Star T hfront i (a i)

private theorem cellVolume_le (i : T.elems) :
    volume.restrict (T.K i) ≤ volume.restrict (Ω : Set V) :=
  Measure.restrict_mono (T.K_subset i) le_rfl

private def cellP2StarSpace (i : T.elems) :
    Submodule ℝ (SobolevEuclidean 2 1 2 Ω) where
  carrier := {u | ∃ p ∈ stokesTriangleP2Star,
    fn u =ᵐ[volume.restrict (T.K i)] fun x =>
      eval (fun j => (T.linearPart i).symm (x - i.val 0) j) p}
  zero_mem' := by
    refine ⟨0, stokesTriangleP2Star.zero_mem, ?_⟩
    have hz : fn (0 : SobolevEuclidean 2 1 2 Ω) =ᵐ[volume.restrict (T.K i)] 0 :=
      ae_mono (cellVolume_le T i) fn_zero
    simpa only [map_zero, Pi.zero_def] using hz
  add_mem' := by
    rintro u v ⟨p, hp, hu⟩ ⟨q, hq, hv⟩
    refine ⟨p + q, stokesTriangleP2Star.add_mem hp hq, ?_⟩
    filter_upwards [ae_mono (cellVolume_le T i) (fn_add u v), hu, hv] with x h hux hvx
    rw [h, Pi.add_apply, hux, hvx, map_add]
  smul_mem' := by
    rintro c u ⟨p, hp, hu⟩
    refine ⟨c • p, stokesTriangleP2Star.smul_mem c hp, ?_⟩
    filter_upwards [ae_mono (cellVolume_le T i) (fn_smul c u), hu] with x h hux
    rw [h, Pi.smul_apply, hux, smul_eq_C_mul, map_mul, eval_C, smul_eq_mul]

/-- Each component of an enriched velocity restricts on every physical cell to
the pullback of a polynomial in the reference $P_{2^*}$ space. -/
theorem stokesTriangleP2StarVelocity_cellPolynomial (hfront : T.FrontierSubsetEdges)
    {u : StokesVelocity Ω} (hu : u ∈ stokesTriangleP2StarVelocity T hfront)
    (i : T.elems) (k : Fin 2) :
    ∃ p ∈ stokesTriangleP2Star,
      fn (u k) =ᵐ[volume.restrict (T.K i)] fun x =>
        eval (fun j => (T.linearPart i).symm (x - i.val 0) j) p := by
  let W := (cellP2StarSpace T i).comap
    (PiLp.proj 2 (fun _ : Fin 2 => SobolevEuclidean 2 1 2 Ω) k).toLinearMap
  have hW : stokesTriangleP2StarVelocity T hfront ≤ W := by
    refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · intro v hv
      obtain ⟨z, hz, he⟩ := (mem_stokesTriangleP2Velocity_iff T hfront v).mp hv k
      obtain ⟨f, -, hpoly, -, hf⟩ := hz
      obtain ⟨p, hp, hval⟩ := hpoly i
      have hm : p ∈ Approximation.SimplexLagrange.space 2 2 :=
        (mem_restrictTotalDegree _ _ _).2 hp
      change (z : SobolevEuclidean 2 1 2 Ω) = v k at he
      change v k ∈ cellP2StarSpace T i
      rw [← he]
      refine ⟨p, Submodule.mem_sup_left hm, ?_⟩
      filter_upwards [ae_mono (cellVolume_le T i) hf,
        ae_restrict_mem (T.isOpen_K i).measurableSet] with x hx hi
      exact hx.trans (hval x (T.K_subset_closedK i hi))
    · rintro _ ⟨⟨j, a⟩, rfl⟩
      exact stokesTriangleBubbleVelocity_cellPolynomial T j i a k
  exact hW hu

private theorem bubbleSum_pressureForm_eq (a : T.elems → V) (p : StokesPressure Ω)
    (c : T.elems → ℝ) (L : T.elems → V →L[ℝ] ℝ)
    (hp : ∀ i : T.elems, (p : V → ℝ) =ᵐ[volume.restrict (T.K i)]
      fun x => c i + L i (x - i.val 0)) :
    stokesPressureForm Ω p (stokesTriangleBubbleSum T a).val =
      ∑ i, -((9 / 20) * volume.real (T.K i) * L i (a i)) := by
  rw [stokesTriangleBubbleSum, Submodule.coe_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    stokesPressureForm_triangleBubble_of_cellAffine T p i (c i) (L i) (hp i) (a i)

set_option maxHeartbeats 1600000 in
-- The assembled velocity subtype and the ambient Sobolev norms elaborate together.
/-- Uniformly in the mesh, a sum of physical cell bubbles controls the orthogonal
fluctuation from the piecewise constants in the ambient $L^2$ norm. Its full $H^1$
norm is bounded by a multiple of the same fluctuation norm. -/
theorem exists_stokesTriangleBubbleFluctuationTest
    (hb : Bornology.IsBounded (Ω : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C > 0, ∀ (T : Triangulation Ω) (hfront : T.FrontierSubsetEdges),
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
      ∀ p ∈ stokesTrianglePMinusOne T, ∃ v : stokesTriangleP2StarVelocity T hfront,
        let r := p - (stokesTriangleMacroPressure T id).starProjection p
        ‖v‖ ≤ C * ‖r‖ ∧ (9 / 20) * ‖r‖ ^ 2 ≤ stokesPressureForm Ω p v.val := by
  obtain ⟨B, hB, henergy⟩ := exists_stokesTriangleBubbleSum_energy_le hθ hθ'
  obtain ⟨R, hR, hΩ⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hR.le hΩ
  let C := Real.sqrt (B / α)
  have hC : 0 < C := Real.sqrt_pos.2 (div_pos hB hα)
  refine ⟨C, hC, ?_⟩
  intro T hfront hangle p hp
  choose c L hrep using (mem_stokesTrianglePMinusOne_iff T p).mp hp
  let h (i : T.elems) := poissonTriangleSize (poissonTriangleSimplex T i)
  let E := ∑ i, volume.real (T.K i) * (h i * ‖L i‖) ^ 2
  let r := p - (stokesTriangleMacroPressure T id).starProjection p
  have hfl : ‖r‖ ^ 2 ≤ E := stokesTriangle_pressureFluctuation_sq_le T p c L hrep
  have hE : 0 ≤ E := (sq_nonneg ‖r‖).trans hfl
  by_cases h0 : E = 0
  · have hzero : ‖r‖ = 0 := sq_eq_zero_iff.mp
      (le_antisymm (hfl.trans_eq h0) (sq_nonneg _))
    refine ⟨0, ?_⟩
    change ‖(0 : stokesTriangleP2StarVelocity T hfront)‖ ≤ C * ‖r‖ ∧
      (9 / 20) * ‖r‖ ^ 2 ≤ stokesPressureForm Ω p 0
    simp [hzero]
  let G (i : T.elems) : V := (InnerProductSpace.toDual ℝ V).symm (L i)
  let b (i : T.elems) : V := -(h i • G i)
  let a (i : T.elems) : V := h i • b i
  have hh (i : T.elems) : 0 ≤ h i := Metric.diam_nonneg
  have hG (i : T.elems) : ‖G i‖ = ‖L i‖ := (InnerProductSpace.toDual ℝ V).symm.norm_map (L i)
  have hg (i : T.elems) : L i (G i) = ‖L i‖ ^ 2 := by
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq, hG i]
  have hbn (i : T.elems) : ‖b i‖ = h i * ‖L i‖ := by
    simp [b, norm_smul, Real.norm_of_nonneg (hh i), hG i]
  let u := (stokesTriangleBubbleSum T a).val
  let w : stokesTriangleP2StarVelocity T hfront :=
    ⟨u, stokesTriangleBubbleSum_mem_p2Star T hfront a⟩
  have hpw : stokesPressureForm Ω p w.val = (9 / 20) * E := by
    change stokesPressureForm Ω p (stokesTriangleBubbleSum T a).val = _
    rw [bubbleSum_pressureForm_eq T a p c L hrep]
    dsimp only [E]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [a, b, map_smul, map_neg, smul_eq_mul, hg]
    ring
  have hwenergy : stokesVelocityForm Ω u u ≤ B * E := by
    simpa only [u, E, hbn] using henergy T hangle b
  have hwsq : α * ‖w‖ ^ 2 ≤ B * E :=
    (hcoer u (stokesTriangleBubbleSum T a).property).trans hwenergy
  have hws : ‖w‖ ≤ C * Real.sqrt E := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ C * Real.sqrt E)).mp
    rw [mul_pow, show C ^ 2 = B / α from Real.sq_sqrt (div_nonneg hB.le hα.le),
      Real.sq_sqrt hE]
    have ht : ‖w‖ ^ 2 ≤ (B * E) / α :=
      (le_div_iff₀ hα).2 (by simpa only [mul_comm] using hwsq)
    exact ht.trans_eq (by ring)
  have hroot : 0 < Real.sqrt E := Real.sqrt_pos.2 (lt_of_le_of_ne hE (Ne.symm h0))
  have hr : ‖r‖ ≤ Real.sqrt E := by
    apply (sq_le_sq₀ (norm_nonneg _) hroot.le).mp
    rwa [Real.sq_sqrt hE]
  let t := ‖r‖ / Real.sqrt E
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hroot.le
  have htRoot : t * Real.sqrt E = ‖r‖ := div_mul_cancel₀ _ hroot.ne'
  refine ⟨t • w, ?_, ?_⟩
  · change ‖t • w‖ ≤ C * ‖r‖
    rw [norm_smul, Real.norm_of_nonneg ht]
    calc
      _ ≤ t * (C * Real.sqrt E) := mul_le_mul_of_nonneg_left hws ht
      _ = C * (t * Real.sqrt E) := by ring
      _ = _ := by rw [htRoot]
  · change (9 / 20) * ‖r‖ ^ 2 ≤ stokesPressureForm Ω p (t • w.val)
    rw [map_smul, smul_eq_mul, hpw]
    calc
      _ ≤ ((9 / 20) * ‖r‖) * Real.sqrt E := by
        rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (9 / 20) * (t * Real.sqrt E) * Real.sqrt E := by rw [htRoot]
      _ = t * (9 / 20) * (Real.sqrt E) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hE]; ring

set_option maxHeartbeats 1400000 in
-- The two pressure subspaces and enriched velocity subtype meet at the split theorem.
/-- **Section 3.3.3, Figure 3.18** of [elman2014finite].
On a bounded connected Lipschitz planar domain, the conforming cubic-enriched
quadratic velocity and the mean-zero discontinuous affine pressure satisfy a
uniform inf–sup lower bound for fitted triangular meshes with a common positive
minimum-angle bound. The norm on velocity is the full $H^1$ norm and the
pressure norm is the physical $L^2$ norm. -/
theorem stokesTriangleP2StarPMinusOne_uniformInfSup_lipschitz
    [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hc : IsConnected (Ω : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ β > 0, ∀ (T : Triangulation Ω) (hfront : T.FrontierSubsetEdges),
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
      ∀ p : stokesTrianglePMinusOneMeanZero T,
        β * ‖p‖ ≤
          ‖(stokesPressureForm Ω p.val).comp (stokesTriangleP2StarVelocity T hfront).subtypeL‖ := by
  obtain ⟨C, hC, hlocal⟩ := exists_stokesTriangleBubbleFluctuationTest hb hθ hθ'
  obtain ⟨D, hD, hcoarse⟩ := stokesTriangle_coarseDivergenceTest_lipschitz hΩ hb hc hθ hθ'
  obtain ⟨β, hβ, hInf⟩ := macroelementInfSup_of_pressureSplit Ω
    (show 0 < (9 / 20 : ℝ) by norm_num) hC.le hD.le
  refine ⟨β, hβ, ?_⟩
  intro T hfront hangle p
  let X := stokesTriangleP2StarVelocity T hfront
  let Q := stokesTrianglePMinusOneMeanZero T
  let A := stokesTriangleMacroPressure T id
  refine hInf X Q A ?_ ?_ p
  · intro q
    exact hlocal T hfront hangle q.val q.property.1
  · intro q
    let a : A := ⟨A.starProjection q.val, A.starProjection_apply_mem q.val⟩
    have ha : a.val ∈ stokesMeanZeroPressure Ω :=
      stokesTriangleMacroPressure_project_meanZero T id ⟨q.val, q.property.2⟩
    obtain ⟨w, hw, hpair⟩ := hcoarse T hfront hangle id a ha
    let z : X := ⟨w.val, stokesTriangleP2Velocity_le_p2Star T hfront w.property⟩
    exact ⟨z, hw, hpair⟩

end

end ElmanSilvesterWathen.Chapter03
