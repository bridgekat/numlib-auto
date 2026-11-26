/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickDiscontinuousAffineUniformInfSup
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesBogovskiiRightInverse

/-! # Mesh-uniform enclosed brick Q₂–P₋₁ stability on a fixed Cartesian box -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

variable (lo hi : Fin 3 → ℝ)

local notation "V" => FlowSpace 3
local notation "D" => axisBox lo hi

set_option maxHeartbeats 1300000 in
-- The domain divergence inverse is fixed once, and all pressure tests are on actual mesh spaces.
/-- **Section 3.3.4** of [elman2014finite]. The enclosed physical brick
Q₂–P₋₁ pair has a mesh-uniform inf–sup constant on a fixed positive-width
Cartesian box, over the fitted tensor grids with a common per-brick aspect
bound. The three cell counts are arbitrary. The pressure gauge is its
physical global volume mean. -/
theorem stokesBrickQ2PMinusOne_uniformInfSup_tensorBox (hbox : ∀ k, lo k < hi k)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ β > 0, ∀ {I : Type*} [Finite I] {M : PoissonBrickMesh D I} {nx ny nz : ℕ}
      (G : StokesBrickTaylorHoodTensorGrid M nx ny nz),
      (∀ i k l, G.width i k ≤ σ * G.width i l) →
      ∀ q : stokesBrickPMinusOneMeanZero M,
        β * ‖q‖ ≤
          ‖(stokesPressureForm D q.val).comp (stokesBrickTaylorHoodVelocity M).subtypeL‖ := by
  let Ω := D
  have hb : Bornology.IsBounded (Ω : Set V) := axisBox_isBounded lo hi
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set V)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let x : V := WithLp.toLp 2 (fun k => (lo k + hi k) / 2)
  have hx : x ∈ (Ω : Set V) := by
    apply mem_axisBox.2
    intro k
    change lo k < (lo k + hi k) / 2 ∧ (lo k + hi k) / 2 < hi k
    constructor <;> linarith only [hbox k]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  obtain ⟨L, hL, R, hR, hright⟩ := exists_stokesDivergenceRightInverse_starShapedBall
    (d := 1) hb hr hball (fun y hy => (convex_axisBox lo hi).starConvex (hball hy))
  obtain ⟨β, hβ, hstable⟩ :=
    stokesBrickQ2PMinusOne_uniformInfSup_of_rightInverse Ω hb (sq_pos_of_pos hσ) hL.le R hR hright
  refine ⟨β, hβ, ?_⟩
  intro I _ M nx ny nz G hshape q
  have hi₀ : Nonempty (StokesBrickFineTensorIndex nx ny nz) := by
    have hc : x ∈ closure (Ω : Set V) := subset_closure hx
    rw [M.partition.closure_eq] at hc
    obtain ⟨i, _⟩ := Set.mem_iUnion.1 hc
    exact ⟨G.cells.symm i⟩
  let _ := hi₀
  obtain ⟨h, hh, hwidth⟩ := G.exists_comparable_widths_of_aspect hσ hshape
  exact hstable G hh hwidth q

end
end ElmanSilvesterWathen.Chapter03
