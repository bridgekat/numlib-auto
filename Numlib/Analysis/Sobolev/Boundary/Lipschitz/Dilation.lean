/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Density.Dilation
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.Atlas

/-!
# Lipschitz boundary charts under positive Euclidean dilation
-/

open EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 1))
local notation "W" => EuclideanSpace ℝ (Fin d)

/-- The positive dilation pulls a Lipschitz domain back to a Lipschitz
domain, preserving the Lipschitz constants of its local graph functions. -/
theorem IsLipschitzDomain.preimage_pos_dilation {Ω : Opens V} {L : ℝ}
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hL : 0 < L) :
    IsLipschitzDomain
      (affinePreimage (EuclideanSpace.dilationEquiv (d := d + 1) hL.ne') 0 Ω : Set V) := by
  let e := EuclideanSpace.dilationEquiv (d := d + 1) hL.ne'
  let Ω' := affinePreimage e 0 Ω
  refine ⟨Ω'.isOpen, ?_⟩
  intro x hx
  have hpre : (Ω' : Set V) = e.toHomeomorph ⁻¹' (Ω : Set V) := by
    ext y
    change e y + 0 ∈ (Ω : Set V) ↔ e y ∈ (Ω : Set V)
    rw [add_zero]
  have hFx : L • x ∈ frontier (Ω : Set V) := by
    rw [hpre, ← e.toHomeomorph.preimage_frontier] at hx
    exact hx
  obtain ⟨r, hr, T, g, ⟨K, hK⟩, hchart⟩ := hΩ.isBoundaryOfClass (L • x) hFx
  let g' (y : W) := L⁻¹ * g (L • y)
  let T' := T.linearIsometryEquiv.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ V (L⁻¹ • T 0))
  have hT (y : V) : T' y = L⁻¹ • T (L • y) := by
    have hy : T (L • y) = L • T.linearIsometryEquiv y + T 0 := by
      simpa only [vadd_eq_add, add_zero, map_smul] using T.map_vadd (0 : V) (L • y)
    change L⁻¹ • T 0 + T.linearIsometryEquiv y = L⁻¹ • T (L • y)
    rw [hy, smul_add, inv_smul_smul₀ hL.ne']
    exact add_comm _ _
  have hg' : LipschitzWith K g' := LipschitzWith.of_dist_le_mul fun y z => calc
    dist (g' y) (g' z) = L⁻¹ * dist (g (L • y)) (g (L • z)) := by
      change dist (L⁻¹ • g (L • y)) (L⁻¹ • g (L • z)) = _
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL)]
    _ ≤ L⁻¹ * (K * dist (L • y) (L • z)) :=
      mul_le_mul_of_nonneg_left (hK.dist_le_mul _ _) (inv_nonneg.2 hL.le)
    _ = K * dist y z := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hL]
      field_simp [hL.ne']
  refine ⟨r / L, div_pos hr hL, T', g', ⟨K, hg'⟩, ?_⟩
  have hball (y : V) : L • y ∈ Metric.ball (L • x) r ↔ y ∈ Metric.ball x (r / L) := by
    simp only [Metric.mem_ball, dist_smul₀, Real.norm_eq_abs, abs_of_pos hL]
    rw [lt_div_iff₀ hL, mul_comm (dist y x)]
  have himage (y : V) : y ∈ (Ω' : Set V) ↔ L • y ∈ (Ω : Set V) := by
    rw [hpre]
    rfl
  have hgraph (y : V) : g' (init (T' y)) < T' y (Fin.last d) ↔
      g (init (T (L • y))) < T (L • y) (Fin.last d) := by
    rw [hT]
    have hi : init (L⁻¹ • T (L • y)) = L⁻¹ • init (T (L • y)) := by
      apply PiLp.ext
      intro i
      rfl
    rw [hi]
    change L⁻¹ * g (L • (L⁻¹ • init (T (L • y)))) < L⁻¹ * T (L • y) (Fin.last d) ↔ _
    rw [smul_inv_smul₀ hL.ne', mul_lt_mul_iff_of_pos_left (inv_pos.2 hL)]
  ext y
  have hc := Set.ext_iff.1 hchart (L • y)
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [← hball, himage, hgraph]
  exact hc

/-- The preimage of a bounded set under a positive dilation remains bounded. -/
theorem EuclideanSpace.isBounded_affinePreimage_dilation {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {L : ℝ} (hL : 0 < L)
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Bornology.IsBounded
      (affinePreimage (EuclideanSpace.dilationEquiv (d := n) hL.ne') 0 Ω :
        Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨r, hr⟩ := hb.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (r := r / L)).subset ?_
  intro x hx
  have h : L • x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    change (EuclideanSpace.dilationEquiv hL.ne' x + 0) ∈
      (Ω : Set (EuclideanSpace ℝ (Fin n))) at hx
    simpa only [EuclideanSpace.dilationEquiv_apply, add_zero] using hx
  have hxball := Metric.mem_ball.mp (hr h)
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hL] at hxball
  rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hL, mul_comm]
  exact hxball

end
