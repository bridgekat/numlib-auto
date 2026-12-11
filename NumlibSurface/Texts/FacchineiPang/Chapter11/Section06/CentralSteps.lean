/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Centering

/-!
# Local step tests for the Ralph–Wright method
-/

open Set Filter Metric Complementarity.InteriorPoint
open scoped Topology

namespace FacchineiPang.Chapter11

variable {ι Z W : Type*} [Fintype ι]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]

local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z

/-- Lemma 11.6.2 of [facchinei2003finite]. With a strictly looser central
neighborhood, continuity permits sufficiently short steps in any fixed
direction, including the fast Newton direction. -/
theorem lemma_11_6_2 [Nonempty ι] {H : E → W} {p : E} (d : E)
    (hH : ContinuousAt H p) {δ η δ' η' : ℝ} (hp : InCentralNeighborhood H δ η p)
    (hδ : δ' < δ) (hη : η < η') :
    ∃ b ∈ Ioc (0 : ℝ) 1, ∀ τ ∈ Icc 0 b, InCentralNeighborhood H δ' η' (p + τ • d) := by
  let q (τ : ℝ) := p + τ • d
  have hq : Continuous q := continuous_const.add (continuous_id.smul continuous_const)
  have hq0 : q 0 = p := by simp [q]
  have hqt : Tendsto q (𝓝 0) (𝓝 p) := hq0 ▸ hq.tendsto 0
  have hz : 0 < averageComplementarity p := averageComplementarity_pos hp.1
  have hI : ∀ᶠ τ in 𝓝 (0 : ℝ), q τ ∈ interior (domain ι Z) :=
    hqt.eventually (isOpen_interior.mem_nhds hp.1)
  have havg : Continuous (fun τ => averageComplementarity (q τ)) :=
    continuous_averageComplementarity.comp hq
  have hxy (i : ι) : Continuous (fun τ => (q τ).1 i * (q τ).2.1 i) :=
    ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp (continuous_fst.comp hq)).mul
      ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp
        (continuous_fst.comp (continuous_snd.comp hq)))
  have hevent₁ : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i,
      δ' * averageComplementarity (q τ) ≤ (q τ).1 i * (q τ).2.1 i := by
    apply eventually_all.mpr
    intro i
    have hh : δ' * averageComplementarity (q 0) < (q 0).1 i * (q 0).2.1 i := by
      rw [hq0]
      exact (mul_lt_mul_of_pos_right hδ hz).trans_le (hp.2.1 i)
    exact ((continuous_const.mul havg).continuousAt.eventually_lt
      (hxy i).continuousAt hh).mono (fun _ h => h.le)
  have hevent₂ : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖H (q τ)‖ ≤ η' * averageComplementarity (q τ) := by
    have hh : ‖H (q 0)‖ < η' * averageComplementarity (q 0) := by
      rw [hq0]
      exact (hp.2.2).trans_lt (mul_lt_mul_of_pos_right hη hz)
    exact ((hH.comp_of_eq hq.continuousAt hq0).norm.eventually_lt
      (continuous_const.mul havg).continuousAt hh).mono (fun _ h => h.le)
  have hmem : {τ : ℝ | InCentralNeighborhood H δ' η' (q τ)} ∈ 𝓝 (0 : ℝ) :=
    hI.and (hevent₁.and hevent₂)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let b := min 1 (ε / 2)
  refine ⟨b, ⟨lt_min one_pos (half_pos hε), min_le_left _ _⟩, fun τ hτ => hball ?_⟩
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hτ.1]
  exact (hτ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hε)

/-- Counterexample to the uniform residual factor in the printed
Lemma 11.6.1 of [facchinei2003finite]. At the positive point `(1, 1)`,
the augmented map has distinct derivative rows `(1, 1)` and `(1, 2)`.
The centered Newton direction with parameter one half is `(-1, 1/2)`.
It creates a strictly positive residual for every positive step. -/
theorem counterexample_11_6_1_uniform_eta :
    let H : ℝ × ℝ → ℝ := fun p => p.1 + p.2 ^ 2 - 2
    let G : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * p.2, H p)
    let p : ℝ × ℝ := (1, 1)
    let d : ℝ × ℝ := (-1, 1 / 2)
    Function.Injective (fderiv ℝ G p) ∧
      G p + fderiv ℝ G p d = ((1 / 2 : ℝ), 0) ∧
      H p = 0 ∧ ∀ b > (0 : ℝ), ∃ η ∈ Ioo (0 : ℝ) 1, ∃ τ ∈ Ioc (0 : ℝ) b,
        η * (p + τ • d).1 * (p + τ • d).2 < ‖H (p + τ • d)‖ := by
  dsimp only
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  let J := (P + Q).prod (P + (2 : ℝ) • Q)
  let G (u : ℝ × ℝ) := (u.1 * u.2, u.1 + u.2 ^ 2 - 2)
  have hJ : HasFDerivAt G J (1, 1) := by
    have hp := P.hasFDerivAt (x := (1, 1))
    have hq := Q.hasFDerivAt (x := (1, 1))
    have h₁ : HasFDerivAt (fun u : ℝ × ℝ => u.1 * u.2) (P + Q) (1, 1) := by
      change HasFDerivAt (⇑P * ⇑Q) (P + Q) (1, 1)
      simpa [P, Q, add_comm] using hp.mul hq
    have h₂ : HasFDerivAt (fun u : ℝ × ℝ => u.1 + u.2 ^ 2 - 2) (P + (2 : ℝ) • Q) (1, 1) := by
      simpa [P, Q] using (hp.add (hq.pow 2)).sub_const 2
    exact h₁.prodMk h₂
  change Function.Injective (fderiv ℝ G (1, 1)) ∧ _
  rw [hJ.fderiv]
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · intro u v he
    simp only [J, P, Q, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext (by dsimp at h₁ h₂; linarith) (by dsimp at h₁ h₂; linarith)
  · norm_num [J, P, Q, Prod.mk_add_mk]
  · intro b hb
    let τ := min b 1
    let η := τ ^ 2 / 8
    have ht : 0 < τ := lt_min hb one_pos
    have ht' : τ ≤ 1 := min_le_right _ _
    have he : 0 < η := div_pos (sq_pos_of_pos ht) (by norm_num)
    have he' : η < 1 := by
      dsimp [η]
      nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht'), ht']
    refine ⟨η, ⟨he, he'⟩, τ, ⟨ht, min_le_left _ _⟩, ?_⟩
    have h₁ : (((1, 1) : ℝ × ℝ) + τ • (-1, 1 / 2)).1 = 1 - τ := by
      change 1 + τ * (-1) = 1 - τ
      ring
    have h₂ : (((1, 1) : ℝ × ℝ) + τ • (-1, 1 / 2)).2 = 1 + τ / 2 := by
      change 1 + τ * (1 / 2) = 1 + τ / 2
      ring
    rw [h₁, h₂, Real.norm_eq_abs]
    have hr : 1 - τ + (1 + τ / 2) ^ 2 - 2 = τ ^ 2 / 4 := by ring
    rw [hr, abs_of_nonneg (by positivity)]
    have hμ : (1 - τ) * (1 + τ / 2) ≤ 1 := by nlinarith only [ht, sq_nonneg τ]
    have hbound := mul_le_mul_of_nonneg_left hμ he.le
    dsimp [η] at hbound ⊢
    nlinarith only [hbound, sq_pos_of_pos ht]

end FacchineiPang.Chapter11
