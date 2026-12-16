/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section04.Iteration

/-!
# Ye, Section 5.4: Lemma 5.15

Lemma 5.15 of [ye1997interior] bounds the step of Algorithm 5.2 from below when the products of the
Newton direction are small: $\bar\alpha \ge \min\{1, \gamma(1 - \eta)\mu/C, \gamma\mu n/C\}$ if
$|(d_x)_j(d_s)_j - \eta d_x^Td_s/n| \le C$ and $|d_x^Td_s| \le C$. This module proves it under the
additional condition $d_x^Td_s \le 0$.

## Main results

* Lemma 5.15, `Ye.lemma_5_15`: every step below the bound is admissible.
* `Ye.lemma_5_15_maximal`: the greatest admissible step satisfies the bound.

## Deviations from the source

* **Lemma 5.15** (correction). The bound needs $d_x^Td_s \le 0$, which is added. See `Ye.lemma_5_15`
  and `Ye.lemma_5_15_counterexample`.
-/

namespace Ye

open Matrix Set

private theorem affine_pos_of_nonvanishing {x d α : ℝ} (hx : 0 < x)
    (hα : 0 ≤ α) (h : ∀ t ∈ Icc 0 α, x + t * d ≠ 0) :
    0 < x + α * d := by
  by_contra hn
  have hle := le_of_not_gt hn
  have hd : d < 0 := by
    by_contra hd
    have h := mul_nonneg hα (le_of_not_gt hd)
    linarith only [hx, hle, h]
  have ht : x / (-d) ∈ Icc 0 α :=
    ⟨div_nonneg hx.le (neg_nonneg.mpr hd.le),
      (div_le_iff₀ (neg_pos.mpr hd)).mpr (by linarith only [hle])⟩
  apply h _ ht
  field_simp [hd.ne]
  ring

private theorem affineResidual_norm_le {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) {a g h G : ℝ} (ha : 0 ≤ a) (hG : 0 < G) (hgh : a * g ≤ h)
    (hu : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ ≤
      (g / G) * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖) :
    ‖(WithLp.toLp 2 (a • u) : EuclideanSpace ℝ ι)‖ ≤
      (h / G) * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  calc
    _ ≤ a * ((g / G) * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖) :=
      mul_le_mul_of_nonneg_left hu ha
    _ = (a * g / G) * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hgh hG.le) (norm_nonneg _)

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Lemma 5.15** of [ye1997interior], with the sign needed by the printed
gap envelope. Every nonnegative parameter strictly below the displayed
bound is admissible. This keeps the strict-neighborhood endpoint separate
from the step-size lower bound.

**Correction.** The source assumes only $|(d_x)_j(d_s)_j - \eta d_x^Td_s/n| \le \eta$ and
$|d_x^Td_s| \le \eta$. The printed gap envelope holds at a positive step exactly when
$d_x^Td_s \le 0$ (`Ye.infeasibleInteriorTrial_gapEnvelope_iff`), and
`Ye.lemma_5_15_counterexample` shows that the printed lower bound on $\bar\alpha$ fails
without this sign condition, which is added here. The source uses the letter $\eta$ both for
the neighborhood parameter and for the bound $C$ on the cross terms; the two are separate
here. For the corrected envelope the lemma is `Ye.correctedInfeasibleStep_admissible`. -/
theorem lemma_5_15 [Nonempty n] {P : LinearProgram m n}
    {ρ η γ C α : ℝ} (hρ : 0 < ρ) (hη : η ∈ Ioo 0 1) (_hγ : 0 < γ) (hC : 0 < C)
    {q : InfeasibleInteriorState m n} {d : (n → ℝ) × ((m → ℝ) × (n → ℝ))}
    (hq : (q.x, (q.y, q.s)) ∈ infeasibleStartingNeighborhood P
      (fun _ ↦ ρ) (0, fun _ ↦ ρ) η)
    (hd : infeasibleInteriorNewtonSystem P q γ d)
    (hlocal : ∀ j, |d.1 j * d.2.2 j - η * (d.1 ⬝ᵥ d.2.2) / Fintype.card n| ≤ C)
    (hcross : |d.1 ⬝ᵥ d.2.2| ≤ C) (hsign : d.1 ⬝ᵥ d.2.2 ≤ 0)
    (hα : 0 ≤ α)
    (hα' : let μ := (q.x ⬝ᵥ q.s) / Fintype.card n
      α < min 1 (min (γ * (1 - η) * μ / C) (γ * μ * Fintype.card n / C))) :
    α ∈ infeasibleInteriorAdmissible P ρ η γ q d := by
  let N : ℝ := Fintype.card n
  let g := q.x ⬝ᵥ q.s
  let μ := g / N
  let c := d.1 ⬝ᵥ d.2.2
  let r := infeasibleInteriorTrial q d
  have hN : 0 < N := by positivity
  have hg : 0 < g := Finset.sum_pos (fun j _ ↦ mul_pos (hq.1 j) (hq.2.1 j)) Finset.univ_nonempty
  have hμ : 0 < μ := div_pos hg hN
  have hμN : μ * N = g := div_mul_cancel₀ _ hN.ne'
  change α < min 1 (min (γ * (1 - η) * μ / C) (γ * μ * N / C)) at hα'
  have ha₁ : α < 1 := hα'.trans_le (min_le_left _ _)
  have ha₂ : α * C ≤ γ * (1 - η) * μ := (le_div_iff₀ hC).mp
    (hα'.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha₃ : α * C ≤ γ * g := by
    have hα₃ := (le_div_iff₀ hC).mp
      (hα'.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [mul_assoc, hμN] at hα₃
  have hgap (t : ℝ) (ht : t ∈ Icc 0 α) : (1 - t) * g ≤ (r t).x ⬝ᵥ (r t).s := by
    have htC := (mul_le_mul_of_nonneg_right ht.2 hC.le).trans ha₃
    have hbound := mul_le_mul_of_nonneg_left htC ht.1
    have hcross' : -C ≤ c := (abs_le.mp hcross).1
    have hc := mul_le_mul_of_nonneg_left hcross' (sq_nonneg t)
    rw [infeasibleInteriorTrial_gap hd t]
    change (1 - t) * g ≤ (1 - t * (1 - γ)) * g + t ^ 2 * c
    nlinarith only [hbound, hc]
  have hprod (t : ℝ) (ht : t ∈ Icc 0 α) (j : n) :
      η * (((r t).x ⬝ᵥ (r t).s) / N) ≤ (r t).x j * (r t).s j := by
    have hμt : ((r t).x ⬝ᵥ (r t).s) / N = (1 - t * (1 - γ)) * μ + t ^ 2 * (c / N) := by
      rw [infeasibleInteriorTrial_gap hd t]
      unfold μ g c N
      ring
    have hlocal' : -C ≤ d.1 j * d.2.2 j - η * c / N := (abs_le.mp (hlocal j)).1
    have hquadratic := mul_le_mul_of_nonneg_left hlocal' (sq_nonneg t)
    have htC := (mul_le_mul_of_nonneg_right ht.2 hC.le).trans ha₂
    have hgain := mul_le_mul_of_nonneg_left htC ht.1
    have hprev := mul_nonneg (sub_nonneg.mpr (ht.2.trans ha₁.le))
      (sub_nonneg.mpr (hq.2.2.1 j))
    change 0 ≤ (1 - t) * (q.x j * q.s j - η * μ) at hprev
    have hlin := hd.2.2 j
    change q.x j * d.2.2 j + q.s j * d.1 j = γ * μ - q.x j * q.s j at hlin
    have hlin' := congrArg (t * ·) hlin
    rw [hμt]
    change η * ((1 - t * (1 - γ)) * μ + t ^ 2 * (c / N)) ≤
      (q.x j + t * d.1 j) * (q.s j + t * d.2.2 j)
    have hmore : 0 ≤ t * (γ * (1 - η) * μ) +
        t ^ 2 * (d.1 j * d.2.2 j - η * c / N) := by
      nlinarith only [hquadratic, hgain]
    apply sub_nonneg.mp
    have he :
        (q.x j + t * d.1 j) * (q.s j + t * d.2.2 j) -
          η * ((1 - t * (1 - γ)) * μ + t ^ 2 * (c / N)) =
            (1 - t) * (q.x j * q.s j - η * μ) +
              (t * (γ * (1 - η) * μ) + t ^ 2 * (d.1 j * d.2.2 j - η * c / N)) := by
      simp only [div_eq_mul_inv]
      linear_combination hlin'
    rw [he]
    exact add_nonneg hprev hmore
  have hprodpos (t : ℝ) (ht : t ∈ Icc 0 α) (j : n) :
      0 < (r t).x j * (r t).s j := by
    have hpos := (mul_pos (sub_pos.mpr (ht.2.trans_lt ha₁)) hg).trans_le (hgap t ht)
    exact (mul_pos hη.1 (div_pos hpos hN)).trans_le (hprod t ht j)
  refine ⟨⟨hα, ha₁.le⟩, fun t ht ↦ ?_⟩
  constructor
  · have hpr (j : n) : 0 < (r t).x j := by
      apply affine_pos_of_nonvanishing (hq.1 j) ht.1
      intro s hs he
      have hp := hprodpos s ⟨hs.1, hs.2.trans ht.2⟩ j
      change (r s).x j = 0 at he
      rw [he, zero_mul] at hp
      exact (lt_irrefl _ hp)
    have hdu (j : n) : 0 < (r t).s j := by
      apply affine_pos_of_nonvanishing (hq.2.1 j) ht.1
      intro s hs he
      have hp := hprodpos s ⟨hs.1, hs.2.trans ht.2⟩ j
      change (r s).s j = 0 at he
      rw [he, mul_zero] at hp
      exact (lt_irrefl _ hp)
    have hG₀ : 0 < (fun _ : n ↦ ρ) ⬝ᵥ (fun _ : n ↦ ρ) :=
      Finset.sum_pos (fun _ _ ↦ mul_pos hρ hρ) Finset.univ_nonempty
    obtain ⟨heP, heD⟩ := infeasibleInteriorTrial_residuals hd t
    refine ⟨hpr, hdu, hprod t ht, ?_, ?_⟩
    · rw [heP]
      exact affineResidual_norm_le _ _ (sub_nonneg.mpr (ht.2.trans ha₁.le)) hG₀
        (hgap t ht) hq.2.2.2.1
    · rw [heD]
      exact affineResidual_norm_le _ _ (sub_nonneg.mpr (ht.2.trans ha₁.le)) hG₀
        (hgap t ht) hq.2.2.2.2
  · rw [infeasibleInteriorTrial_gap hd t]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hsign)

/-- The printed lower bound holds for every greatest admissible parameter
when the absolute bounds and the cross-term sign condition hold. -/
theorem lemma_5_15_maximal [Nonempty n] {P : LinearProgram m n}
    {ρ η γ C t : ℝ} (hρ : 0 < ρ) (hη : η ∈ Ioo 0 1) (hγ : 0 < γ) (hC : 0 < C)
    {q : InfeasibleInteriorState m n} {d : (n → ℝ) × ((m → ℝ) × (n → ℝ))}
    (hq : (q.x, (q.y, q.s)) ∈ infeasibleStartingNeighborhood P
      (fun _ ↦ ρ) (0, fun _ ↦ ρ) η)
    (hd : infeasibleInteriorNewtonSystem P q γ d)
    (hlocal : ∀ j, |d.1 j * d.2.2 j - η * (d.1 ⬝ᵥ d.2.2) / Fintype.card n| ≤ C)
    (hcross : |d.1 ⬝ᵥ d.2.2| ≤ C) (hsign : d.1 ⬝ᵥ d.2.2 ≤ 0)
    (ht : IsGreatest (infeasibleInteriorAdmissible P ρ η γ q d) t) :
    let μ := (q.x ⬝ᵥ q.s) / Fintype.card n
    min 1 (min (γ * (1 - η) * μ / C) (γ * μ * Fintype.card n / C)) ≤ t := by
  let μ := (q.x ⬝ᵥ q.s) / (Fintype.card n : ℝ)
  let β := min 1 (min (γ * (1 - η) * μ / C) (γ * μ * Fintype.card n / C))
  change β ≤ t
  by_contra h
  have ht₀ : 0 ≤ t := ht.1.1.1
  have hlt : t < β := lt_of_not_ge h
  let a := (t + β) / 2
  have ha₀ : 0 ≤ a := by dsimp [a]; linarith only [ht₀, hlt]
  have haβ : a < β := by dsimp [a]; linarith only [hlt]
  have hadm := lemma_5_15 hρ hη hγ hC hq hd hlocal hcross hsign ha₀ haβ
  have hale : a ≤ t := ht.2 hadm
  dsimp [a] at hale
  linarith only [hale, hlt]

end Ye
