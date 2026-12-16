/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseLcpProbe
import NumlibSurface.Texts.Ye.Chapter09.Section03.IterationBudget

/-!
# Ye, Section 9.3.3: The counted strict-feasible LCP run

The dense probe drives the two source stopping tests and reproduces
the actual projected GLCP iteration with an empty third block.

## Deviations from the source

* **Corollary 9.25** (reading). The real arithmetic is counted from a supplied strictly feasible
  start. See `Ye.corollary_9_25_interior_arithmetic`.
-/

open Matrix WithLp

namespace Ye

/-- **Corollary 9.25** of [ye1997interior]. Stop at the first successful
absolute gap or small projected norm test during the probe horizon. -/
noncomputable def lcpDenseStationarityRun {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ρ ε : ℝ) :
    ℕ → ((Fin n → ℝ) × (Fin n → ℝ)) →
      Option (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) × ℕ
  | 0, _ => (none, 0)
  | fuel + 1, p =>
    let out := lcpDensePotentialProbe M p ρ
    match out.1 with
    | none => (none, out.2)
    | some v =>
      if v.gap < ε ∨ v.projectedNormSq < 1 then (some (p, v.multiplier), out.2)
      else
        let later := lcpDenseStationarityRun M ρ ε fuel v.next
        (later.1, out.2 + later.2)

/-- **Corollary 9.25** of [ye1997interior]. The probe horizon times the
per-probe bound controls the actual arithmetic work of the stopping loop. -/
theorem lcpDenseStationarityRun_operations_le {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (ρ ε : ℝ) (fuel : ℕ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    (lcpDenseStationarityRun M ρ ε fuel p).2 ≤ fuel * (70 * n ^ 3) := by
  induction fuel generalizing p with
  | zero => simp [lcpDenseStationarityRun]
  | succ fuel ih =>
    have hc := lcpDensePotentialProbe_operations_le hn M p ρ
    rw [lcpDenseStationarityRun]
    dsimp only
    cases hv : (lcpDensePotentialProbe M p ρ).1 with
    | none =>
      simpa only [hv, Nat.succ_mul] using hc.trans (Nat.le_add_left _ _)
    | some v =>
      change (if v.gap < ε ∨ v.projectedNormSq < 1 then
        (some (p, v.multiplier), (lcpDensePotentialProbe M p ρ).2)
        else
          let later := lcpDenseStationarityRun M ρ ε fuel v.next
          (later.1, (lcpDensePotentialProbe M p ρ).2 + later.2)).2 ≤ _
      split
      · simpa only [Nat.succ_mul] using hc.trans (Nat.le_add_left _ _)
      · rw [Nat.succ_mul, add_comm (fuel * _)]
        exact Nat.add_le_add hc (ih v.next)

private theorem lcpDenseStationarityRun_of_prefix {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (ρ ε : ℝ)
    (p : ℕ → (Fin n → ℝ) × (Fin n → ℝ)) (v : ℕ → LcpDensePotentialProbeResult n)
    (k fuel : ℕ) (hf : k < fuel)
    (hprobe : ∀ j ≤ k, (lcpDensePotentialProbe M (p j) ρ).1 = some (v j))
    (hnext : ∀ j < k, (v j).next = p (j + 1))
    (hprev : ∀ j < k, ¬ ((v j).gap < ε ∨ (v j).projectedNormSq < 1))
    (hstop : (v k).gap < ε ∨ (v k).projectedNormSq < 1) :
    (lcpDenseStationarityRun M ρ ε fuel (p 0)).1 = some (p k, (v k).multiplier) := by
  induction k generalizing fuel p v with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel => simp only [lcpDenseStationarityRun, hprobe 0 le_rfl, ite_eq_left hstop]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hz : 0 < k + 1 := Nat.zero_lt_succ _
      simp only [lcpDenseStationarityRun, hprobe 0 hz.le, ite_eq_right (hprev 0 hz), hnext 0 hz]
      exact ih (fun j ↦ p (j + 1)) (fun j ↦ v (j + 1)) fuel (by omega)
        (fun j hj ↦ hprobe (j + 1) (by omega)) (fun j hj ↦ hnext (j + 1) (by omega))
        (fun j hj ↦ hprev (j + 1) (by omega)) hstop

/-- **Corollary 9.25** of [ye1997interior]. The coefficient for the
two-block LCP specialization of Theorem 9.23. -/
noncomputable def lcpApproxStationarityParameter (n : ℕ) (ε : ℝ) : ℝ :=
  (2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ))) / ε - (n : ℝ)

private theorem lcpPotentialPoint_eq_from_glcp {n : ℕ} (z : GlcpPotentialPoint (Fin n) PEmpty.{1}) :
    lcpPotentialPoint (z.1, z.2.1) = z := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact Subsingleton.elim _ _

/-- **Corollary 9.25** of [ye1997interior], strict-feasible arithmetic claim. Given a strictly
feasible starting pair, the dense two-test algorithm obtains the absolute gap or relative KKT
guarantee in the displayed polynomial real-arithmetic budget.

**Reading.** The source states a fully polynomial-time approximation scheme without a computational
model. This declaration counts real arithmetic operations, assumes a supplied strictly feasible
start whose potential exceeds $n \log n$ by at most $\sigma$, and keeps the absolute gap test and
the relative KKT test as separate exits. The binary cost model is in
`Ye.corollary_9_25_bit_complexity`. -/
theorem corollary_9_25_interior_arithmetic {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} {p₀ : (Fin n → ℝ) × (Fin n → ℝ)}
    {ε σ : ℝ} (hp₀ : p₀ ∈ lcpPotentialInterior M q) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hσ : 0 ≤ σ)
    (hstart : glcpPotential (lcpApproxStationarityParameter n ε) (lcpPotentialPoint p₀) ≤
      (n : ℝ) * Real.log n + σ) :
    let ρ := lcpApproxStationarityParameter n ε
    let fuel := glcpPotentialIterationBound (lcpPotentialPoint p₀) ρ 1 ε + 1
    let out := lcpDenseStationarityRun M ρ ε fuel p₀
    ∃ p π, out.1 = some (p, π) ∧ p ∈ lcpPotentialInterior M q ∧
      (p.1 ⬝ᵥ p.2 < ε ∨ IsApproxGlcpKKTPoint M (-1) (0 : Matrix (Fin n) PEmpty.{1} ℝ)
        (-q) (lcpPotentialPoint p) (-π) ε) ∧
      (out.2 : ℝ) ≤ (70 * (n : ℝ) ^ 3) *
        (3 + 64 * (n : ℝ) ^ 2 * (1 / ε) ^ 3 + 16 * (n : ℝ) * (1 / ε) * σ) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let N : ℝ := n
  let t := 1 / ε
  let ν := (2 * N + Real.sqrt (2 * N)) / ε
  let ρ := lcpApproxStationarityParameter n ε
  let start := lcpPotentialPoint p₀
  let K := glcpPotentialIterationBound start ρ 1 ε
  let fuel := K + 1
  let Q := glcpPotentialIterate M (-1) (0 : Matrix (Fin n) PEmpty.{1} ℝ) start ρ
  let p := fun j ↦ ((Q j).1, (Q j).2.1)
  let r := fun j ↦ ‖(toLp 2 (lcpScaledGradient M (p j) ρ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n ⊕ PEmpty.{1}))‖
  let v := fun j ↦ (⟨lcpPotentialMultiplier M (p j) ρ, (p j).1 ⬝ᵥ (p j).2, (r j) ^ 2,
    lcpPotentialStep M (p j) ρ⟩ : LcpDensePotentialProbeResult n)
  have hN : 1 ≤ N := by change 1 ≤ (n : ℝ); exact_mod_cast hn
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have hparam : N + ρ = ν := by dsimp [ρ, lcpApproxStationarityParameter, ν, N]; ring
  have ht : 1 ≤ t := (one_le_div hε).2 hε₁
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hνlb : 2 * N ≤ ν := by
    apply (le_div_iff₀ hε).2
    have h := mul_le_mul_of_nonneg_left hε₁ (by positivity : 0 ≤ 2 * N)
    linarith only [h, Real.sqrt_nonneg (2 * N)]
  have hν : 0 < N + ρ := by linarith only [hN, hparam, hνlb]
  have hρ : 0 < ρ := by linarith only [hN, hνlb, hparam]
  have hstart' : glcpInteriorStart M (-1) (0 : Matrix (Fin n) PEmpty.{1} ℝ) (-q) start :=
    lcpPotentialInterior_iff_glcp.mp hp₀
  have hfree : glcpFreeBlockBound M (-1) (0 : Matrix (Fin n) PEmpty.{1} ℝ) (-q) 1 :=
    fun _ _ j ↦ PEmpty.elim j
  have hν' : 0 < (Fintype.card (Fin n) : ℝ) + ρ := by simpa only [Fintype.card_fin] using hν
  obtain ⟨k, hk, hstop, hprev⟩ := glcpPotentialIterate_stops hstart' hfree hρ hε
  have hI (j : ℕ) := glcpPotentialIterate_interior hstart' hν'.le j
  have hpack (j : ℕ) : lcpPotentialPoint (p j) = Q j := lcpPotentialPoint_eq_from_glcp (Q j)
  have hnorm (j : ℕ) : r j =
      ‖(toLp 2 (glcpPotentialProjectedGradient M (-1) 0 (Q j) ρ) :
        EuclideanSpace ℝ (Fin n ⊕ Fin n ⊕ PEmpty.{1}))‖ := by
    dsimp only [r, lcpScaledGradient]
    rw [hpack j]
  have hp (j : ℕ) : p j ∈ lcpPotentialInterior M q :=
    lcpPotentialInterior_iff_glcp.mpr (hpack j ▸ hI j)
  have hprobe (j : ℕ) : (lcpDensePotentialProbe M (p j) ρ).1 = some (v j) :=
    lcpDensePotentialProbe_eq hn M (p j) ρ (hp j).2.1 (hp j).2.2 hν
  have hnext (j : ℕ) : (v j).next = p (j + 1) := by
    change lcpPotentialStep M (p j) ρ = _
    unfold lcpPotentialStep
    rw [hpack j]
    rfl
  have hsmall (j : ℕ) : (v j).projectedNormSq < 1 ↔ r j < 1 := by
    have hr : 0 ≤ r j := norm_nonneg _
    change r j ^ 2 < 1 ↔ r j < 1
    constructor
    · intro h
      by_contra! h'
      nlinarith only [h, h', sq_nonneg (r j - 1)]
    · intro h
      have hh := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg zero_lt_one hr)
      nlinarith only [hh]
  have hstop' : (v k).gap < ε ∨ (v k).projectedNormSq < 1 :=
    hstop.imp id fun h ↦ (hsmall k).2 ((hnorm k).symm ▸ h)
  have hprev' (j : ℕ) (hj : j < k) : ¬ ((v j).gap < ε ∨ (v j).projectedNormSq < 1) := by
    have hj' := hprev j hj
    have hbad : ¬ r j < 1 := by
      rw [hnorm j]
      exact hj'.2
    exact fun h ↦ h.elim (not_lt.mpr hj'.1) (fun hs ↦ hbad ((hsmall j).1 hs))
  have hout := lcpDenseStationarityRun_of_prefix M ρ ε p v k fuel (Nat.lt_succ_of_le hk)
    (fun j _ ↦ hprobe j) (fun j _ ↦ hnext j) hprev' hstop'
  refine ⟨p k, (v k).multiplier, hout, hp k, ?_, ?_⟩
  · rcases hstop with hgap | hs
    · exact Or.inl hgap
    · right
      obtain ⟨hw₁, hw₂, hw₃, _, hupper⟩ := lemma_9_22 (hI k) hν' hs
      let π := glcpPotentialMultiplier M (-1) (0 : Matrix (Fin n) PEmpty.{1} ℝ) (Q k) ρ
      have heq : -(v k).multiplier = π := by
        change -lcpPotentialMultiplier M (p k) ρ = _
        simp only [lcpPotentialMultiplier, neg_neg, hpack k, π]
      have hratio : (2 * N + Real.sqrt (2 * N)) / (N + ρ) = ε := by
        rw [hparam]
        dsimp only [ν]
        field_simp
      have hΔ : 0 < glcpObjective (Q k) := glcpObjective_pos (hI k).2.1 (hI k).2.2.1
      have hgap : glcpLinearizedGap M (-1) 0 (Q k) π < ε * glcpObjective (Q k) := by
        simpa only [π, N, Fintype.card_fin, Fintype.card_pempty, Nat.cast_zero, add_zero, hratio]
          using hupper
      rw [hpack k, heq]
      exact ⟨(hI k).1, fun i ↦ (hw₁ i).le, fun i ↦ (hw₂ i).le, fun i ↦ (hw₃ i).le,
        hΔ, (div_lt_iff₀ hΔ).2 hgap |>.le⟩
  · have hsq : Real.sqrt (2 * N) ≤ 2 * N :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        nlinarith only [hN, mul_nonneg hN₀ (sub_nonneg.2 hN)]⟩
    have hνub : ν ≤ 4 * N * t := by
      change (2 * N + Real.sqrt (2 * N)) / ε ≤ _
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (by linarith only [hsq]) ht₀
    have hν₀ : 0 ≤ ν := by linarith only [hνlb, hN₀]
    have hL : 0 ≤ Real.log t := Real.log_nonneg ht
    have hLt : Real.log t ≤ t := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ht)).trans
      (sub_le_self _ zero_le_one)
    have hν₂ : 2 ≤ (Fintype.card (Fin n) : ℝ) + ρ := by
      rw [Fintype.card_fin]
      linarith only [hN, hνlb, hparam]
    have hstart'' : glcpPotential ρ start ≤ (Fintype.card (Fin n) : ℝ) *
        Real.log (Fintype.card (Fin n)) + σ := by simpa only [Fintype.card_fin] using hstart
    have hcoeff : (n : ℝ) + ρ = ν := hparam
    have hK : (K : ℝ) ≤ 2 + 4 * ν ^ 2 * Real.log t + 4 * ν * σ := by
      simpa only [Fintype.card_fin, Fintype.card_pempty, Nat.cast_zero, zero_mul, add_zero, hcoeff]
        using theorem_9_23_iteration_bound hρ.le (R := 1) le_rfl hε hε₁ hσ hν₂ hstart''
    have hV : ν ^ 2 * Real.log t ≤ (4 * N * t) ^ 2 * t := by gcongr
    have hW := mul_le_mul_of_nonneg_right hνub hσ
    have hFuel : (fuel : ℝ) ≤ 3 + 64 * N ^ 2 * t ^ 3 + 16 * N * t * σ := by
      change ((K + 1 : ℕ) : ℝ) ≤ _
      push_cast
      nlinarith only [hK, hV, hW]
    have hcost := lcpDenseStationarityRun_operations_le hn M ρ ε fuel p₀
    have hcast : ((lcpDenseStationarityRun M ρ ε fuel p₀).2 : ℝ) ≤
        (fuel : ℝ) * (70 * N ^ 3) := by
      change _ ≤ (fuel : ℝ) * (70 * (n : ℝ) ^ 3)
      exact_mod_cast hcost
    exact hcast.trans (by
      rw [mul_comm (fuel : ℝ)]
      exact mul_le_mul_of_nonneg_left hFuel (by positivity))

end Ye
