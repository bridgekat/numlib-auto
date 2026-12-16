/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section02.DenseNormalSolve

/-!
# Ye, Section 9.3.3: The counted projected step for the LCP specialization

The probe forms both projected blocks using one normal solve.
The real arithmetic model counts square roots and comparisons as unit
operations. The count covers the zero-norm guard and the two stopping tests.
-/

open Matrix WithLp

namespace Ye

/-- The dense LCP probe returns the multiplier, squared projected norm,
and proposed update. The multiplier uses the LCP sign convention. -/
structure LcpDensePotentialProbeResult (n : ℕ) where
  /-- Equality multiplier from the normal solve. -/
  multiplier : Fin n → ℝ
  /-- Current complementarity gap. -/
  gap : ℝ
  /-- Squared norm for the small projection test. -/
  projectedNormSq : ℝ
  /-- Next primal and slack coordinates. -/
  next : (Fin n → ℝ) × (Fin n → ℝ)

/-- **Corollary 9.25** of [ye1997interior], per-step arithmetic.
The counted probe computes the actual scaled residual and update from
one dense solve. -/
noncomputable def lcpDensePotentialProbe {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) (ρ : ℝ) : Option (LcpDensePotentialProbeResult n) × ℕ :=
  let out := lcpDensePotentialMultiplier M p ρ
  let ν := (n : ℝ) + ρ
  let Δ := p.1 ⬝ᵥ p.2
  let r := out.1.map fun π ↦
    let e := Mᵀ *ᵥ π
    let c := ν / Δ
    let a := fun i ↦ c * (p.1 i * (p.2 i + e i)) - 1
    let b := fun i ↦ c * (p.2 i * (p.1 i - π i)) - 1
    let sq := (∑ i, a i ^ 2) + ∑ i, b i ^ 2
    let G := Real.sqrt sq
    let α := min (G / (ν + 2)) (1 / (ν + 2))
    let t := if G = 0 then 0 else -α / G
    ⟨π, Δ, sq, (fun i ↦ p.1 i * (1 + t * a i), fun i ↦ p.2 i * (1 + t * b i))⟩
  (r, out.2 + (2 * n ^ 2 + 24 * n + 16))

/-- **Corollary 9.25** of [ye1997interior]. The dense probe agrees with
the projected-gradient algorithm on the multiplier, norm, and update. -/
theorem lcpDensePotentialProbe_eq {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) (ρ : ℝ)
    (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2 i) (hν : 0 < (n : ℝ) + ρ) :
    (lcpDensePotentialProbe M p ρ).1 = some
      ⟨lcpPotentialMultiplier M p ρ, p.1 ⬝ᵥ p.2,
        ‖(toLp 2 (lcpScaledGradient M p ρ) : EuclideanSpace ℝ (Fin n ⊕ Fin n ⊕ PEmpty.{1}))‖ ^ 2,
        lcpPotentialStep M p ρ⟩ := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let r := lcpScaledGradient M p ρ
  let G := ‖(toLp 2 r : EuclideanSpace ℝ (Fin n ⊕ Fin n ⊕ PEmpty.{1}))‖
  let π := lcpPotentialMultiplier M p ρ
  let c := ((n : ℝ) + ρ) / (p.1 ⬝ᵥ p.2)
  let a := fun i ↦ c * (p.1 i * (p.2 i + (Mᵀ *ᵥ π) i)) - 1
  let b := fun i ↦ c * (p.2 i * (p.1 i - π i)) - 1
  let ν := (n : ℝ) + ρ
  let α := min (G / (ν + 2)) (1 / (ν + 2))
  have hν' : 0 < (Fintype.card (Fin n) : ℝ) + ρ := by simpa only [Fintype.card_fin] using hν
  have ha (i : Fin n) : a i = r (Sum.inl i) := by
    symm
    simpa only [Fintype.card_fin, r, a, c, π, Pi.add_apply] using
      (lcpScaledGradient_blocks M p ρ hx hs hν' i).1
  have hb (i : Fin n) : b i = r (Sum.inr (Sum.inl i)) := by
    symm
    simpa only [Fintype.card_fin, r, b, c, π, Pi.sub_apply] using
      (lcpScaledGradient_blocks M p ρ hx hs hν' i).2
  have hα : glcpPotentialRadius M (-1) (0 : Matrix (Fin n) PEmpty.{1} ℝ)
      (lcpPotentialPoint p) ρ = α := by
    simp only [glcpPotentialRadius, Fintype.card_fin]
    rfl
  have hsq : (∑ i, a i ^ 2) + ∑ i, b i ^ 2 = G ^ 2 := by
    unfold G
    rw [PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ)]
    simp only [ha, hb, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have htrial :
      (fun i ↦ p.1 i * (1 + (-α / G) * a i), fun i ↦ p.2 i * (1 + (-α / G) * b i)) =
        lcpPotentialStep M p ρ := by
    have he := glcpPotentialStep_coordinates M (-1) (0 : Matrix (Fin n) PEmpty.{1} ℝ)
      (lcpPotentialPoint p) ρ
    apply Prod.ext
    · funext i
      have hi := congrFun he (Sum.inl i)
      change (lcpPotentialStep M p ρ).1 i =
        p.1 i * (1 + (- (glcpPotentialRadius M (-1) 0 (lcpPotentialPoint p) ρ) / G) * r _) at hi
      simpa only [ha, hα] using hi.symm
    · funext i
      have hi := congrFun he (Sum.inr (Sum.inl i))
      change (lcpPotentialStep M p ρ).2 i =
        p.2 i * (1 + (- (glcpPotentialRadius M (-1) 0 (lcpPotentialPoint p) ρ) / G) * r _) at hi
      simpa only [hb, hα] using hi.symm
  unfold lcpDensePotentialProbe
  dsimp only
  rw [lcpDensePotentialMultiplier_eq hn M p ρ hx hs hν]
  change some (⟨π, p.1 ⬝ᵥ p.2, (∑ i, a i ^ 2) + ∑ i, b i ^ 2, _⟩ :
    LcpDensePotentialProbeResult n) = _
  rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  have hzero : (if G = 0 then 0 else -α / G) = -α / G := by
    by_cases h : G = 0 <;> simp [h]
  change some (⟨π, p.1 ⬝ᵥ p.2, G ^ 2,
      (fun i ↦ p.1 i * (1 + (if G = 0 then 0 else -α / G) * a i),
        fun i ↦ p.2 i * (1 + (if G = 0 then 0 else -α / G) * b i))⟩ :
      LcpDensePotentialProbeResult n) = _
  rw [hzero]
  exact congrArg (fun z ↦ some (⟨π, p.1 ⬝ᵥ p.2, G ^ 2, z⟩ : LcpDensePotentialProbeResult n)) htrial

/-- **Corollary 9.25** of [ye1997interior]. One LCP probe has cubic cost
in the dense real arithmetic model. Its cost includes a matrix-vector
product, coordinate scaling, norm and radius calculations, and the tests. -/
theorem lcpDensePotentialProbe_operations_le {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) (ρ : ℝ) :
    (lcpDensePotentialProbe M p ρ).2 ≤ 70 * n ^ 3 := by
  have hsolve := theorem_9_10_arithmetic hn M p ρ
  have h₂ : n ^ 2 ≤ n ^ 3 := calc
    _ = n ^ 2 * 1 := (mul_one _).symm
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring
  have h₁ : n ≤ n ^ 2 := calc
    _ = n * 1 := (mul_one _).symm
    _ ≤ n * n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring
  have h₀ : 1 ≤ n ^ 3 := hn.trans (h₁.trans h₂)
  change (lcpDensePotentialMultiplier M p ρ).2 + (2 * n ^ 2 + 24 * n + 16) ≤ _
  linarith only [hsolve, h₂, h₁, h₀]

end Ye
