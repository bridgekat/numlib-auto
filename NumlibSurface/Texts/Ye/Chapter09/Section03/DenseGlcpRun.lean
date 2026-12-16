/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseGlcpProjection
import NumlibSurface.Texts.Ye.Chapter09.Section03.Run

/-!
# Ye, Section 9.3.2: Counted real-arithmetic GLCP projected iteration

The compatible Gram solve handles dependent equality rows. The stopping
loop uses the gap and squared projected norm and counts square roots and
comparisons as scalar operations.
-/

open Matrix WithLp

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

/-- The values used by the two stopping tests and the projected update. -/
structure GlcpDensePotentialProbeResult (n d : Type*) where
  /-- Complementarity gap of the input point. -/
  gap : ℝ
  /-- Squared Euclidean norm of the scaled projected gradient. -/
  projectedNormSq : ℝ
  /-- The resulting primal coordinates. -/
  next : GlcpPotentialPoint n d

private noncomputable def materializeGlcpVector {i α : Type*} [Fintype i] (a : i → α) : i → α :=
  let e := Fintype.equivFin i
  let v := List.Vector.ofFn (fun j ↦ a (e.symm j))
  fun j ↦ v.get (e j)

@[simp] private theorem materializeGlcpVector_eq {i α : Type*} [Fintype i] (a : i → α) :
    materializeGlcpVector a = a := by
  funext j
  simp [materializeGlcpVector]

/-- One counted GLCP probe using a compatible dense Gram solve. -/
noncomputable def glcpDensePotentialProbe (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (p : GlcpPotentialPoint n d) (ρ : ℝ) : Option (GlcpDensePotentialProbeResult n d) × ℕ :=
  let w := glcpPotentialCoordinates p
  let E := glcpPotentialConstraint A B C
  let F := Matrix.of (materializeGlcpVector fun i ↦ materializeGlcpVector fun j ↦ E i j * w j)
  let ν := (Fintype.card n : ℝ) + ρ
  let Δ := glcpObjective p
  let c := ν / Δ
  let grad := Sum.elim p.2.1 (Sum.elim p.1 (0 : d → ℝ))
  let g := materializeGlcpVector fun i ↦ c * (w i * grad i) - 1
  let out := denseScaledKernelProjector F g
  let r := out.1.map fun (_, r') ↦
    let r := materializeGlcpVector r'
    let sq := ∑ i, r i ^ 2
    let G := Real.sqrt sq
    let α := min (G / (ν + 2)) (1 / (ν + 2))
    let t := if G = 0 then 0 else -α / G
    let z := materializeGlcpVector fun i ↦ w i * (1 + t * r i)
    ⟨Δ, sq, (fun i ↦ z (Sum.inl i), fun i ↦ z (Sum.inr (Sum.inl i)),
      fun i ↦ z (Sum.inr (Sum.inr i)))⟩
  let D := max (Fintype.card m) (Fintype.card (n ⊕ n ⊕ d))
  (r, out.2 + (D ^ 2 + 12 * D + 16))

/-- The dense probe produces the reference projected-gradient update and
exactly the two values in the reference stopping tests. -/
theorem glcpDensePotentialProbe_eq [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (p : GlcpPotentialPoint n d) (ρ : ℝ) :
    (glcpDensePotentialProbe A B C p ρ).1 = some ⟨glcpObjective p,
      ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ ^ 2,
      glcpPotentialStep A B C p ρ⟩ := by
  let ν := (Fintype.card n : ℝ) + ρ
  let w := glcpPotentialCoordinates p
  let F := glcpPotentialScaledConstraint A B C p
  let g := glcpPotentialScaledGradient p ρ
  let r := glcpPotentialProjectedGradient A B C p ρ
  let G := ‖(toLp 2 r : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖
  let α := glcpPotentialRadius A B C p ρ
  have hF : (Matrix.of fun i j ↦ glcpPotentialConstraint A B C i j * w j) = F := by
    ext i j
    change _ = (glcpPotentialConstraint A B C * diagonal w) i j
    rw [Matrix.mul_diagonal]
    rfl
  obtain ⟨v, hv, _⟩ := denseScaledKernelProjector_spec F g
  have hr : (denseScaledKernelProjector F g).1 = some (v, r) := hv
  have hsq : (∑ i : n ⊕ n ⊕ d, r i ^ 2) = G ^ 2 := by
    unfold G
    rw [PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hzero : (if G = 0 then 0 else -α / G) = -α / G := by
    by_cases h : G = 0 <;> simp [h]
  unfold glcpDensePotentialProbe
  dsimp only
  simp only [materializeGlcpVector_eq]
  rw [hF]
  change ((denseScaledKernelProjector F g).1.map _) = _
  rw [hr]
  simp only [Option.map_some]
  rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  change some (⟨glcpObjective p, G ^ 2, _⟩ : GlcpDensePotentialProbeResult n d) = _
  apply congrArg (fun z ↦ some (⟨glcpObjective p, G ^ 2, z⟩ : GlcpDensePotentialProbeResult n d))
  let t := if G = 0 then 0 else -α / G
  let z := fun i ↦ w i * (1 + t * r i)
  change (fun i ↦ z (Sum.inl i), fun i ↦ z (Sum.inr (Sum.inl i)),
    fun i ↦ z (Sum.inr (Sum.inr i))) = _
  suffices hz : z = glcpPotentialCoordinates (glcpPotentialStep A B C p ρ) from by rw [hz]; rfl
  rw [glcpPotentialStep_coordinates]
  funext i
  dsimp only [z, t]
  rw [hzero]
  rfl

/-- A probe has cubic cost in the larger of the row and column dimensions.
The overhead covers scaling the matrix and gradient, the update, and the
zero-norm and stopping comparisons. -/
theorem glcpDensePotentialProbe_operations_le (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (p : GlcpPotentialPoint n d) (ρ : ℝ)
    (hD : 1 ≤ max (Fintype.card m) (Fintype.card (n ⊕ n ⊕ d))) :
    (glcpDensePotentialProbe A B C p ρ).2 ≤
      60 * (max (Fintype.card m) (Fintype.card (n ⊕ n ⊕ d))) ^ 3 := by
  let D := max (Fintype.card m) (Fintype.card (n ⊕ n ⊕ d))
  let F := Matrix.of fun i j ↦ glcpPotentialConstraint A B C i j * glcpPotentialCoordinates p j
  have hc := denseScaledKernelProjector_operations_le F (glcpPotentialScaledGradient p ρ) hD
  change 1 ≤ D at hD
  have hD₂ : D ≤ D ^ 2 := by nlinarith only [Nat.mul_le_mul_left D hD]
  have hD₃ : D ^ 2 ≤ D ^ 3 := by nlinarith only [Nat.mul_le_mul_left (D ^ 2) hD]
  have hD₁ : 1 ≤ D ^ 3 := hD.trans (hD₂.trans hD₃)
  unfold glcpDensePotentialProbe
  dsimp only
  simp only [materializeGlcpVector_eq]
  change (denseScaledKernelProjector F (glcpPotentialScaledGradient p ρ)).2 +
    (D ^ 2 + 12 * D + 16) ≤ 60 * D ^ 3
  change _ ≤ 31 * D ^ 3 at hc
  linarith only [hc, hD₂, hD₃, hD₁]

/-- Probe each iterate and stop on its first successful gap or small-norm test. -/
noncomputable def glcpDenseStationarityRun (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (ρ ε : ℝ) : ℕ → GlcpPotentialPoint n d → Option (GlcpPotentialPoint n d) × ℕ
  | 0, _ => (none, 0)
  | fuel + 1, p =>
    let out := glcpDensePotentialProbe A B C p ρ
    match out.1 with
    | none => (none, out.2)
    | some v =>
      if v.gap < ε ∨ v.projectedNormSq < 1 then (some p, out.2)
      else
        let next := glcpDenseStationarityRun A B C ρ ε fuel v.next
        (next.1, out.2 + next.2)

/-- The dense loop charges a cubic operation bound per allowed probe. -/
theorem glcpDenseStationarityRun_operations_le (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (ρ ε : ℝ) (fuel : ℕ) (p : GlcpPotentialPoint n d)
    (hD : 1 ≤ max (Fintype.card m) (Fintype.card (n ⊕ n ⊕ d))) :
    (glcpDenseStationarityRun A B C ρ ε fuel p).2 ≤
      fuel * (60 * (max (Fintype.card m) (Fintype.card (n ⊕ n ⊕ d))) ^ 3) := by
  induction fuel generalizing p with
  | zero => simp [glcpDenseStationarityRun]
  | succ fuel ih =>
    have hc := glcpDensePotentialProbe_operations_le A B C p ρ hD
    rw [glcpDenseStationarityRun]
    dsimp only
    cases hv : (glcpDensePotentialProbe A B C p ρ).1 with
    | none => simpa only [hv, Nat.succ_mul] using hc.trans (Nat.le_add_left _ _)
    | some v =>
      change (if v.gap < ε ∨ v.projectedNormSq < 1 then
        (some p, (glcpDensePotentialProbe A B C p ρ).2)
        else
          let later := glcpDenseStationarityRun A B C ρ ε fuel v.next
          (later.1, (glcpDensePotentialProbe A B C p ρ).2 + later.2)).2 ≤ _
      split
      · simpa only [Nat.succ_mul] using hc.trans (Nat.le_add_left _ _)
      · rw [Nat.succ_mul, add_comm (fuel * _)]
        exact Nat.add_le_add hc (ih v.next)

private theorem glcpDenseStationarityRun_of_prefix
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (ρ ε : ℝ)
    (p : ℕ → GlcpPotentialPoint n d) (v : ℕ → GlcpDensePotentialProbeResult n d)
    (k fuel : ℕ) (hf : k < fuel)
    (hprobe : ∀ j ≤ k, (glcpDensePotentialProbe A B C (p j) ρ).1 = some (v j))
    (hnext : ∀ j < k, (v j).next = p (j + 1))
    (hprev : ∀ j < k, ¬ ((v j).gap < ε ∨ (v j).projectedNormSq < 1))
    (hstop : (v k).gap < ε ∨ (v k).projectedNormSq < 1) :
    (glcpDenseStationarityRun A B C ρ ε fuel (p 0)).1 = some (p k) := by
  induction k generalizing fuel p v with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel => simp only [glcpDenseStationarityRun, hprobe 0 le_rfl, ite_eq_left hstop]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hz : 0 < k + 1 := Nat.zero_lt_succ _
      simp only [glcpDenseStationarityRun, hprobe 0 hz.le, ite_eq_right (hprev 0 hz), hnext 0 hz]
      exact ih (fun j ↦ p (j + 1)) (fun j ↦ v (j + 1)) fuel (by omega)
        (fun j hj ↦ hprobe (j + 1) (by omega)) (fun j hj ↦ hnext (j + 1) (by omega))
        (fun j hj ↦ hprev (j + 1) (by omega)) hstop

/-- The dense run returns the first stopping point of the mathematical
iteration, with its absolute gap or relative KKT guarantee. -/
theorem glcpDenseStationarityRun_stops [Nonempty n] [DecidableEq m] [DecidableEq n]
    [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p₀ : GlcpPotentialPoint n d}
    {ρ R ε : ℝ} {fuel : ℕ} (hp₀ : glcpInteriorStart A B C q p₀)
    (hbound : glcpFreeBlockBound A B C q R) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hparam : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      (Fintype.card n : ℝ) + ρ = (N + Real.sqrt N) / ε)
    (hfuel : glcpPotentialIterationBound p₀ ρ R ε < fuel) :
    let p := glcpPotentialIterate A B C p₀ ρ
    ∃ k ≤ glcpPotentialIterationBound p₀ ρ R ε,
      (glcpDenseStationarityRun A B C ρ ε fuel p₀).1 = some (p k) ∧
      glcpInteriorStart A B C q (p k) ∧
      (glcpObjective (p k) < ε ∨
        IsApproxGlcpKKTPoint A B C q (p k) (glcpPotentialMultiplier A B C (p k) ρ) ε) ∧
      (glcpObjective (p k) < ε ∨
        ‖(toLp 2 (glcpPotentialProjectedGradient A B C (p k) ρ) :
          EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ < 1) ∧
      ∀ j < k, ε ≤ glcpObjective (p j) ∧
        1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C (p j) ρ) :
          EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ := by
  let N : ℝ := 2 * Fintype.card n + Fintype.card d
  let ν := (Fintype.card n : ℝ) + ρ
  let p := glcpPotentialIterate A B C p₀ ρ
  let G (k : ℕ) := ‖(toLp 2 (glcpPotentialProjectedGradient A B C (p k) ρ) :
    EuclideanSpace ℝ (n ⊕ n ⊕ d))‖
  let v (k : ℕ) : GlcpDensePotentialProbeResult n d :=
    ⟨glcpObjective (p k), G k ^ 2, glcpPotentialStep A B C (p k) ρ⟩
  have hN : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hN' : 0 ≤ (Fintype.card d : ℝ) := Nat.cast_nonneg _
  have hν : 0 < ν := by rw [show ν = (N + Real.sqrt N) / ε from hparam]; positivity
  have hmul : ν * ε = N + Real.sqrt N := (eq_div_iff hε.ne').1 hparam
  have hρ : 0 < ρ := by
    have hh := mul_nonneg hν.le (sub_nonneg.mpr hε₁)
    dsimp [ν, N] at hmul hh
    nlinarith only [hmul, hh, hN, hN', Real.sqrt_nonneg N]
  obtain ⟨k, hk, hstop, hprev⟩ := glcpPotentialIterate_stops hp₀ hbound hρ hε
  have hsmall (j : ℕ) : (v j).projectedNormSq < 1 ↔ G j < 1 := by
    change G j ^ 2 < 1 ↔ G j < 1
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ)))
  have hstop' : (v k).gap < ε ∨ (v k).projectedNormSq < 1 := hstop.imp id (hsmall k).2
  have hprev' (j : ℕ) (hj : j < k) : ¬ ((v j).gap < ε ∨ (v j).projectedNormSq < 1) :=
    fun h ↦ h.elim (not_lt.mpr (hprev j hj).1) (fun hs ↦ (hprev j hj).2 ((hsmall j).1 hs))
  have hout := glcpDenseStationarityRun_of_prefix A B C ρ ε p v k fuel (hk.trans_lt hfuel)
    (fun j _ ↦ glcpDensePotentialProbe_eq A B C (p j) ρ) (fun _ _ ↦ rfl) hprev' hstop'
  have hp := glcpPotentialIterate_interior hp₀ hν.le k
  refine ⟨k, hk, hout, hp, ?_, hstop, fun j hj ↦ ⟨(hprev j hj).1, not_lt.mp (hprev j hj).2⟩⟩
  rcases hstop with hg | hs
  · exact Or.inl hg
  · right
    obtain ⟨ha, hb, hc, _, hupper⟩ := lemma_9_22 hp hν hs
    have hratio : (N + Real.sqrt N) / ν = ε := (div_eq_iff hν.ne').mpr (by rw [mul_comm, hmul])
    change glcpLinearizedGap A B C (p k) (glcpPotentialMultiplier A B C (p k) ρ) <
      (N + Real.sqrt N) / ν * glcpObjective (p k) at hupper
    rw [hratio] at hupper
    have hΔ := glcpObjective_pos hp.2.1 hp.2.2.1
    exact ⟨hp.1, fun i ↦ (ha i).le, fun i ↦ (hb i).le, fun i ↦ (hc i).le,
      hΔ, ((div_lt_iff₀ hΔ).2 hupper).le⟩

end Ye
