import NumlibSurface.Ye.Chapter09.Section03.GlcpDenseRoundedRun
import NumlibSurface.Ye.Chapter09.Section03.ListedRationalSolve

/-! # Native exact rational stationarity on a fixed affine chart -/

open Matrix WithLp

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
  [DecidableEq m] [DecidableEq n] [DecidableEq d]

local notation "I" => n ⊕ n ⊕ d

/-- The rounded GLCP runner with explicit rational pivot ordering. -/
def glcpListedRoundedRun (rows : List m) (a : m × I → BinaryRational) (v : BinaryRational)
    {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (w₀ : I → BinaryRational) (k : ℕ) : I → BinaryRational :=
  glcpChartRoundedRun chart L H J ε v.toRat (glcpListedEncodedGradient rows a v) w₀ k

/-- With its native rational projector, the
first stopping iterate gives a small gap or an approximate KKT certificate
with the actual rational multiplier computed by the routine. -/
theorem glcpListedRoundedRun_stops [Nonempty n]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {a : ℝ}
    (rows : List m) (hrows : ∀ i : m, i ∈ rows)
    (ha : a ≠ 0) {T : Matrix m I ℤ} {b : m → ℤ}
    (hT : T.map (Int.castRingHom ℝ) = a • glcpPotentialConstraint A B C)
    (hb : (fun i ↦ (b i : ℝ)) = a • q) (chart : IntegerAffineChart T b)
    (A₀ : m × I → BinaryRational)
    (hA₀ : ∀ i j, (A₀ (i, j)).value = glcpPotentialConstraint A B C i j)
    {ρ R₀ : ℝ} (hρ : 0 < ρ) (ε : ℚ) (hε : 0 < (ε : ℝ))
    (v : BinaryRational) (hν : v.value = (Fintype.card n : ℝ) + ρ)
    (hparam : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      N + Real.sqrt N ≤ v.value * (ε : ℝ))
    (w₀ : I → BinaryRational) (hp₀ : glcpInteriorStart A B C q (glcpEncodedPoint w₀))
    (L H R J U : ℕ)
    (hDen : (chart.denominator : ℝ) ≤ 2 ^ L)
    (hOrigin : ∀ i, |(chart.origin i : ℝ)| ≤ 2 ^ L)
    (hDir : ∀ i j, |(chart.directions i j : ℝ)| ≤ 2 ^ L)
    (hpL : ∀ i, ((2 : ℝ) ^ H)⁻¹ ≤ (w₀ i).value)
    (hwU : ∀ i, (w₀ i).bitSize ≤ U)
    (hcap : ∀ u, glcpInteriorStart A B C q u → ∀ i, |glcpPotentialCoordinates u i| ≤ (2 : ℝ) ^ R)
    (hJ : ((2 : ℝ) ^ J)⁻¹ ≤
      (glcpRelativeRoundingTolerance v.toRat (Fintype.card n) (Fintype.card d) : ℝ))
    (hbound : glcpFreeBlockBound A B C q R₀) :
    let gradient := glcpListedEncodedGradient rows A₀ v
    let w := glcpListedRoundedRun rows A₀ v chart L H J ε w₀
    let p := fun k ↦ glcpEncodedPoint (w k)
    ∃ k ≤ glcpRoundedPotentialIterationBound (p 0) ρ R₀ ε v.toRat,
      glcpChartContinue ε (w k) (gradient (w k)) = false ∧
      (∀ j < k, glcpChartContinue ε (w j) (gradient (w j)) = true) ∧
      glcpInteriorStart A B C q (p k) ∧
      (glcpObjective (p k) < ε ∨
        ∃ (z : m → BinaryRational) (g : I → BinaryRational),
          (glcpListedEncodedProjection rows A₀ (w k) v).1 = some (z, g) ∧
          IsApproxGlcpKKTPoint A B C q (p k)
            (fun i ↦ (glcpScaledEncodedMultiplier v (w k) z i : ℝ)) ε) ∧
      ∀ i, (w k i).bitSize ≤ glcpRoundedEntryWidth U L (Fintype.card I) H J R k := by
  classical
  intro gradient w p
  have hν₀ : 0 ≤ v.toRat := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    rw [BinaryRational.toRat_cast, hν]
    positivity
  have hg (x : I → BinaryRational) (hp : glcpInteriorStart A B C q (glcpEncodedPoint x)) (i : I) :
      (gradient x i).value = glcpPotentialProjectedGradient A B C (glcpEncodedPoint x) ρ i := by
    dsimp only [gradient]
    rw [glcpListedEncodedGradient_eq rows hrows]
    exact (glcpDenseEncodedGradient_correct A B C _ ρ (glcpObjective_pos hp.2.1 hp.2.2.1)
      A₀ x v hA₀ (fun j ↦ (glcpEncodedPoint_coordinates x j).symm) hν i).1
  have hparam' : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      N + Real.sqrt N ≤ (v.toRat : ℝ) * (ε : ℝ) := by
    rw [BinaryRational.toRat_cast]
    exact hparam
  obtain ⟨k, hk, hstop, hprior, hp, hcert, hwidth⟩ := glcpChartRoundedRun_stops
    ha hT hb chart hρ ε hε ((BinaryRational.toRat_cast v).trans hν) hν₀ hparam' w₀ hp₀ L H R J U
    hDen hOrigin hDir hpL hwU hcap hJ hbound gradient hg
  refine ⟨k, hk, hstop, hprior, hp, hcert.imp id ?_, hwidth⟩
  intro hKKT
  have hΔ := glcpObjective_pos hp.2.1 hp.2.2.1
  obtain ⟨z, g, hzg, hn, _⟩ := glcpListedEncodedProjection_correct rows hrows A B C (p k) ρ hΔ A₀
    (w k) v hA₀ (fun j ↦ (glcpEncodedPoint_coordinates (w k) j).symm) hν
  refine ⟨z, g, hzg, ?_⟩
  have he : (fun i ↦ (glcpScaledEncodedMultiplier v (w k) z i : ℝ)) =
      (glcpObjective (p k) / (Fintype.card n + ρ)) • (fun i ↦ (z i).value) := by
    have hgap : (glcpEncodedComplementarityGap (w k)).value = glcpObjective (p k) := by
      rw [glcpEncodedComplementarityGap_value]
      rfl
    funext i
    simp only [glcpScaledEncodedMultiplier, Rat.cast_mul, Rat.cast_div, BinaryRational.toRat_cast,
      hgap, hν]
    rfl
  rw [he]
  exact glcpApproxKKT_of_scaledGram hp hKKT _ hn


end Ye
