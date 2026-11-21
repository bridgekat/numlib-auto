/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section05
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Normal-wind assembly in the convection matrix -/

open Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter06

open Chapter01

noncomputable section

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {ι : Type*} [Fintype ι]

local notation "V" => FlowSpace n
local notation "H" => SobolevEuclidean n 1 2 Ω
local notation "μ" => volume.restrict (Ω : Set V)

/-- The boundary contribution in (6.70), assembled using physical traces
and the specified normal wind on the Neumann boundary. -/
def convectionNormalFluxMatrix {B : BoundaryData Ω} (T : B.TraceFamily)
    (ΓN : Set V) (g : Lp ℝ ⊤ B.σ) (φ : ι → H) : Matrix ι ι ℝ :=
  fun i j => ∫ x in ΓN, g x * T.traceL 2 ENNReal.ofNat_ne_top (φ j) x *
    T.traceL 2 ENNReal.ofNat_ne_top (φ i) x ∂B.σ

private theorem convectionGreen_divFreeNeumann {B : BoundaryData Ω} (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω) {ΓN : Set V} (hΓN : MeasurableSet ΓN)
    {w : Lp V ⊤ μ} {g : Lp ℝ ⊤ B.σ} (hw : HasWeakWindNormalTrace B w 0 g)
    {u v : H} (hu : poissonBoundaryTrace T ΓNᶜ u = 0) :
    convectionForm Ω w u v + convectionForm Ω w v u =
      ∫ x in ΓN, g x * T.traceL 2 ENNReal.ofNat_ne_top u x *
        T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ := by
  let τ := T.traceL 2 ENNReal.ofNat_ne_top
  have hz : (∫ x, (0 : Lp ℝ ⊤ μ) x * fn u x * fn v x ∂μ) = 0 := by
    rw [← integral_zero (α := V) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ ⊤ μ] with x hx
    rw [hx, Pi.zero_apply, zero_mul, zero_mul]
  have htrace : (τ u : V → ℝ) =ᵐ[B.σ.restrict ΓNᶜ] 0 := by
    have ht := poissonBoundaryTrace_ae_eq T ΓNᶜ u
    rw [hu] at ht
    exact ht.symm.trans (Lp.coeFn_zero ℝ 2 _)
  let f (x : V) := g x * τ u x * τ v x
  have hf : Integrable f B.σ :=
    (convectionForm_green_weakWind_integrable B T w 0 g u v).2.2.2
  have hΓzero : (∫ x in ΓNᶜ, f x ∂B.σ) = 0 := by
    rw [← integral_zero (α := V) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [htrace] with x hx
    change τ u x = 0 at hx
    simp [f, hx]
  have hv := convectionForm_green_weakWind B T hd hw u v
  rw [show (∫ x in (Ω : Set V), (0 : Lp ℝ ⊤ μ) x * fn u x * fn v x) = 0 from hz,
    add_zero] at hv
  change _ = ∫ x, f x ∂B.σ at hv
  rw [← integral_add_compl hΓN hf, hΓzero, add_zero] at hv
  exact hv

set_option maxHeartbeats 1400000 in
-- The assembled quadratic form uses the trace of the coefficient reconstruction.
/-- For divergence-free wind, the symmetric convection entries are the
physical Neumann wind-flux pairings in (6.70). They vanish for full Dirichlet
data and give a positive semidefinite form for nonnegative Neumann flux. -/
theorem convectionDiffusionBoundaryFluxMatrix {B : BoundaryData Ω} (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω) {ΓN : Set V} (hΓN : MeasurableSet ΓN)
    {w : Lp V ⊤ μ} {g : Lp ℝ ⊤ B.σ} (hw : HasWeakWindNormalTrace B w 0 g)
    (φ : ι → H) (hD : ∀ i, poissonBoundaryTrace T ΓNᶜ (φ i) = 0) (ε : ℝ) :
    let Bf := convectionNormalFluxMatrix T ΓN g φ
    let N := convectionMatrix w φ
    let A := (Elliptic.dirichletForm Ω).gramMatrix φ
    Bf = N + Nᵀ ∧
    (∀ x : ι → ℝ, x ⬝ᵥ (convectionDiffusionMatrix ε w φ *ᵥ x) =
      ε * (x ⬝ᵥ (A *ᵥ x)) + (x ⬝ᵥ (Bf *ᵥ x)) / 2) ∧
    (ΓN = ∅ → N + Nᵀ = 0) ∧
    ((∀ᵐ x ∂B.σ.restrict ΓN, 0 ≤ g x) → Bf.PosSemidef) := by
  intro Bf N A
  have hentry (i j : ι) : Bf i j = convectionForm Ω w (φ j) (φ i) +
      convectionForm Ω w (φ i) (φ j) :=
    (convectionGreen_divFreeNeumann T hd hΓN hw (hD j)).symm
  have hB : Bf = N + Nᵀ :=
    Matrix.ext hentry
  refine ⟨hB,
    fun x => (convectionDiffusionMatrix_symmPart ε w φ Bf hentry x).2, ?_, ?_⟩
  · intro h
    rw [← hB]
    ext i j
    simp [Bf, convectionNormalFluxMatrix, h]
  · intro hg
    have hsym : Bf.IsHermitian := by
      rw [hB, Matrix.isHermitian_iff_isSymm]
      unfold Matrix.IsSymm
      rw [transpose_add, transpose_transpose, add_comm]
    refine .of_dotProduct_mulVec_nonneg hsym (fun x => ?_)
    simp only [star_trivial]
    let u : H := ∑ j, x j • φ j
    have hu : poissonBoundaryTrace T ΓNᶜ u = 0 := by
      simp only [u, map_sum, map_smul, hD, smul_zero, Finset.sum_const_zero]
    have hquad : x ⬝ᵥ (Bf *ᵥ x) = convectionForm Ω w u u + convectionForm Ω w u u := by
      rw [hB, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec]
      simp only [N, convectionMatrix, SesqForm.dotProduct_gramMatrix_mulVec_real, u]
    rw [hquad, convectionGreen_divFreeNeumann T hd hΓN hw hu]
    apply integral_nonneg_of_ae
    filter_upwards [hg] with z hz
    have hp := mul_nonneg hz (mul_self_nonneg (T.traceL 2 ENNReal.ofNat_ne_top u z))
    simpa only [Pi.zero_apply, mul_assoc] using hp

end
end ElmanSilvesterWathen.Chapter06
