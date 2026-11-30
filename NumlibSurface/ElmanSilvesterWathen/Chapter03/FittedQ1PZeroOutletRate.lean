/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.LinearPenaltyConsistency
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1PZeroOutletStability
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletData
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PressureApproximation

/-!
# Elman, Silvester and Wathen, Chapter 3: First-order physical Q₁–P₀ on a fitted rectangular outlet

The exact nodal velocity lift determines the discrete essential data. The comparison pressure is the
physical macroelement average and hence lies in the kernel of the ideal jump. This material
accompanies Chapter 3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 ContinuousLinearMap EuclideanSpace MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "Q[" M "]" => LinearMap.range (stokesRectanglePZeroExpansion M)
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)
local notation "H[" k "," R "]" => SobolevEuclidean 2 k 2 (PoissonRectangle.cell R)

section AffineComparison

variable {Ω : Opens V}

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Pair" => StokesDiscretePair Ω

set_option maxHeartbeats 9500000 in
-- The affine lift and the comparison pressure are placed in the ambient Sobolev pair.
/-- The jump-stabilized affine comparison applies to any fine pressure
space containing the macroelement projection of the exact pressure. -/
theorem existsUnique_stokesRectangleQ1PZero_lifted_error_of_projection_mem
    {I J : Type*} [Fintype I] [Fintype J]
    {M : PoissonRectangleQ1Mesh Ω I} {S : PoissonRectangleSideRefinement M}
    (A : StokesRectangleMacroelementPartition (J := J) M S)
    {X : Submodule ℝ U} {Q : Submodule ℝ P} [FiniteDimensional ℝ X] [FiniteDimensional ℝ Q]
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ y : Pair X Q, γ * ‖y‖ ≤ ‖(stokesDiscreteMixedForm Ω X Q -
      scaledIdealNavierStokesPressurePenalty Ω X Q A) y‖)
    (u lift : U) (p : P) (ℓ : U →L[ℝ] ℝ)
    (hproject : stokesRectangleMacroelementProjection A p ∈ Q)
    (hweak : ∀ z : Pair X Q, stokesMixedForms Ω (u, p) (z.fst, z.snd) = ℓ z.fst) :
    let Vform := stokesDiscreteMixedForm Ω ⊤ ⊤
    let row := fun (y z : Pair X Q) =>
      stokesMixedForms Ω (lift + y.fst, y.snd) (z.fst, z.snd) -
        stokesRectangleMacroelementPressureForm A (1 / 4) y.snd z.snd = ℓ z.fst
    ∃ y : Pair X Q, (∀ z, row y z) ∧
      ‖u - (lift + y.fst)‖ + ‖p - (y.snd : P)‖ ≤ (1 + ‖Vform‖ / γ) *
        (‖u - lift‖ + ‖p - stokesRectangleMacroelementProjection A p‖) ∧
      ∀ w : Pair X Q, (∀ z, row w z) → w = y := by
  intro Vform row
  let i := stokesConformingPair Ω (show X ≤ ⊤ from le_top) (show Q ≤ ⊤ from le_top)
  let C := scaledIdealNavierStokesPressurePenalty Ω ⊤ ⊤ A
  let x : Pair ⊤ ⊤ := WithLp.toLp 1 (⟨u, trivial⟩, ⟨p, trivial⟩)
  let ℓ₀ : Pair ⊤ ⊤ := WithLp.toLp 1 (⟨lift, trivial⟩, 0)
  let : FiniteDimensional ℝ (Pair X Q) :=
    (WithLp.linearEquiv 1 ℝ (X × Q)).symm.finiteDimensional
  have hB' (y : Pair X Q) : γ * ‖y‖ ≤
      ‖((Vform - C).bilinearComp i.toContinuousLinearMap i.toContinuousLinearMap) y‖ :=
    hB y
  have hC : C ℓ₀ = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    change stokesRectangleMacroelementPressureForm A (1 / 4) 0 (z.snd : P) = 0
    rw [map_zero, zero_apply]
  obtain ⟨y, hy, herr, hu⟩ :=
    NonlinearGalerkin.existsUnique_stabilized_linearGalerkin_affine_consistency
      i Vform C hγ hB' x ℓ₀ hC
  have hrow (w z : Pair X Q) :
      (Vform (ℓ₀ + i w) (i z) - C (ℓ₀ + i w) (i z) = Vform x (i z)) ↔ row w z := by
    have h₁ : ((ℓ₀ + i w).fst : U) = lift + (w.fst : U) := rfl
    have h₂ : ((ℓ₀ + i w).snd : P) = (w.snd : P) := zero_add _
    change (stokesMixedForms Ω (((ℓ₀ + i w).fst : U), ((ℓ₀ + i w).snd : P))
      (z.fst, z.snd) - stokesRectangleMacroelementPressureForm A (1 / 4)
        ((ℓ₀ + i w).snd : P) z.snd = stokesMixedForms Ω (u, p) (z.fst, z.snd)) ↔ _
    rw [h₁, h₂, hweak z]
  have hdist (w : Pair X Q) :
      ‖ℓ₀ + i w - x‖ = ‖u - (lift + w.fst)‖ + ‖p - (w.snd : P)‖ := by
    rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
    change ‖lift + (w.fst : U) - u‖ + ‖0 + (w.snd : P) - p‖ = _
    rw [zero_add, norm_sub_rev u, norm_sub_rev p]
  let q₀ := stokesRectangleMacroelementProjection A p
  have hq₀ : q₀ ∈ stokesRectangleMacroelementPressureSpace A :=
    (stokesRectangleMacroelementPressureSpace A).starProjection_apply_mem p
  let q : Q := ⟨q₀, hproject⟩
  let w : Pair X Q := WithLp.toLp 1 (0, q)
  have hCw : C (i w) = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    change stokesRectangleMacroelementPressureForm A (1 / 4) q₀ (z.snd : P) = 0
    rw [stokesRectangleMacroelementPressureForm_eq_zero_of_mem A (1 / 4) hq₀, zero_apply]
  have hw : ‖ℓ₀ + i w - x‖ = ‖u - lift‖ + ‖p - q₀‖ := by
    rw [hdist]
    change ‖u - (lift + 0)‖ + ‖p - q₀‖ = _
    rw [add_zero]
  refine ⟨y, fun z => (hrow y z).mp (hy z), ?_, fun v hv => hu v fun z => (hrow v z).mpr (hv z)⟩
  have h := herr w
  rw [hdist y, hw, hCw, norm_zero, zero_div, add_zero] at h
  exact h

set_option maxHeartbeats 9500000 in
-- The affine lift and the comparison pressure are placed in the ambient Sobolev pair.
/-- The stable physical Q₁–P₀ solve with an affine velocity lift admits
the jump-free macroelement pressure comparison. -/
theorem existsUnique_stokesRectangleQ1PZero_lifted_error
    {I J : Type*} [Fintype I] [Fintype J]
    {M : PoissonRectangleQ1Mesh Ω I} {S : PoissonRectangleSideRefinement M}
    (A : StokesRectangleMacroelementPartition (J := J) M S)
    {X : Submodule ℝ U} [FiniteDimensional ℝ X]
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ y : Pair X Q[M], γ * ‖y‖ ≤ ‖(stokesDiscreteMixedForm Ω X Q[M] -
      scaledIdealNavierStokesPressurePenalty Ω X Q[M] A) y‖)
    (u lift : U) (p : P) (ℓ : U →L[ℝ] ℝ)
    (hweak : ∀ z : Pair X Q[M], stokesMixedForms Ω (u, p) (z.fst, z.snd) = ℓ z.fst) :
    let Vform := stokesDiscreteMixedForm Ω ⊤ ⊤
    let row := fun (y z : Pair X Q[M]) =>
      stokesMixedForms Ω (lift + y.fst, y.snd) (z.fst, z.snd) -
        stokesRectangleMacroelementPressureForm A (1 / 4) y.snd z.snd = ℓ z.fst
    ∃ y : Pair X Q[M], (∀ z, row y z) ∧
      ‖u - (lift + y.fst)‖ + ‖p - (y.snd : P)‖ ≤ (1 + ‖Vform‖ / γ) *
        (‖u - lift‖ + ‖p - stokesRectangleMacroelementProjection A p‖) ∧
      ∀ w : Pair X Q[M], (∀ z, row w z) → w = y :=
  existsUnique_stokesRectangleQ1PZero_lifted_error_of_projection_mem A hγ hB u lift p ℓ
    (stokesRectangleMacroelementPressureSpace_le A
      ((stokesRectangleMacroelementPressureSpace A).starProjection_apply_mem p)) hweak

end AffineComparison

private theorem rectangularOutletQ1Velocity_finite {D : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh D I) {B : BoundaryData D} (T : B.TraceFamily) (Γ : Set V) :
    FiniteDimensional ℝ (stokesRectangleQ1MixedTestSpace M T Γ) := by
  let X := stokesRectangleQ1MixedTestSpace M T Γ
  let H := SobolevEuclidean 2 1 2 D
  let : Fintype M.Vertex := M.vertexFintype
  let : FiniteDimensional ℝ M.q1Space := M.q1NodalInterpolation.finiteDimensional
  let L : X →ₗ[ℝ] Fin 2 → M.q1Space := LinearMap.pi fun a =>
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => H) a).toLinearMap).comp X.subtype).codRestrict
      M.q1Space (fun v => v.property.1 a)
  apply FiniteDimensional.of_injective L
  intro v w he
  apply Subtype.ext
  apply PiLp.ext
  intro a
  exact congrArg (fun g : Fin 2 → M.q1Space => (g a : H)) he

set_option maxHeartbeats 9500000 in
-- The velocity comparison and the macroelement pressure average have different physical carriers.
/-- The fixed rectangular outlet case of **Theorem 3.11** of [elman2014finite]
for compatible four-cell macroelements. The discrete essential trace is
the nodal trace of the prescribed data. The weak load includes physical
outlet traction, and the estimate uses the full H¹ velocity and L²
pressure norms. -/
theorem theorem_3_11_rectangularOutletSubintervalQ1PZero
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    let U := StokesVelocity R.cell
    let P := StokesPressure R.cell
    ∃ ε > 0, ε ≤ 1 ∧ ∃ C > 0, ∀ (u : Fin 2 → H[2,R]) (p : H[1,R])
      (wD : StokesBoundaryValues ((B[R]).σ.restrict Γ))
      (sN : StokesBoundaryValues ((B[R]).σ.restrict Γᶜ)) (body : U →L[ℝ] ℝ),
      let U₀ := stokesVelocityOfH2 R.cell u
      let p₀ := weakDeriv p 0
      let traceD := stokesBoundaryTrace R.cell T[R] Γ
      let ℓ := body + stokesWeakLoad R.cell (stokesBoundaryTrace R.cell T[R] Γᶜ) sN
      traceD U₀ = wD →
      (∀ (v : traceD.ker) (q : P), stokesMixedForms R.cell (U₀, p₀) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ, (∀ i, fn (u i) =ᵐ[μ[R]] f i) ∧
        (∀ i, ContinuousOn (f i) (closure (R.cell : Set V))) ∧
        (∀ i, (wD i : V → ℝ) =ᵐ[(B[R]).σ.restrict Γ] f i) ∧
        ∀ {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
          {M : PoissonRectangleQ1Mesh R.cell I} {S : PoissonRectangleSideRefinement M}
          (A : StokesRectangleMacroelementPartition (J := J) M S)
          (G : StokesRectangleMacroelementGeometry A), StokesRectangleMacroelementConnectivity G →
          (∀ j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4) (fun i => i + 1) A j) →
          (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
          M.meshSize ≤ ε →
          let X := stokesRectangleQ1MixedTestSpace M T[R] Γ
          let Q := Q[M]
          let lift := stokesRectangleQ1VelocityInterpolant M f
          let row := fun (y z : StokesDiscretePair R.cell X Q) =>
            stokesMixedForms R.cell (lift + y.fst, y.snd) (z.fst, z.snd) -
              stokesRectangleMacroelementPressureForm A (1 / 4) y.snd z.snd = ℓ z.fst
          ∃ y : StokesDiscretePair R.cell X Q, (∀ z, row y z) ∧
            (∀ i, (lift + (y.fst : U)) i ∈ M.q1Space) ∧
            traceD (lift + y.fst) = traceD lift ∧
            ‖U₀ - (lift + y.fst)‖ + ‖p₀ - (y.snd : P)‖ ≤ C * M.meshSize *
              (Real.sqrt (∑ i : Fin 2, poissonHessianSq (u i)) + gradNorm p) ∧
            ∀ w : StokesDiscretePair R.cell X Q, (∀ z, row w z) → w = y := by
  intro Γ U P
  obtain ⟨ε, hε, hε₁, γ, hγ, hstable⟩ :=
    stokesRectangleOutletSubintervalQ1PZero_uniform_bStable R k upper ha hab hb hρ
  obtain ⟨Cu, hCu, happu⟩ := exists_stokesRectangleQ1VelocityInterpolant_error_le
  obtain ⟨Cp, hCp, happp⟩ := exists_stokesRectangleMacroelementProjection_fine_error_le
  let Vform := stokesDiscreteMixedForm R.cell ⊤ ⊤
  let K := 1 + ‖Vform‖ / γ
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (norm_nonneg _) hγ.le)
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  let C := K * (Cu * ρ + Cp)
  have hC : 0 < C := mul_pos hK (add_pos_of_nonneg_of_pos (mul_nonneg hCu.le hρ₀) hCp)
  refine ⟨ε, hε, hε₁, C, hC, ?_⟩
  intro u p wD sN body U₀ p₀ traceD ℓ hwD hweak
  choose f hf hfc using fun i => poissonRectangle_H2_exists_continuous_representative R (u i)
  refine ⟨f, hf, hfc, ?_, ?_⟩
  · intro i
    have hwi : wD i = poissonBoundaryTrace T[R] Γ (U₀ i) := by
      rw [← hwD]
      exact stokesBoundaryTrace_apply R.cell T[R] Γ U₀ i
    rw [hwi]
    exact (poissonBoundaryTrace_ae_eq T[R] Γ (U₀ i)).trans <| ae_restrict_of_ae
      ((T[R]).traceL_ae_eq 2 ENNReal.ofNat_ne_top (U₀ i) (f i) (hf i) (hfc i))
  intro I J _ _ _ _ M S A G hc refs hs hfit hm X Q lift row
  let : FiniteDimensional ℝ X := rectangularOutletQ1Velocity_finite M T[R] Γ
  have hweak' (z : StokesDiscretePair R.cell X Q) :
      stokesMixedForms R.cell (U₀, p₀) (z.fst, z.snd) = ℓ z.fst :=
    hweak ⟨z.fst, z.fst.property.2⟩ z.snd
  obtain ⟨y, hy, herr, hu⟩ := existsUnique_stokesRectangleQ1PZero_lifted_error A hγ
    (hstable A G hc refs hs hfit hm) U₀ lift p₀ ℓ hweak'
  have hcard (j : J) : (stokesRectangleMacroelementCells A j).card ≤ 4 := by
    have h := Fintype.card_congr (refs j).cells
    simpa only [Fintype.card_fin, Fintype.card_coe] using h.ge
  have hvel := happu M u f hf hfc ρ hρ (hm.trans hε₁) hs
  have hpres := happp A G hcard p
  let H := Real.sqrt (∑ i : Fin 2, poissonHessianSq (u i))
  let D := gradNorm p
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hD : 0 ≤ D := gradNorm_nonneg _
  have hh : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  refine ⟨y, hy, ?_, ?_, ?_, hu⟩
  · intro i
    change M.q1Interp (f i) + (y.fst : U) i ∈ M.q1Space
    exact M.q1Space.add_mem (M.q1Interp_mem _) (y.fst.property.1 i)
  · rw [map_add, show traceD (y.fst : U) = 0 from y.fst.property.2, add_zero]
  calc
    _ ≤ K * (‖U₀ - lift‖ + ‖p₀ - stokesRectangleMacroelementProjection A p₀‖) := herr
    _ ≤ K * (Cu * ρ * M.meshSize * H + Cp * M.meshSize * D) :=
      mul_le_mul_of_nonneg_left (add_le_add hvel hpres) hK.le
    _ ≤ K * ((Cu * ρ + Cp) * M.meshSize * (H + D)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      nlinarith only [mul_nonneg hCp.le (mul_nonneg hh hH),
        mul_nonneg (mul_nonneg hCu.le hρ₀) (mul_nonneg hh hD)]
    _ = C * M.meshSize * (H + D) := by dsimp only [C]; ring

end
end ElmanSilvesterWathen.Chapter03
