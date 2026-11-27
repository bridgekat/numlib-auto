/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PlanarPolynomialStiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareGeometricApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedTaylorHoodUngauged
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FractionalStepWeakMassProjection

/-! # Compatible pressure corrections on the physical square meshes -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter02 Chapter03 Chapter04 Chapter10 Chapter11 EuclideanSpace Matrix
  MeasureTheory Module Set SobolevMultiIndex

noncomputable section

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "P" => StokesPressure G
local notation "U" => StokesVelocity G
local notation "H" => SobolevEuclidean 2 1 2 G
local notation "H₂" => SobolevEuclidean 2 2 2 G
local notation "T" => rectangularCavity_traceFamily zero_lt_one zero_lt_one
local notation "M[" m "," j "]" => poissonSquareLevelMesh m j
local notation "h[" m "," j "]" => poissonSquareLevelWidth m j 1
local notation "X[" m "," j "]" => stokesRectangleQ2VelocitySpace (M[m,j])
local notation "Y[" m "," j "]" => stokesRectangleQ1PressureSpace (M[m,j])
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
local notation "I" => velocityToL2 G
local notation "lower" => poissonH2InEnergy

private theorem width_le_one (m j : ℕ) : h[m,j] ≤ 1 := by
  unfold poissonSquareLevelWidth
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem sqNorm_le_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg ha hb)).mp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith only [mul_nonneg ha hb]

private theorem norm_le_component_sum {F : Fin 2 → Type*}
    [∀ a, SeminormedAddCommGroup (F a)] (u : PiLp 2 F) : ‖u‖ ≤ ‖u 0‖ + ‖u 1‖ := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  exact sqNorm_le_add _ _ (norm_nonneg _) (norm_nonneg _)

set_option maxHeartbeats 1900000 in
-- The scalar inverse inequalities hold for both components on the same mesh.
/-- On the actual no-slip square Taylor–Hood hierarchy, a uniform inverse
bound controls the velocity Sobolev norm by its mass norm divided by the mesh width. -/
theorem fractionalStepSquareQ2_inverse :
    ∃ C ≥ 0, ∀ m j (v : X[m,j]), ‖v‖ ≤ C / h[m,j] * ‖I v‖ := by
  have hs m j : (M[m,j]).meshSize = h[m,j] := by
    unfold PoissonRectangleQ1Mesh.meshSize
    simp only [poissonSquareLevelMesh_cells, PoissonRectangle.size, poissonUniformSquareCell,
      max_self, Finset.sup'_const]
  have ha : definition_1_18 (fun j : ℕ × ℕ => (M[j.1,j.2]).cells) := by
    refine ⟨1, fun j i => ?_⟩
    have hp := (poissonSquareLevelWidth_pos j.1 j.2).ne'
    simp [poissonSquareLevelMesh_cells, PoissonRectangle.aspect, poissonUniformSquareCell, hp]
  obtain ⟨C, hC, hInv⟩ := poissonQk_inverse_family G₂
    (fun j : ℕ × ℕ => M[j.1,j.2]) ha zero_lt_one (by
      intro j i
      simp [hs, poissonSquareLevelMesh_cells, PoissonRectangle.size, poissonUniformSquareCell])
  refine ⟨1 + C, by positivity, fun m j v => ?_⟩
  let h := h[m,j]
  have hh : 0 < h := poissonSquareLevelWidth_pos m j
  let A := (1 + C) / h
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h₁ : 1 + C / h ≤ A := by
    apply (le_div_iff₀ hh).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hh.ne']
    exact add_le_add (width_le_one m j) le_rfl
  have he (i : Fin 2) : ‖(v : U) i‖ ≤ A * ‖(I v) i‖ := by
    have hg := hInv (m, j) ⟨(v : U) i, (v.property i).1⟩
    rw [hs] at hg
    let r := ‖(I v) i‖
    have hg' : gradNorm ((v : U) i) ≤ C / h * r := by
      apply (sq_le_sq₀ (gradNorm_nonneg _) (by positivity : 0 ≤ C / h * r)).mp
      rw [mul_pow]
      exact hg
    have hn : ‖(v : U) i‖ ≤ r + gradNorm ((v : U) i) := by
      apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (gradNorm_nonneg _))).mp
      rw [definition_1_4]
      change r ^ 2 + gradNorm ((v : U) i) ^ 2 ≤ (r + gradNorm ((v : U) i)) ^ 2
      nlinarith only [mul_nonneg (norm_nonneg ((I v) i)) (gradNorm_nonneg ((v : U) i))]
    calc
      ‖(v : U) i‖ ≤ r + gradNorm ((v : U) i) := hn
      _ ≤ r + C / h * r := add_le_add le_rfl hg'
      _ = (1 + C / h) * r := by ring
      _ ≤ A * r := mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  change ‖(v : U)‖ ≤ A * ‖I v‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mpr (he i)

set_option maxHeartbeats 2200000 in
-- The homogeneous bilinear interpolant is also a homogeneous biquadratic velocity.
/-- A zero-trace componentwise $H^2$ field has uniformly $H^1$-bounded
square Taylor–Hood approximants with second-order error in the mass norm. -/
theorem fractionalStepSquareQ2_h2_massApprox :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ m j (u : Fin 2 → H₂),
      stokesBoundaryTrace G T univ (stokesVelocityOfH2 G u) = 0 →
      ∃ w : X[m,j],
        ‖w‖ ≤ C * (‖u 0‖ + ‖u 1‖) ∧
        ‖I (stokesVelocityOfH2 G u) - I w‖ ≤ D * h[m,j] ^ 2 * (‖u 0‖ + ‖u 1‖) := by
  obtain ⟨A, D, hA, hD, hApprox⟩ := poissonSquareLevel_h2Approximation
  refine ⟨1 + A + D, D, by positivity, hD, fun m j u hu => ?_⟩
  let h := h[m,j]
  have hp : 0 < h := poissonSquareLevelWidth_pos m j
  have hh : h ≤ 1 := width_le_one m j
  have hh₂ : h ^ 2 ≤ 1 := (sq_le_sq₀ hp.le zero_le_one).mpr hh |>.trans_eq (one_pow _)
  have ht := (stokesFullTrace_eq_zero_iff G T _).mp hu
  choose v hgrad hmass using fun a => hApprox m j (u a) (ht a)
  let w : U := WithLp.toLp 2 fun a => (v a).val
  have hw : w ∈ X[m,j] := fun a =>
    ⟨stokesRectangleQ1Space_le_q2TensorSpace (M[m,j])
        (poissonSquareLevelSpace_le_q1Space m j (v a).property),
      poissonSquareLevelSpace_le_zero m j (v a).property⟩
  refine ⟨⟨w, hw⟩, ?_, ?_⟩
  · have hcomponent (a : Fin 2) : ‖w a‖ ≤ (1 + A + D) * ‖u a‖ := by
      let e := lower (u a) - (v a).val
      have hn : ‖e‖ ≤ ‖poissonVolumeValue e‖ + gradNorm e := by
        apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (gradNorm_nonneg _))).mp
        rw [definition_1_4]
        change ‖poissonVolumeValue e‖ ^ 2 + gradNorm e ^ 2 ≤ _
        nlinarith only [mul_nonneg (norm_nonneg (poissonVolumeValue e)) (gradNorm_nonneg e)]
      have hm : ‖poissonVolumeValue e‖ ≤ D * ‖u a‖ :=
        (hmass a).trans (mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh₂ hD) (norm_nonneg _))
      have ha : gradNorm e ≤ A * ‖u a‖ :=
        (hgrad a).trans (mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hA) (norm_nonneg _))
      have hl : ‖lower (u a)‖ ≤ ‖u a‖ := norm_toLowerOrder_le (by decide : 1 ≤ 2) (u a)
      change ‖(v a).val‖ ≤ _
      rw [show (v a).val = lower (u a) - e by dsimp [e]; abel]
      exact (norm_sub_le _ _).trans (by nlinarith only [hn, hm, ha, hl])
    change ‖w‖ ≤ _
    exact (norm_le_component_sum w).trans
      (by rw [mul_add]; exact add_le_add (hcomponent 0) (hcomponent 1))
  · change ‖I (stokesVelocityOfH2 G u) - I w‖ ≤ _
    refine (norm_le_component_sum _).trans ?_
    have hm (a : Fin 2) :
        ‖(I (stokesVelocityOfH2 G u) - I w) a‖ ≤ D * h ^ 2 * ‖u a‖ := by
      change ‖poissonVolumeValue (lower (u a)) - poissonVolumeValue (v a).val‖ ≤ _
      rw [← map_sub]
      exact hmass a
    rw [mul_add]
    exact add_le_add (hm 0) (hm 1)

set_option maxHeartbeats 1900000 in
-- Use the actual unconstrained bilinear pressure interpolant on each level.
/-- A physical $H^2$ pressure has bilinear square interpolants with first-order
weak-gradient error, with a constant common to all levels and initial grids. -/
theorem fractionalStepSquareQ1_h2_gradientApprox :
    ∃ C ≥ 0, ∀ m j (p : H₂), ∃ q : (M[m,j]).q1Space,
      ‖fractionalStepWeakGradient G q.val - fractionalStepWeakGradient G (lower p)‖ ≤
        C * h[m,j] * ‖p‖ := by
  obtain ⟨C, hC, hApprox⟩ := poissonQ1Interpolation_gradNorm_le
  refine ⟨C, hC, fun m j p => ?_⟩
  obtain ⟨_, _, _, _, _, _, hrep⟩ :=
    SobolevEuclidean.exists_forall_continuous_ae_eq_of_order_of_hasSobolevExtension
      (m := 2) (p := 2) (rectangularCavity_isSobolevExtensionDomainAll zero_lt_one zero_lt_one)
      (Or.inl (le_refl (2 : ℕ))) (by norm_num)
  obtain ⟨f, hfc, hf, _, _⟩ := hrep p
  let M := M[m,j]
  let h := h[m,j]
  have hh : 0 < h := poissonSquareLevelWidth_pos m j
  have ha i : (M.cells i).aspect ≤ 1 := by
    rw [poissonSquareLevelMesh_cells]
    change max (h / h) (h / h) ≤ 1
    simp [hh.ne']
  have hs i : (M.cells i).size ≤ h := by
    rw [poissonSquareLevelMesh_cells]
    simp [PoissonRectangle.size, poissonUniformSquareCell, h]
  refine ⟨⟨M.q1Interp f, M.q1Interp_mem f⟩, ?_⟩
  have hn (g : H) : ‖fractionalStepWeakGradient G g‖ = gradNorm g := by
    apply (sq_eq_sq₀ (norm_nonneg _) (gradNorm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, fractionalStepWeakGradient_inner,
      Elliptic.dirichletForm_self_eq_gradNorm_sq]
  change ‖fractionalStepWeakGradient G (M.q1Interp f) - fractionalStepWeakGradient G (lower p)‖ ≤ _
  rw [norm_sub_rev, ← map_sub, hn]
  have hi := hApprox M.toPoissonRectanglePartition p f hf hfc.continuousOn _
    (M.fn_q1Interp_on_cell f) 1 h zero_le_one hh.le ha hs
  rw [mul_one] at hi
  have hHess : Real.sqrt (poissonHessianSq p) ≤ ‖p‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    have hz : 0 ≤ poissonHessianSq p := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt hz, definition_1_8]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact hi.trans (mul_le_mul_of_nonneg_left hHess (mul_nonneg hC hh.le))

set_option maxHeartbeats 2800000 in
-- Approximate the pressure and its compatible gradient independently on the same grid.
/-- When the pressure gradient has a no-slip $H^2$ realization, the comparison
pressure on each square grid can be chosen with first-order gradient error
and a mesh-uniform Sobolev bound on its exact mass correction. -/
theorem fractionalStepSquare_compatiblePressure_massCorrection :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ m j (p : H₂) (g : Fin 2 → H₂),
      fractionalStepWeakGradient G (lower p) = I (stokesVelocityOfH2 G g) →
      stokesBoundaryTrace G T univ (stokesVelocityOfH2 G g) = 0 →
      ∃ q : (M[m,j]).q1Space,
        ‖fractionalStepWeakGradient G q.val - fractionalStepWeakGradient G (lower p)‖ ≤
          C * h[m,j] * ‖p‖ ∧
        ∃ hq : weakDeriv q.val 0 ∈ Y[m,j],
          let φ := stokesFittedTaylorHoodVelocityBasis (M[m,j])
          let ψ := stokesFittedTaylorHoodFullPressureBasis (M[m,j])
          let a := ψ.equivFun ⟨weakDeriv q.val 0, hq⟩
          ‖fractionalStepMassCorrection φ ψ a‖ ≤ K * (‖p‖ + ‖g 0‖ + ‖g 1‖) := by
  obtain ⟨A, hA, hInv⟩ := fractionalStepSquareQ2_inverse
  obtain ⟨E, D, hE, hD, hV⟩ := fractionalStepSquareQ2_h2_massApprox
  obtain ⟨C, hC, hP⟩ := fractionalStepSquareQ1_h2_gradientApprox
  refine ⟨C, E + 2 * A * (C + D), hC, by positivity, fun m j p g hg ht => ?_⟩
  obtain ⟨q, hq⟩ := hP m j p
  obtain ⟨w, hw, hmass⟩ := hV m j g ht
  have hmem : weakDeriv q.val 0 ∈ Y[m,j] :=
    ⟨q.val, q.property, fnL_eq_weakDeriv_zero q.val⟩
  refine ⟨q, hq, hmem, ?_⟩
  intro φ ψ a
  let h := h[m,j]
  let S := ‖g 0‖ + ‖g 1‖
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hh : 0 < h := poissonSquareLevelWidth_pos m j
  have hN (v : X[m,j]) : pressureGradientNormalTrace T univ v = 0 := by
    apply pressureGradientNormalTrace_eq_zero_of_components
    intro i
    simp [Chapter01.poissonBoundaryTrace,
      (T).traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top (v.property i).2]
  have ha : weakDeriv q.val 0 = (ψ.equivFun.symm a : P) := by
    simp only [a, LinearEquiv.symm_apply_apply, Submodule.coe_mk]
  have he : ‖fractionalStepWeakGradient G q.val - I w‖ ≤ C * h * ‖p‖ + D * h ^ 2 * S := by
    rw [show fractionalStepWeakGradient G q.val - I w =
      (fractionalStepWeakGradient G q.val - fractionalStepWeakGradient G (lower p)) +
        (I (stokesVelocityOfH2 G g) - I w) by rw [hg]; abel]
    exact (norm_add_le _ _).trans (add_le_add hq hmass)
  have hbound := fractionalStepMassCorrection_sobolev_le_of_approximant T φ ψ a q.val
    ha hN (div_nonneg hA hh.le) (hInv m j) w
  calc
    ‖fractionalStepMassCorrection φ ψ a‖ ≤
        E * S + 2 * (A / h) * (C * h * ‖p‖ + D * h ^ 2 * S) :=
      hbound.trans (add_le_add hw (mul_le_mul_of_nonneg_left he (by positivity)))
    _ = E * S + 2 * A * (C * ‖p‖ + D * h * S) := by field_simp [hh.ne']
    _ ≤ E * S + 2 * A * (C * ‖p‖ + D * S) := by
      have hh' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (width_le_one m j) hD) hS
      rw [mul_one] at hh'
      gcongr
    _ ≤ (E + 2 * A * (C + D)) * (‖p‖ + ‖g 0‖ + ‖g 1‖) := by
      rw [show ‖p‖ + ‖g 0‖ + ‖g 1‖ = ‖p‖ + S from add_assoc _ _ _]
      have h₁ := mul_nonneg hE (norm_nonneg p)
      have h₂ := mul_nonneg (mul_nonneg hA hC) hS
      have h₃ := mul_nonneg (mul_nonneg hA hD) (norm_nonneg p)
      nlinarith only [h₁, h₂, h₃]

end

end ElmanSilvesterWathen.Chapter09
