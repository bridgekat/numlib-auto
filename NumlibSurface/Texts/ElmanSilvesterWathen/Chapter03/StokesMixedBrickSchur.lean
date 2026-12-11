/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.TensorPressureMass
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section05

/-!
# Elman, Silvester and Wathen, Chapter 3: Mixed-boundary Schur upper bound on a brick

A trilinear velocity vanishing on one face of a cube gives a counterexample to carrying over the
planar mixed-boundary constant of Remark 3.30. This material accompanies Chapter 3 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Matrix MeasureTheory Module SobolevMultiIndex Set TopologicalSpace
open scoped ContDiff Matrix

noncomputable section

local notation "V" => FlowSpace 3

private def coord (i : Fin 3) : V →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The open reference cube for the mixed Stokes example. -/
def stokesMixedBrick : Opens V :=
  ⟨WithLp.ofLp ⁻¹' univ.pi (fun _ : Fin 3 => Ioo (-1 : ℝ) 1), by
    exact (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)).preimage
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ))⟩

private theorem brick_bounded : Bornology.IsBounded (stokesMixedBrick : Set V) := by
  refine (Chapter04.AffineQ1Box.isCompact_reference 3).isBounded.subset ?_
  intro x hx
  exact mem_univ_pi.mpr fun i => Ioo_subset_Icc_self (mem_univ_pi.mp hx i)

/-- Trilinear test velocity, with the left face as essential boundary. -/
def stokesMixedBrickVelocity (i : Fin 3) (x : V) : ℝ :=
  (![coord 0 x + 1, (coord 0 x + 1) * coord 1 x, (coord 0 x + 1) * coord 2 x] :
    Fin 3 → ℝ) i

/-- The continuous boundary values vanish on the entire left face. -/
theorem stokesMixedBrickVelocity_left (x : V) (hx : x 0 = -1) (i : Fin 3) :
    stokesMixedBrickVelocity i x = 0 := by
  have hc : coord 0 x = -1 := hx
  fin_cases i <;> norm_num [stokesMixedBrickVelocity, hc]

private theorem velocity_smooth (i : Fin 3) :
    ContDiff ℝ ∞ (stokesMixedBrickVelocity i) := by
  have h : ContDiff ℝ ∞ (fun x : V => coord 0 x + 1) := (coord 0).contDiff.add contDiff_const
  fin_cases i
  · exact h
  · exact h.mul (coord 1).contDiff
  · exact h.mul (coord 2).contDiff

private def deriv (i j : Fin 3) (x : V) : ℝ :=
  (![![(1 : ℝ), 0, 0], ![coord 1 x, coord 0 x + 1, 0],
    ![coord 2 x, 0, coord 0 x + 1]] : Fin 3 → Fin 3 → ℝ) i j

private theorem coord_basis (i j : Fin 3) :
    coord i (EuclideanSpace.single j (1 : ℝ) : V) = if j = i then 1 else 0 := by
  simp [coord, EuclideanSpace.single, PiLp.single_apply, eq_comm]

private theorem velocity_fderiv (i j : Fin 3) (x : V) :
    fderiv ℝ (stokesMixedBrickVelocity i) x (EuclideanSpace.single j 1) = deriv i j x := by
  have h₀ : HasFDerivAt (fun x : V => coord 0 x + 1) (coord 0) x :=
    (coord 0).hasFDerivAt.add_const 1
  fin_cases i
  · change fderiv ℝ (fun x : V => coord 0 x + 1) x (EuclideanSpace.single j 1) = _
    rw [h₀.fderiv, coord_basis]
    fin_cases j <;> simp [deriv]
  · change fderiv ℝ (fun x : V => (coord 0 x + 1) * coord 1 x) x
      (EuclideanSpace.single j 1) = _
    have h := (h₀.mul (coord 1).hasFDerivAt).fderiv
    change fderiv ℝ (fun y : V => (coord 0 y + 1) * coord 1 y) x = _ at h
    rw [h]
    fin_cases j <;> simp [deriv, coord_basis]
  · change fderiv ℝ (fun x : V => (coord 0 x + 1) * coord 2 x) x
      (EuclideanSpace.single j 1) = _
    have h := (h₀.mul (coord 2).hasFDerivAt).fderiv
    change fderiv ℝ (fun y : V => (coord 0 y + 1) * coord 2 y) x = _ at h
    rw [h]
    fin_cases j <;> simp [deriv, coord_basis]

private theorem cube_integral (f : Fin 3 → ℝ → ℝ) :
    (∫ x in (stokesMixedBrick : Set V), ∏ i, f i (x i)) =
      ∏ i, ∫ t in Ioo (-1 : ℝ) 1, f i t := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  change (∫ x in WithLp.ofLp ⁻¹' univ.pi (fun _ : Fin 3 => Ioo (-1 : ℝ) 1),
    (fun y : Fin 3 → ℝ => ∏ i, f i (y i)) x.ofLp) = _
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_preimage_emb e.measurableEmbedding
    (fun y : Fin 3 → ℝ => ∏ i, f i (y i))]
  change (∫ x, _ ∂((Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict
    (univ.pi fun _ => Ioo (-1 : ℝ) 1))) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

private theorem cube_integral_coord (i : Fin 3) (f : ℝ → ℝ) :
    (∫ x in (stokesMixedBrick : Set V), f (coord i x)) =
      4 * ∫ t in Ioo (-1 : ℝ) 1, f t := by
  have hconst : (∫ _ in Ioo (-1 : ℝ) 1, (1 : ℝ)) = 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_const]
    norm_num
  have htwo (t : ℝ) : 2 * (2 * t) = 4 * t := by ring
  fin_cases i
  · simpa [Fin.prod_univ_three, hconst, coord, mul_assoc, mul_left_comm, mul_comm, htwo] using
      (cube_integral ![f, fun _ => 1, fun _ => 1])
  · simpa [Fin.prod_univ_three, hconst, coord, mul_assoc, mul_left_comm, mul_comm, htwo] using
      (cube_integral ![fun _ => 1, f, fun _ => 1])
  · simpa [Fin.prod_univ_three, hconst, coord, mul_assoc, mul_left_comm, mul_comm, htwo] using
      (cube_integral ![fun _ => 1, fun _ => 1, f])

private theorem axis_affine_sq (a b : ℝ) :
    (∫ t in Ioo (-1 : ℝ) 1, (a * t + b) ^ 2) =
      (2 / 3) * a ^ 2 + 2 * b ^ 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  let F (t : ℝ) := (a ^ 2 / 3) * t ^ 3 + (a * b) * t ^ 2 + b ^ 2 * t
  have hF (t : ℝ) : HasDerivAt F ((a * t + b) ^ 2) t := by
    have h := (((hasDerivAt_pow 3 t).const_mul (a ^ 2 / 3)).add
      ((hasDerivAt_pow 2 t).const_mul (a * b))).add ((hasDerivAt_id t).const_mul (b ^ 2))
    apply h.congr_deriv
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    ((by fun_prop : Continuous (fun t : ℝ => (a * t + b) ^ 2)).intervalIntegrable _ _)]
  norm_num [F]
  ring

private theorem norm_sq_of_ae
    (u : StokesPressure stokesMixedBrick) (f : V → ℝ)
    (h : (u : V → ℝ) =ᵐ[volume.restrict stokesMixedBrick] f) :
    ‖u‖ ^ 2 = ∫ x in (stokesMixedBrick : Set V), f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (h.mono fun x hx => by simp [hx, pow_two])

private def mixedBrickVelocity : StokesVelocity stokesMixedBrick :=
  WithLp.toLp 2 fun i => (SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 1) (p := 2)
    brick_bounded (velocity_smooth i)).choose

private theorem mixedBrickVelocity_representative (i : Fin 3) :
    fn (mixedBrickVelocity i) =ᵐ[volume.restrict stokesMixedBrick] stokesMixedBrickVelocity i :=
  (SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 1) (p := 2)
    brick_bounded (velocity_smooth i)).choose_spec

private theorem mixedBrickVelocity_deriv (i j : Fin 3) :
    (weakDeriv (mixedBrickVelocity i) (MultiIndexLE.single j) : V → ℝ)
      =ᵐ[volume.restrict stokesMixedBrick] deriv i j :=
  (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn stokesMixedBrick
    ((velocity_smooth i).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffOn
    (mixedBrickVelocity_representative i) j).mono
    (fun x hx => hx.trans (velocity_fderiv i j x))

private theorem cube_affine_sq (i : Fin 3) (a b : ℝ) :
    (∫ x in (stokesMixedBrick : Set V), (a * coord i x + b) ^ 2) =
      4 * ((2 / 3) * a ^ 2 + 2 * b ^ 2) := by
  rw [cube_integral_coord i (fun t => (a * t + b) ^ 2), axis_affine_sq]

private theorem cube_const_sq :
    (∫ _ in (stokesMixedBrick : Set V), (1 : ℝ)) = 8 := by
  convert cube_affine_sq 0 0 1 using 1 <;> norm_num

private theorem cube_coord_sq (i : Fin 3) :
    (∫ x in (stokesMixedBrick : Set V), coord i x ^ 2) = 8 / 3 := by
  convert cube_affine_sq i 1 0 using 1 <;> norm_num

private theorem cube_shifted_coord_sq :
    (∫ x in (stokesMixedBrick : Set V), (coord 0 x + 1) ^ 2) = 32 / 3 := by
  convert cube_affine_sq 0 1 1 using 1 <;> norm_num

private theorem mixedBrickVelocity_energy :
    stokesVelocityForm stokesMixedBrick mixedBrickVelocity mixedBrickVelocity = 104 / 3 := by
  simp only [stokesVelocityForm_apply, Elliptic.dirichletForm_self_eq]
  simp_rw [fun i j => norm_sq_of_ae _ _ (mixedBrickVelocity_deriv i j)]
  simp only [Fin.sum_univ_three]
  have hc : volume.real (stokesMixedBrick : Set V) = 8 := by simpa using cube_const_sq
  norm_num [deriv, hc, cube_coord_sq, cube_shifted_coord_sq]

private theorem mixedBrickVelocity_divergence :
    (stokesDivergence stokesMixedBrick mixedBrickVelocity : V → ℝ)
      =ᵐ[volume.restrict stokesMixedBrick] (fun x => 2 * coord 0 x + 3) := by
  rw [stokesDivergence_apply, Fin.sum_univ_three]
  let a (i : Fin 3) := weakDeriv (mixedBrickVelocity i) (MultiIndexLE.single i)
  change ((a 0 + a 1 + a 2 : StokesPressure stokesMixedBrick) : V → ℝ) =ᵐ[_] _
  filter_upwards [Lp.coeFn_add (a 0 + a 1) (a 2), Lp.coeFn_add (a 0) (a 1),
    mixedBrickVelocity_deriv 0 0, mixedBrickVelocity_deriv 1 1,
    mixedBrickVelocity_deriv 2 2] with x h h' h₀ h₁ h₂
  change a 0 x = _ at h₀
  change a 1 x = _ at h₁
  change a 2 x = _ at h₂
  rw [h, Pi.add_apply, h', Pi.add_apply, h₀, h₁, h₂]
  change 1 + (coord 0 x + 1) + (coord 0 x + 1) = _
  ring

private theorem mixedBrickVelocity_divergence_energy :
    ‖stokesDivergence stokesMixedBrick mixedBrickVelocity‖ ^ 2 = 248 / 3 := by
  rw [norm_sq_of_ae _ _ mixedBrickVelocity_divergence, cube_affine_sq]
  norm_num

private def mixedBrickPressure : StokesPressure stokesMixedBrick :=
  stokesDivergence stokesMixedBrick mixedBrickVelocity

private theorem mixedBrickVelocity_ne : mixedBrickVelocity ≠ 0 := by
  intro h
  have ha := mixedBrickVelocity_energy
  rw [h, map_zero] at ha
  norm_num at ha

private theorem mixedBrickPressure_ne : mixedBrickPressure ≠ 0 := by
  intro h
  have ha := mixedBrickVelocity_divergence_energy
  change ‖mixedBrickPressure‖ ^ 2 = _ at ha
  rw [h, norm_zero] at ha
  norm_num at ha

private def mixedBrickVelocityBasis :
    Basis Unit ℝ (ℝ ∙ mixedBrickVelocity) :=
  FiniteDimensional.basisSingleton Unit (finrank_span_singleton mixedBrickVelocity_ne)
    ⟨mixedBrickVelocity, Submodule.mem_span_singleton_self _⟩
    (fun h => mixedBrickVelocity_ne (congrArg Subtype.val h))

private def mixedBrickPressureBasis :
    Basis Unit ℝ (ℝ ∙ mixedBrickPressure) :=
  FiniteDimensional.basisSingleton Unit (finrank_span_singleton mixedBrickPressure_ne)
    ⟨mixedBrickPressure, Submodule.mem_span_singleton_self _⟩
    (fun h => mixedBrickPressure_ne (congrArg Subtype.val h))

/-- Galerkin data for the span of the trilinear velocity and its affine
divergence. The ideal stabilization is the pressure mass. -/
def stokesMixedBrickMatrices : StokesMatrixForms Unit Unit :=
  let U := mixedBrickVelocityBasis
  let P := mixedBrickPressureBasis
  stokesMatrixForms stokesMixedBrick U P (stokesMatrixForms stokesMixedBrick U P 0).pressureMass

private theorem mixedBrick_stiffness_entry (i j : Unit) :
    stokesMixedBrickMatrices.velocity i j = 104 / 3 := by
  simp [stokesMixedBrickMatrices, stokesMatrixForms, mixedStokesStiffness,
    mixedBrickVelocityBasis, mixedBrickVelocity_energy]

private theorem mixedBrick_pressure_entry (i j : Unit) :
    stokesMixedBrickMatrices.pressureMass i j = 248 / 3 := by
  simp only [stokesMixedBrickMatrices, stokesMatrixForms, stokesPressureMass,
    mixedBrickPressureBasis, FiniteDimensional.basisSingleton_apply]
  change inner ℝ mixedBrickPressure mixedBrickPressure = _
  rw [real_inner_self_eq_norm_sq, mixedBrickPressure, mixedBrickVelocity_divergence_energy]

private theorem mixedBrick_divergence_entry (i j : Unit) :
    stokesMixedBrickMatrices.divergence i j = -(248 / 3) := by
  simp only [stokesMixedBrickMatrices, stokesMatrixForms, mixedStokesDivergence,
    mixedBrickVelocityBasis, mixedBrickPressureBasis,
    FiniteDimensional.basisSingleton_apply]
  change -inner ℝ mixedBrickPressure mixedBrickPressure = _
  rw [real_inner_self_eq_norm_sq, mixedBrickPressure, mixedBrickVelocity_divergence_energy]

/-- The mixed brick example has positive stiffness and ideal stabilization. -/
theorem stokesMixedBrickMatrices_ideal :
    stokesMixedBrickMatrices.velocity.PosDef ∧
      stokesMixedBrickMatrices.stabilization = stokesMixedBrickMatrices.pressureMass ∧
      stokesMixedBrickMatrices.pressureMass.PosDef := by
  refine ⟨?_, rfl, stokesMatrixForms_pressureMass_posDef stokesMixedBrick _ _ _⟩
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) ?_
  · ext i j
    simp only [transpose_apply, mixedBrick_stiffness_entry]
  · intro q hq
    have hn : q () ≠ 0 := by
      intro h
      apply hq
      funext i
      cases i
      exact h
    simpa [dotProduct, mulVec, Fintype.sum_unique, mixedBrick_stiffness_entry,
      mul_left_comm] using mul_pos (by norm_num : 0 < (104 / 3 : ℝ)) (mul_self_pos.mpr hn)

/-- The brick Galerkin pair violates the planar mixed upper bound of three.
Its stabilized Schur-to-mass quotient is exactly $44/13$. -/
theorem stokesMixedBrickMatrices_schurRatio :
    let M := stokesMixedBrickMatrices
    let q : Unit → ℝ := 1
    let S := stokesStabilizedSchur M.velocity M.divergence M.stabilization
    (q ⬝ᵥ (S *ᵥ q)) / (q ⬝ᵥ (M.pressureMass *ᵥ q)) = 44 / 13 := by
  have hC (i j : Unit) :
      stokesMixedBrickMatrices.stabilization i j = 248 / 3 :=
    mixedBrick_pressure_entry i j
  simp [stokesStabilizedSchur, stokesPressureSchur, dotProduct, mulVec, Matrix.mul_apply,
    mixedBrick_stiffness_entry, mixedBrick_divergence_entry,
    mixedBrick_pressure_entry, hC, Ring.inverse_eq_inv]
  norm_num

/-- **Remark 3.30** of [elman2014finite], mixed-boundary correction.
The explicit brick pair is ideally stabilized and has generalized inf–sup
constant at least one. Its upper Rayleigh quotient exceeds the printed planar
constant three. In dimension three the general bound from
`stokesStabilizedSchurRayleigh_mixed` is four. -/
theorem remark_3_30 :
    let M := stokesMixedBrickMatrices
    let q : Unit → ℝ := 1
    let S := stokesStabilizedSchur M.velocity M.divergence M.stabilization
    (∀ r : Unit → ℝ, Real.sqrt (r ⬝ᵥ (M.pressureMass *ᵥ r)) ≤
      stokesStabilizedInfSup M.velocity M.divergence M.stabilization r) ∧
      3 < (q ⬝ᵥ (S *ᵥ q)) / (q ⬝ᵥ (M.pressureMass *ᵥ q)) := by
  constructor
  · intro r
    rw [stokesStabilizedInfSup, stokesMixedBrickMatrices_ideal.2.1]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  · rw [stokesMixedBrickMatrices_schurRatio]
    norm_num

end

end ElmanSilvesterWathen.Chapter03
