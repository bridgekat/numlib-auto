/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementPressureSplit
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesZeroExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesBogovskiiRightInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FourCellQuadrilateralMacroelement

/-! # Disjoint physical assembly of the quadrilateral macroelement tests -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter08 ContinuousLinearMap Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
variable {Ω : Opens V} {A : Type*} (M : StokesElementPartition Ω A)
local notation "D[" a "]" => M.cell a
local notation "μ[" a "]" => volume.restrict (M.cell a : Set V)
local notation "μΩ" => volume.restrict (Ω : Set V)

private theorem measure_le (a : A) : (μ[a]) ≤ μΩ :=
  Measure.restrict_mono (M.cell_le a) le_rfl

/-- Volume restriction of the physical pressure to the open macroelement. -/
def stokesMacroelementRestrictPressure (a : A) : StokesPressure Ω →L[ℝ] StokesPressure (D[a]) :=
  Lp.monoMeasureL (measure_le M a)

private theorem restrictPressure_ae (a : A) (p : StokesPressure Ω) :
    (stokesMacroelementRestrictPressure M a p : V → ℝ) =ᵐ[μ[a]] p :=
  Lp.coeFn_monoMeasureL (measure_le M a) p

/-- Extension of a homogeneous local velocity preserves its physical pressure
work against the restriction of the ambient pressure. -/
theorem stokesMacroelement_pressureForm_zeroExtension (a : A)
    (p : StokesPressure Ω) (v : stokesZeroBoundaryVelocity (D[a])) :
    stokesPressureForm Ω p (stokesZeroExtension (M.cell_le a) v) =
      stokesPressureForm (D[a]) (stokesMacroelementRestrictPressure M a p) v := by
  change ⟪p, stokesDivergence Ω (stokesZeroExtension (M.cell_le a) v)⟫_ℝ =
    ⟪stokesMacroelementRestrictPressure M a p, stokesDivergence (D[a]) v⟫_ℝ
  rw [L2.inner_eq_integral_mul, L2.inner_eq_integral_mul]
  let f : V → ℝ := stokesDivergence (D[a]) v
  have h := stokesDivergence_zeroExtension (M.cell_le a) v
  have he : (fun x => p x * (D[a] : Set V).indicator f x) =
      (D[a] : Set V).indicator (fun x => p x * f x) := by
    funext x
    by_cases hx : x ∈ (D[a] : Set V) <;> simp [hx]
  rw [integral_congr_ae (h.mono fun x hx => congrArg (p x * ·) hx), he,
    integral_indicator (D[a]).isOpen.measurableSet,
    Measure.restrict_restrict_of_subset (M.cell_le a)]
  exact integral_congr_ae ((restrictPressure_ae M a p).symm.mono fun x hx =>
    congrArg (· * f x) hx)

private theorem derivative_zeroExtension (a : A) (v : stokesZeroBoundaryVelocity (D[a]))
    (i j : Fin 2) :
    (weakDeriv ((stokesZeroExtension (M.cell_le a) v : StokesVelocity Ω) i)
      (MultiIndexLE.single j) : V → ℝ) =ᵐ[μΩ]
      (D[a] : Set V).indicator
        (weakDeriv ((v : StokesVelocity (D[a])) i) (MultiIndexLE.single j)) :=
  SobolevEuclideanZero.weakDeriv_extendZeroWithin_single ENNReal.ofNat_ne_top (M.cell_le a)
    ⟨(v : StokesVelocity (D[a])) i, v.property i⟩ j

set_option maxHeartbeats 1200000 in
-- Compare both weak derivative products under the same restricted measure.
private theorem energy_zeroExtension_self (a : A) (v : stokesZeroBoundaryVelocity (D[a])) :
    stokesVelocityForm Ω (stokesZeroExtension (M.cell_le a) v)
        (stokesZeroExtension (M.cell_le a) v) = stokesVelocityForm (D[a]) v v := by
  rw [stokesVelocityForm_apply, stokesVelocityForm_apply]
  simp only [Elliptic.dirichletForm_apply_inner, L2.inner_eq_integral_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let f : V → ℝ := weakDeriv ((v : StokesVelocity (D[a])) i) (MultiIndexLE.single j)
  have h := derivative_zeroExtension M a v i j
  have he : (fun x => (D[a] : Set V).indicator f x * (D[a] : Set V).indicator f x) =
      (D[a] : Set V).indicator (fun x => f x * f x) := by
    funext x
    by_cases hx : x ∈ (D[a] : Set V) <;> simp [hx]
  rw [integral_congr_ae (h.mono fun _ hx => congrArg (fun y : ℝ => y * y) hx), he,
    integral_indicator (D[a]).isOpen.measurableSet,
    Measure.restrict_restrict_of_subset (M.cell_le a)]

private theorem energy_zeroExtension_cross {a b : A}
    (h : Disjoint (D[a] : Set V) (D[b] : Set V))
    (v : stokesZeroBoundaryVelocity (D[a])) (w : stokesZeroBoundaryVelocity (D[b])) :
    stokesVelocityForm Ω (stokesZeroExtension (M.cell_le a) v)
      (stokesZeroExtension (M.cell_le b) w) = 0 := by
  rw [stokesVelocityForm_apply]
  simp only [Elliptic.dirichletForm_apply_inner, L2.inner_eq_integral_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  apply integral_eq_zero_of_ae
  filter_upwards [derivative_zeroExtension M a v i j, derivative_zeroExtension M b w i j]
    with x hx hy
  rw [hx, hy]
  by_cases hxa : x ∈ (D[a] : Set V)
  · have hxb : x ∉ (D[b] : Set V) := fun hm => Set.disjoint_left.mp h hxa hm
    rw [indicator_of_notMem hxb, mul_zero]
    rfl
  · rw [indicator_of_notMem hxa, zero_mul]
    rfl

section FiniteSum

variable [Fintype A]

/-- The sum of homogeneous, disjoint macroelement extensions has exactly the
sum of the squared local gradient norms. -/
theorem stokesMacroelement_zeroExtension_sum_gradientNorm_sq
    (hD : Pairwise fun a b => Disjoint (D[a] : Set V) (D[b] : Set V))
    (v : ∀ a, stokesZeroBoundaryVelocity (D[a])) :
    stokesVelocityGradientNorm (∑ a, (stokesZeroExtension (M.cell_le a) (v a) :
      StokesVelocity Ω)) ^ 2 =
      ∑ a, stokesVelocityGradientNorm (v a : StokesVelocity (D[a])) ^ 2 := by
  classical
  simp_rw [← stokesVelocityForm_self_eq_gradientNorm_sq]
  rw [map_sum]
  simp only [sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · exact energy_zeroExtension_self M a (v a)
  · intro b _ hab
    exact energy_zeroExtension_cross M (hD hab) (v b) (v a)
  · simp

private theorem pressure_norm_sq_sum (p : StokesPressure Ω) :
    ‖p‖ ^ 2 = ∑ a, ‖stokesMacroelementRestrictPressure M a p‖ ^ 2 := by
  simp_rw [L2.norm_sq_eq_integral_sq, pow_two]
  rw [M.integral_mul_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact integral_congr_ae ((restrictPressure_ae M a p).symm.mul (restrictPressure_ae M a p).symm)

end FiniteSum

set_option maxHeartbeats 1200000 in
-- The pressure fluctuation and the ambient coarse pressure share the same fitted volume partition.
/-- Physical assembly in (3.123)–(3.125). If the physical restrictions of
a fluctuation have a common local test, the zero-extended tests give the
ambient estimate with the same constant. They annihilate all patchwise
constant pressures. Membership in a prescribed discrete velocity space
is supplied by its zero-extension inclusion. -/
theorem stokesMacroelement_assemble_fluctuation
    [Finite A] [∀ a, IsFiniteMeasure (μ[a])]
    (hD : Pairwise fun a b => Disjoint (D[a] : Set V) (D[b] : Set V))
    (X : Submodule ℝ (StokesVelocity Ω)) (p r : StokesPressure Ω) (γ : ℝ)
    (hcoarse : ∀ a, ∃ c : ℝ, stokesMacroelementRestrictPressure M a (p - r) =
      c • stokesConstantPressure (D[a]))
    (hloc : ∀ a, ∃ v : stokesZeroBoundaryVelocity (D[a]),
      (stokesZeroExtension (M.cell_le a) v : StokesVelocity Ω) ∈ X ∧
      stokesVelocityGradientNorm (v : StokesVelocity (D[a])) ≤
        ‖stokesMacroelementRestrictPressure M a r‖ ∧
      γ * ‖stokesMacroelementRestrictPressure M a r‖ ^ 2 ≤
        stokesPressureForm (D[a]) (stokesMacroelementRestrictPressure M a r) v) :
    ∃ v : X, stokesVelocityGradientNorm (v : StokesVelocity Ω) ≤ ‖r‖ ∧
      γ * ‖r‖ ^ 2 ≤ stokesPressureForm Ω p v ∧
      ∀ q : StokesPressure Ω,
        (∀ a, ∃ c : ℝ, stokesMacroelementRestrictPressure M a q =
          c • stokesConstantPressure (D[a])) → stokesPressureForm Ω q v = 0 := by
  let : Fintype A := Fintype.ofFinite _
  choose w hX hg hwork using hloc
  let z (a : A) : StokesVelocity Ω := stokesZeroExtension (M.cell_le a) (w a)
  let v : X := ⟨∑ a, z a, Submodule.sum_mem X fun a _ => hX a⟩
  have hzero (q : StokesPressure Ω)
      (hq : ∀ a, ∃ c : ℝ, stokesMacroelementRestrictPressure M a q =
        c • stokesConstantPressure (D[a])) : stokesPressureForm Ω q v = 0 := by
    change stokesPressureForm Ω q (∑ a, z a) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    obtain ⟨c, hc⟩ := hq a
    rw [show z a = stokesZeroExtension (M.cell_le a) (w a) from rfl,
      stokesMacroelement_pressureForm_zeroExtension M a, hc, map_smul, smul_apply]
    have hm := stokesDivergence_mem_meanZero_of_zeroBoundary (d := 0) (Ω := D[a]) (w a)
    rw [show stokesPressureForm (D[a]) (stokesConstantPressure (D[a])) (w a) = 0 from
      (mem_stokesMeanZeroPressure_iff_inner (D[a]) _).mp hm, smul_zero]
  refine ⟨v, ?_, ?_, hzero⟩
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    change stokesVelocityGradientNorm (∑ a, z a) ^ 2 ≤ ‖r‖ ^ 2
    rw [stokesMacroelement_zeroExtension_sum_gradientNorm_sq M hD w, pressure_norm_sq_sum M]
    exact Finset.sum_le_sum fun a _ =>
      (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr (hg a)
  · have he : stokesPressureForm Ω p v = stokesPressureForm Ω r v := by
      have hz := hzero (p - r) hcoarse
      rw [map_sub, sub_apply, sub_eq_zero] at hz
      exact hz
    rw [he, pressure_norm_sq_sum M, Finset.mul_sum]
    change _ ≤ stokesPressureForm Ω r (∑ a, z a)
    rw [map_sum]
    refine Finset.sum_le_sum fun a _ => (hwork a).trans_eq ?_
    exact (stokesMacroelement_pressureForm_zeroExtension M a r (w a)).symm


section Projection

variable [∀ a, IsFiniteMeasure (volume.restrict (M.cell a : Set V))]

local notation "coarse" => stokesCellwisePZero M (fun _ => inferInstance)
local notation "hat[" a "]" => stokesCellConstantPressure M a inferInstance

private theorem local_one_ae (a : A) :
    (stokesConstantPressure (D[a]) : V → ℝ) =ᵐ[μ[a]] fun _ => 1 := by
  exact (memLp_const (μ := μ[a]) (p := 2) (1 : ℝ)).coeFn_toLp

private theorem hat_ae (a : A) :
    (hat[a] : V → ℝ) =ᵐ[μΩ] (D[a] : Set V).indicator (fun _ => 1) :=
  stokesCellPressureExtension_ae M a _ _

private theorem restrict_coarse (hD : Pairwise fun a b => Disjoint (D[a] : Set V) (D[b] : Set V))
    (q : StokesPressure Ω) (hq : q ∈ coarse) (a : A) :
    ∃ c : ℝ, stokesMacroelementRestrictPressure M a q = c • stokesConstantPressure (D[a]) := by
  let R := stokesMacroelementRestrictPressure M a
  let S : Submodule ℝ (StokesPressure (D[a])) := ℝ ∙ stokesConstantPressure (D[a])
  have hle : coarse ≤ S.comap R.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    change R (hat[b]) ∈ S
    have hb := (restrictPressure_ae M a (hat[b])).trans
      ((hat_ae M b).filter_mono (ae_mono (measure_le M a)))
    by_cases hab : a = b
    · subst b
      rw [show R (hat[a]) = stokesConstantPressure (D[a]) from by
        apply Lp.ext
        filter_upwards [hb, local_one_ae M a,
          ae_restrict_mem (D[a]).isOpen.measurableSet] with x hx hy hxa
        rw [hx, hy, indicator_of_mem hxa]]
      exact Submodule.mem_span_singleton_self _
    · rw [show R (hat[b]) = 0 from by
        apply Lp.ext
        have hz : ((0 : StokesPressure (D[a])) : V → ℝ) =ᵐ[μ[a]] 0 := Lp.coeFn_zero _ _ _
        filter_upwards [hb, hz, ae_restrict_mem (D[a]).isOpen.measurableSet] with x hx hy hxa
        rw [hx, hy, indicator_of_notMem (fun hb => Set.disjoint_left.mp (hD hab) hxa hb)]
        rfl]
      exact S.zero_mem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle hq)
  exact ⟨c, hc.symm⟩

private theorem inner_hat (p : StokesPressure Ω) (a : A) :
    ⟪p, hat[a]⟫_ℝ = ∫ x in (D[a] : Set V), p x := by
  rw [L2.inner_eq_integral_mul]
  have he (x : V) : p x * (D[a] : Set V).indicator (fun _ => (1 : ℝ)) x =
      (D[a] : Set V).indicator (fun y => p y) x := by
    by_cases hx : x ∈ (D[a] : Set V) <;> simp [hx]
  calc
    _ = ∫ x, (D[a] : Set V).indicator (fun y => p y) x ∂μΩ := by
      apply integral_congr_ae
      filter_upwards [hat_ae M a] with x hx
      rw [hx, he]
    _ = _ := by
      rw [integral_indicator (D[a]).isOpen.measurableSet,
        Measure.restrict_restrict_of_subset (M.cell_le a)]

private theorem restrict_fluctuation_meanZero
    [CompleteSpace coarse] (p : StokesPressure Ω) (a : A) :
    stokesMacroelementRestrictPressure M a (p - (coarse).starProjection p) ∈
      stokesMeanZeroPressure (D[a]) := by
  let r := p - (coarse).starProjection p
  apply (mem_stokesMeanZeroPressure (D[a]) _).2
  rw [integral_congr_ae (restrictPressure_ae M a r), ← inner_hat M]
  exact (coarse).starProjection_inner_eq_zero p (hat[a])
    (Submodule.subset_span (mem_range_self a))

/-- Exact pressure pairing preservation on the coarse space from preservation
of integrated divergence on each physical macroelement. -/
theorem stokesMacroelement_coarse_pairing_eq_of_integratedDivergence
    (q : StokesPressure Ω) (hq : q ∈ coarse) (u v : StokesVelocity Ω)
    (hm : ∀ a, (∫ x in (D[a] : Set V), stokesDivergence Ω u x) =
      ∫ x in (D[a] : Set V), stokesDivergence Ω v x) :
    stokesPressureForm Ω q u = stokesPressureForm Ω q v := by
  have he (w : StokesVelocity Ω) (a : A) :
      stokesPressureForm Ω (hat[a]) w = ∫ x in (D[a] : Set V), stokesDivergence Ω w x := by
    unfold stokesCellConstantPressure
    rw [stokesPressureForm_cellExtension]
    simp only [one_mul]
  let f := ((stokesPressureForm Ω).flip u - (stokesPressureForm Ω).flip v).toLinearMap
  have hl : coarse ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change stokesPressureForm Ω (hat[a]) u - stokesPressureForm Ω (hat[a]) v = 0
    rw [he, he, hm a, sub_self]
  exact sub_eq_zero.mp (hl hq)


/-- The ambient coarse projection restricts to a physical constant on
each disjoint macroelement and leaves a mean-zero local fluctuation. -/
theorem stokesMacroelement_projected_restriction
    [CompleteSpace coarse]
    (hD : Pairwise fun a b => Disjoint (D[a] : Set V) (D[b] : Set V))
    (p : StokesPressure Ω) (a : A) :
    (∃ c : ℝ, stokesMacroelementRestrictPressure M a ((coarse).starProjection p) =
        c • stokesConstantPressure (D[a])) ∧
      stokesMacroelementRestrictPressure M a (p - (coarse).starProjection p) ∈
        stokesMeanZeroPressure (D[a]) :=
  ⟨restrict_coarse M hD _ ((coarse).starProjection_apply_mem p) a,
    restrict_fluctuation_meanZero M p a⟩

/-- Matching a pressure's integral on each macroelement gives the
corresponding coarse physical pressure pairing. -/
theorem stokesMacroelement_coarse_pairing_eq_inner_of_moments
    (q : StokesPressure Ω) (hq : q ∈ coarse) (r : StokesPressure Ω)
    (v : StokesVelocity Ω)
    (h : ∀ a, (∫ x in (D[a] : Set V), stokesDivergence Ω v x) =
      ∫ x in (D[a] : Set V), r x) :
    stokesPressureForm Ω q v = ⟪r, q⟫_ℝ := by
  let F := ((stokesPressureForm Ω).flip v - innerSL ℝ r).toLinearMap
  have hF : coarse ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change stokesPressureForm Ω (hat[a]) v - ⟪r, hat[a]⟫_ℝ = 0
    rw [inner_hat M, ← h a]
    unfold stokesCellConstantPressure
    rw [stokesPressureForm_cellExtension]
    simp only [one_mul, sub_self]
  exact sub_eq_zero.mp (hF hq)

end Projection


section Four

open Chapter01

local notation "J" => Fin 2 × Fin 2

/-- Coarse constants on a finite fitted macroelement partition form a complete
subspace of the physical pressure space. -/
theorem stokesMacroelement_coarse_complete [Finite A] [∀ a, IsFiniteMeasure (μ[a])] :
    CompleteSpace (stokesCellwisePZero M
      (fun _ => inferInstance : ∀ a, IsFiniteMeasure (μ[a]))) := by
  let S := stokesCellwisePZero M
    (fun _ => inferInstance : ∀ a, IsFiniteMeasure (μ[a]))
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range _)
  exact FiniteDimensional.complete ℝ _

private theorem constant_mem_basis {D₀ : Opens V} [IsFiniteMeasure (volume.restrict (D₀ : Set V))]
    {P : PoissonConvexQuadrilateralMesh D₀ J}
    (basis : StokesQuadrilateralMacroelementBasis fourCellQuadPressureLabel
      fourCellQuadVelocityIncidence P) :
    stokesConstantPressure D₀ ∈ basis.pressureSpace := by
  let : Fintype P.q1Assembly.nodes := Fintype.ofFinite _
  have h : ∑ i, (basis.pressureBasis i : StokesPressure D₀) = stokesConstantPressure D₀ := by
    simp only [basis.pressureBasis_eq]
    rw [basis.pressureNode.sum_comp, stokesQuadrilateralQ1NodalPressure_sum]
  rw [← h]
  exact Submodule.sum_mem _ fun i _ => (basis.pressureBasis i).property

set_option maxHeartbeats 1300000 in
-- The pressure gauge is induced by the ambient orthogonal projection on physical coarse constants.
/-- The four-cell local criterion gives a uniform assembled fluctuation test on a
fitted patch partition. Each patch can have its own positive scale and translation.
The global discrete spaces provide the restriction and zero-extension inclusions. -/
theorem stokesFourCellMacroelement_uniform_fluctuation :
    ∃ ρ > 0, ∃ γ > 0, ∀ {Ω : Opens V} {A : Type*} [Finite A]
      (M : StokesElementPartition Ω A) [∀ a, IsFiniteMeasure (volume.restrict (M.cell a : Set V))]
      (_hD : Pairwise fun a b => Disjoint (M.cell a : Set V) (M.cell b : Set V))
      (P : ∀ a, PoissonConvexQuadrilateralMesh (M.cell a) J)
      (B : ∀ a, StokesQuadrilateralMacroelementBasis fourCellQuadPressureLabel
        fourCellQuadVelocityIncidence (P a))
      (hzero : ∀ a, (B a).velocitySpace ≤ stokesZeroBoundaryVelocity (M.cell a))
      (N : A → EnclosedQuadrilateralMacroelement fourCellQuadPressureLabel
        fourCellQuadVelocityIncidence)
      (c : A → V) (s : A → ℝ) (_hs : ∀ a, 0 < s a)
      (_hgeom : ∀ a e i, (P a).vertex e i = c a + s a • (N a).mesh.vertex e i)
      (_hnear : ∀ a, dist (N a).mesh.vertex fourCellQuadVertex < ρ)
      (X : Submodule ℝ (StokesVelocity Ω))
      (_hext : ∀ a (v : (B a).velocitySpace),
        (stokesZeroExtension (M.cell_le a) ⟨v, hzero a v.property⟩ : StokesVelocity Ω) ∈ X)
      (p : StokesPressure Ω)
      (_hrestrict : ∀ a, stokesMacroelementRestrictPressure M a p ∈ (B a).pressureSpace),
      let S := stokesCellwisePZero M
        (fun _ => inferInstance : ∀ a, IsFiniteMeasure (volume.restrict (M.cell a : Set V)))
      let _ : CompleteSpace S := stokesMacroelement_coarse_complete M
      let r := p - S.starProjection p
      ∃ v : X, stokesVelocityGradientNorm (v : StokesVelocity Ω) ≤ ‖r‖ ∧
        γ * ‖r‖ ^ 2 ≤ stokesPressureForm Ω p v ∧
        ∀ q ∈ S, stokesPressureForm Ω q v = 0 := by
  obtain ⟨ρ, hρ, γ, hγ, hloc⟩ := fourCellQuad_uniform_localDivergenceTest_near
  refine ⟨ρ, hρ, γ, hγ, ?_⟩
  intro Ω A _ M _ hD P B hzero N c s hs hgeom hnear X hext p hrestrict S hS r
  have hcoarse (a : A) : ∃ x : ℝ, stokesMacroelementRestrictPressure M a (p - r) =
      x • stokesConstantPressure (M.cell a) := by
    have he : p - r = S.starProjection p := by dsimp [r]; abel
    rw [he]
    exact restrict_coarse M hD _ (S.starProjection_apply_mem p) a
  have hr (a : A) : stokesMacroelementRestrictPressure M a r ∈ (B a).pressureSpace := by
    have hc : stokesMacroelementRestrictPressure M a (S.starProjection p) ∈
        (B a).pressureSpace := by
      obtain ⟨x, hx⟩ := restrict_coarse M hD (S.starProjection p)
        (S.starProjection_apply_mem p) a
      rw [hx]
      exact (B a).pressureSpace.smul_mem x (constant_mem_basis (B a))
    change stokesMacroelementRestrictPressure M a (p - S.starProjection p) ∈ (B a).pressureSpace
    rw [map_sub]
    exact (B a).pressureSpace.sub_mem (hrestrict a) hc
  obtain ⟨v, hv, hw, hz⟩ := stokesMacroelement_assemble_fluctuation M hD X p r γ hcoarse
    (fun a => by
      let _ : IsFiniteMeasure (volume.restrict ((N a).domain : Set V)) := (N a).finiteVolume
      let q : ↥((B a).pressureSpace ⊓ stokesMeanZeroPressure (M.cell a)) :=
        ⟨_, hr a, restrict_fluctuation_meanZero M p a⟩
      obtain ⟨va, hnorm, hwork⟩ :=
        stokesQuadrilateralMacroelement_localDivergenceTest_of_similarity
          (N a).basis (B a) (hs a) (c a) (hgeom a) (hloc (N a) (hnear a)) q
      exact ⟨⟨va, hzero a va.property⟩, hext a va, hnorm, hwork⟩)
  exact ⟨v, hv, hw, fun q hq => hz q (fun a => restrict_coarse M hD q hq a)⟩

end Four


section Global

variable [IsFiniteMeasure (volume.restrict (Ω : Set V))] [Finite A]
  [∀ a, IsFiniteMeasure (volume.restrict (M.cell a : Set V))]

local notation "coarse" => stokesCellwisePZero M (fun _ => inferInstance)

private theorem coarseProjection_meanZero [CompleteSpace coarse]
    (p : stokesMeanZeroPressure Ω) : (coarse).starProjection (p : StokesPressure Ω) ∈
      stokesMeanZeroPressure Ω := by
  let : Fintype A := Fintype.ofFinite _
  let q := (coarse).starProjection (p : StokesPressure Ω)
  let r := (p : StokesPressure Ω) - q
  have hμ : μΩ = ∑ a : A, μ[a] := by
    rw [← Measure.restrict_congr_set M.cover]
    change volume.restrict (⋃ a, (D[a] : Set V)) = _
    rw [Measure.restrict_iUnion_ae M.disjoint
      (fun a => (D[a]).isOpen.measurableSet.nullMeasurableSet), Measure.sum_fintype]
  have hr (a : A) : ∫ x in (D[a] : Set V), r x = 0 := by
    have h := (mem_stokesMeanZeroPressure (D[a]) _).mp
      (restrict_fluctuation_meanZero M (p : StokesPressure Ω) a)
    rw [integral_congr_ae (restrictPressure_ae M a r)] at h
    exact h
  have hpr : ∫ x in (Ω : Set V), r x = 0 := by
    have hint : Integrable (r : V → ℝ) μΩ := (Lp.memLp r).integrable (by norm_num)
    calc
      _ = ∫ x, (r : V → ℝ) x ∂(∑ a : A, μ[a]) :=
        congrArg (fun m : Measure V => ∫ x, (r : V → ℝ) x ∂m) hμ
      _ = 0 := by
        rw [integral_finsetSum_measure (fun a _ => hint.mono_measure (measure_le M a))]
        exact Finset.sum_eq_zero fun a _ => hr a
  have hsub : ∫ x in (Ω : Set V), r x =
      (∫ x in (Ω : Set V), (p : StokesPressure Ω) x) -
      ∫ x in (Ω : Set V), q x := by
    rw [integral_congr_ae (Lp.coeFn_sub (p : StokesPressure Ω) q)]
    exact integral_sub ((Lp.memLp (p : StokesPressure Ω)).integrable (by norm_num))
      ((Lp.memLp q).integrable (by norm_num))
  exact (mem_stokesMeanZeroPressure Ω q).mpr (by
    rw [(mem_stokesMeanZeroPressure Ω (p : StokesPressure Ω)).mp p.property, zero_sub] at hsub
    linarith)

end Global

set_option maxHeartbeats 1000000 in
-- Apply the ambient pressure split with the exact conservative coarse test.
/-- A physical assembled fluctuation test and a bounded conservative transfer
give the global pressure inf–sup bound. Conservation is imposed on the
integrated weak divergence of the actual open macroelements. -/
theorem stokesMacroelement_uniform_infSup_of_conservativeTransfer
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    {γ C L K : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hdiv : ∀ q : stokesMeanZeroPressure Ω, ∃ u : stokesZeroBoundaryVelocity Ω,
      ‖u‖ ≤ L * ‖q‖ ∧ stokesDivergence Ω u = (q : StokesPressure Ω)) :
    ∃ β > 0, ∀ {A : Type*} [Finite A] (M : StokesElementPartition Ω A)
      [∀ a, IsFiniteMeasure (volume.restrict (M.cell a : Set V))]
      (X : Submodule ℝ (StokesVelocity Ω)) (Q : Submodule ℝ (StokesPressure Ω))
      (_hQ : Q ≤ stokesMeanZeroPressure Ω)
      (_hnorm : ∀ v : X, ‖v‖ ≤ C * stokesVelocityGradientNorm (v : StokesVelocity Ω))
      (T : stokesZeroBoundaryVelocity Ω → X) (_hT : ∀ u, ‖T u‖ ≤ K * ‖u‖)
      (_hpres : ∀ u a, (∫ x in (M.cell a : Set V), stokesDivergence Ω (T u) x) =
        ∫ x in (M.cell a : Set V), stokesDivergence Ω u x),
      let S := stokesCellwisePZero M
        (fun _ => inferInstance : ∀ a, IsFiniteMeasure (volume.restrict (M.cell a : Set V)))
      let _ : CompleteSpace S := stokesMacroelement_coarse_complete M
      (∀ p : Q, ∃ v : X,
        let r := (p : StokesPressure Ω) - S.starProjection p
        stokesVelocityGradientNorm (v : StokesVelocity Ω) ≤ ‖r‖ ∧
          γ * ‖r‖ ^ 2 ≤ stokesPressureForm Ω (p : StokesPressure Ω) v) →
      ∀ p : Q, β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp X.subtypeL‖ := by
  obtain ⟨β, hβ, hsplit⟩ := macroelementInfSup_of_pressureSplit Ω hγ hC (mul_nonneg hK hL)
  refine ⟨β, hβ, ?_⟩
  intro A _ M _ X Q hQ hnorm T hT hpres S hS hlocal
  refine hsplit X Q S ?_ ?_
  · intro p
    obtain ⟨v, hv, hp⟩ := hlocal p
    exact ⟨v, (hnorm v).trans (mul_le_mul_of_nonneg_left hv hC), hp⟩
  · intro p
    let p₀ := S.starProjection (p : StokesPressure Ω)
    let q : stokesMeanZeroPressure Ω :=
      ⟨p₀, coarseProjection_meanZero M ⟨p, hQ p.property⟩⟩
    obtain ⟨u, hu, hdu⟩ := hdiv q
    refine ⟨T u, ?_, ?_⟩
    · exact ((hT u).trans (mul_le_mul_of_nonneg_left hu hK)).trans_eq (mul_assoc _ _ _).symm
    · change stokesPressureForm Ω p₀ (T u) = ‖p₀‖ ^ 2
      rw [stokesMacroelement_coarse_pairing_eq_of_integratedDivergence M p₀
        (S.starProjection_apply_mem _) (T u) u (hpres u)]
      change ⟪p₀, stokesDivergence Ω u⟫_ℝ = _
      rw [hdu]
      exact real_inner_self_eq_norm_sq _


set_option maxHeartbeats 1500000 in
-- The ceiling on the pressure-form norm is chosen before the physical domain.
/-- Conservative transfer only needs a bounded continuous lift of the
coarse moments. Together with the local fluctuation estimate this yields
one physical inf–sup constant for every domain with the same bounds. -/
theorem stokesMacroelement_uniform_infSup_of_conservativeMoments
    {γ C L K B : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hK : 0 ≤ K) :
    ∃ β > 0, ∀ (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))],
      ‖stokesPressureForm Ω‖ ≤ B →
      ∀ {A : Type*} [Finite A] (M : StokesElementPartition Ω A)
      [∀ a, IsFiniteMeasure (volume.restrict (M.cell a : Set V))]
      (X : Submodule ℝ (StokesVelocity Ω)) (Q : Submodule ℝ (StokesPressure Ω))
      (_hQ : Q ≤ stokesMeanZeroPressure Ω)
      (_hnorm : ∀ v : X, ‖v‖ ≤ C * stokesVelocityGradientNorm (v : StokesVelocity Ω))
      (T : stokesZeroBoundaryVelocity Ω → X) (_hT : ∀ u, ‖T u‖ ≤ K * ‖u‖)
      (_hpres : ∀ u a, (∫ x in (M.cell a : Set V), stokesDivergence Ω (T u) x) =
        ∫ x in (M.cell a : Set V), stokesDivergence Ω u x),
      let S := stokesCellwisePZero M
        (fun _ => inferInstance : ∀ a, IsFiniteMeasure (volume.restrict (M.cell a : Set V)))
      let _ : CompleteSpace S := stokesMacroelement_coarse_complete M
      (∀ q : S, (q : StokesPressure Ω) ∈ stokesMeanZeroPressure Ω →
        ∃ w : stokesZeroBoundaryVelocity Ω, ‖w‖ ≤ L * ‖q‖ ∧
          ∀ a, (∫ x in (M.cell a : Set V), stokesDivergence Ω w x) =
            ∫ x in (M.cell a : Set V), (q : StokesPressure Ω) x) →
      (∀ p : Q, ∃ v : X,
        let r := (p : StokesPressure Ω) - S.starProjection p
        stokesVelocityGradientNorm (v : StokesVelocity Ω) ≤ ‖r‖ ∧
          γ * ‖r‖ ^ 2 ≤ stokesPressureForm Ω (p : StokesPressure Ω) v) →
      ∀ p : Q, β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp X.subtypeL‖ := by
  obtain ⟨β, hβ, hsplit⟩ := macroelementInfSup_uniform_of_pressureSplit 2
    (B := B) hγ hC (mul_nonneg hK hL)
  refine ⟨β, hβ, ?_⟩
  intro Ω _ hB A _ M _ X Q hQ hnorm T hT hpres S hS hlift hlocal
  refine hsplit Ω hB X Q S ?_ ?_
  · intro p
    obtain ⟨v, hv, hp⟩ := hlocal p
    exact ⟨v, (hnorm v).trans (mul_le_mul_of_nonneg_left hv hC), hp⟩
  · intro p
    let q := S.starProjection (p : StokesPressure Ω)
    let q' : S := ⟨q, S.starProjection_apply_mem p⟩
    have hq := coarseProjection_meanZero M ⟨p, hQ p.property⟩
    obtain ⟨u, hu, hm⟩ := hlift q' hq
    refine ⟨T u, ?_, ?_⟩
    · exact ((hT u).trans (mul_le_mul_of_nonneg_left hu hK)).trans_eq (mul_assoc _ _ _).symm
    · change stokesPressureForm Ω q (T u) = ‖q‖ ^ 2
      rw [stokesMacroelement_coarse_pairing_eq_inner_of_moments M q q'.property q (T u)
        (fun a => (hpres u a).trans (hm a)), real_inner_self_eq_norm_sq]

end
end ElmanSilvesterWathen.Chapter03
