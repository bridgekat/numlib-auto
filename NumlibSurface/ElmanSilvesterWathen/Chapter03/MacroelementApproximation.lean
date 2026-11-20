/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementPressure
import Numlib.Variational.StabilizedMixed

/-!
# Coarse pressure projection and approximation

The orthogonal projection onto macroelement constants preserves the
mean-zero gauge. The pressure remainder has zero weighted mean on
each macroelement, so reference-graph coercivity assembles globally.
On a rectangular coarse partition, cell Poincaré estimates give
first-order approximation to regular pressures.
-/

open MeasureTheory Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

open Chapter01

local notation "V" => FlowSpace 2

/-- **Equation (3.133)** of [elman2014finite]. The stabilized Stokes
form subtracts the pressure penalty from the usual mixed bilinear form. -/
def stabilizedStokesMixedForm (Ω : Opens V)
    (c : StokesPressure Ω →L[ℝ] StokesPressure Ω →L[ℝ] ℝ) :
    (StokesVelocity Ω × StokesPressure Ω) →L[ℝ]
      (StokesVelocity Ω × StokesPressure Ω) →L[ℝ] ℝ :=
  NonlinearGalerkin.stabilizedMixedForm (stokesVelocityForm Ω) (stokesPressureForm Ω) c

set_option maxHeartbeats 800000 in
-- Evaluating both forms unfolds the ambient velocity and pressure pairings.
/-- The two mixed rows receive the original Stokes form and the pressure penalty. -/
theorem stabilizedStokesMixedForm_apply (Ω : Opens V)
    (c : StokesPressure Ω →L[ℝ] StokesPressure Ω →L[ℝ] ℝ)
    (z w : StokesVelocity Ω × StokesPressure Ω) :
    stabilizedStokesMixedForm Ω c z w = stokesMixedForms Ω z w - c z.2 w.2 := by
  have h := stokesMixedForms_apply Ω z w
  refine (NonlinearGalerkin.stabilizedMixedForm_apply (stokesVelocityForm Ω)
    (stokesPressureForm Ω) c z w).trans ?_
  rw [h]
  ring

section ReferenceTransport

variable {K E : Type*} [Fintype K] [Fintype E]
  {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}

/-- A physical macroelement has the same incidence as a fixed reference
graph, allowing either orientation for each internal whole side. -/
structure StokesRectangleMacroelementReference (l r : E → K)
    (A : StokesRectangleMacroelementPartition (J := J) M R) (j : J) where
  cells : K ≃ ↥(stokesRectangleMacroelementCells A j)
  sides : E ≃ ↥(A.internal j)
  endpoints : ∀ e : E,
    let f := sides e
    let g := poissonRectanglePartner M R f.val (A.isInterior j f.val f.property)
    ((cells (l e)).val = f.val.1 ∧ (cells (r e)).val = g.1) ∨
      ((cells (l e)).val = g.1 ∧ (cells (r e)).val = f.val.1)

omit [Fintype E] [Fintype J] in
private theorem reference_cell_sum {l r : E → K}
    {A : StokesRectangleMacroelementPartition (J := J) M R} {j : J}
    (iso : StokesRectangleMacroelementReference l r A j) (f : I → ℝ) :
    (∑ k : K, f (iso.cells k).val) = ∑ i ∈ stokesRectangleMacroelementCells A j, f i := by
  calc
    _ = ∑ i : ↥(stokesRectangleMacroelementCells A j), f i.val :=
      Fintype.sum_equiv iso.cells _ _ (fun _ => rfl)
    _ = _ := by rw [Finset.univ_eq_attach, Finset.sum_attach]

omit [Fintype I] [Fintype J] in
/-- A single coercivity constant works for the physical macroelements
with a fixed connected reference incidence, independent of their areas. -/
theorem exists_stokesRectangleMacroelement_reference_coercivity [Nonempty K] (l r : E → K)
    (hconn : ∀ i j : K, Relation.EqvGen (fun i j => ∃ e : E, l e = i ∧ r e = j) i j) :
    ∃ γ > (0 : ℝ),
      ∀ {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
        {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
        (A : StokesRectangleMacroelementPartition (J := J) M R) (j : J),
        StokesRectangleMacroelementReference l r A j →
        ∀ p : I → ℝ,
        (∑ i ∈ stokesRectangleMacroelementCells A j,
          ((M.cells i).width * (M.cells i).height) * p i) = 0 →
        γ * (∑ i ∈ stokesRectangleMacroelementCells A j,
          ((M.cells i).width * (M.cells i).height) * p i ^ 2) ≤
            stokesRectangleMacroelementMeanArea A j *
              ∑ e : ↥(A.internal j), stokesRectanglePZeroJump A p j e ^ 2 := by
  obtain ⟨γ, hγ, hc⟩ := lemma_3_12 l r hconn
  refine ⟨γ, hγ, ?_⟩
  intro Ω I J _ _ M R A j iso p hp
  let a (i : I) := (M.cells i).width * (M.cells i).height
  let a' (k : K) := a (iso.cells k).val
  let p' (k : K) := p (iso.cells k).val
  have ha (k : K) : 0 < a' k :=
    mul_pos (M.cells (iso.cells k).val).width_pos (M.cells (iso.cells k).val).height_pos
  have hm : (∑ k : K, a' k * p' k) = 0 :=
    (reference_cell_sum iso (fun i => a i * p i)).trans hp
  have hn : Fintype.card K = (stokesRectangleMacroelementCells A j).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr iso.cells
  have hj : (∑ e : E, (p' (l e) - p' (r e)) ^ 2) =
      ∑ e : ↥(A.internal j), stokesRectanglePZeroJump A p j e ^ 2 := by
    refine Fintype.sum_equiv iso.sides _ _ fun e => ?_
    dsimp only [p']
    unfold stokesRectanglePZeroJump
    rcases iso.endpoints e with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr]
    ring
  have h := hc a' p' ha hm
  change γ * (∑ k : K, a (iso.cells k).val * p (iso.cells k).val ^ 2) ≤
    ((∑ k : K, a (iso.cells k).val) / (Fintype.card K : ℝ)) *
      ∑ e : E, (p' (l e) - p' (r e)) ^ 2 at h
  rw [reference_cell_sum iso (fun i => a i * p i ^ 2), reference_cell_sum iso a, hn, hj] at h
  exact h

/-- The four consecutive interior edges connect the four cells of the
rectangular $2 \times 2$ reference patch. -/
theorem q1p0FourCellGraph_connected (i j : Fin 4) :
    Relation.EqvGen (fun i j : Fin 4 => ∃ e : Fin 4, e = i ∧ e + 1 = j) i j := by
  let G (i j : Fin 4) := ∃ e : Fin 4, e = i ∧ e + 1 = j
  have hstep (e : Fin 4) : Relation.EqvGen G e (e + 1) :=
    Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩
  have hfirst (e : Fin 4) : Relation.EqvGen G 0 e := by
    fin_cases e
    · exact Relation.EqvGen.refl _
    · exact hstep 0
    · exact Relation.EqvGen.trans _ _ _ (hstep 0) (hstep 1)
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ (hstep 0) (hstep 1)) (hstep 2)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hfirst i)) (hfirst j)

end ReferenceTransport

section MacroProjection

open Chapter01
open scoped InnerProductSpace RealInnerProductSpace

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

local notation "P" => StokesPressure Ω

private theorem stokesRectanglePZeroExpansion_inner (p q : I → ℝ) :
    ⟪stokesRectanglePZeroExpansion M p, stokesRectanglePZeroExpansion M q⟫_ℝ =
      ∑ i, ((M.cells i).width * (M.cells i).height) * p i * q i := by
  let z := stokesRectanglePZeroExpansion M q
  have hc (i : I) :
      ⟪stokesRectanglePressureBasis M i, z⟫_ℝ =
        ((M.cells i).width * (M.cells i).height) * q i := by
    have h := stokesRectanglePZeroExpansion_mean M q i
    let a := (M.cells i).width * (M.cells i).height
    have ha : 0 < a := mul_pos (M.cells i).width_pos (M.cells i).height_pos
    change a⁻¹ * ⟪stokesRectanglePressureBasis M i, z⟫_ℝ = q i at h
    field_simp [ha.ne'] at h
    simpa only [mul_comm] using h
  calc
    _ = ⟪∑ i, p i • stokesRectanglePressureBasis M i, z⟫_ℝ :=
      congrArg (fun y => ⟪y, z⟫_ℝ) (stokesRectanglePZeroExpansion_apply M p)
    _ = _ := by
      simp only [sum_inner, real_inner_smul_left, hc]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- Pressures constant on each macroelement, formed by copying each
macroelement coefficient to its fine cells. -/
def stokesRectangleMacroelementPressureSpace : Submodule ℝ P :=
  LinearMap.range ((stokesRectanglePZeroExpansion M).comp
    ({ toFun := fun c : J → ℝ => c ∘ A.owner
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (J → ℝ) →ₗ[ℝ] I → ℝ))

/-- The macroelement-constant space is finite dimensional. -/
instance stokesRectangleMacroelementPressureSpace_finiteDimensional :
    FiniteDimensional ℝ (stokesRectangleMacroelementPressureSpace A) := by
  unfold stokesRectangleMacroelementPressureSpace
  infer_instance

/-- The $L^2$ projection of a pressure onto macroelement constants. -/
def stokesRectangleMacroelementProjection : P →L[ℝ] P :=
  (stokesRectangleMacroelementPressureSpace A).starProjection

omit [Fintype J] in
/-- Macroelement constants form a subspace of the fine-cell pressure space. -/
theorem stokesRectangleMacroelementPressureSpace_le :
    stokesRectangleMacroelementPressureSpace A ≤ LinearMap.range (stokesRectanglePZeroExpansion M) := by
  rintro _ ⟨c, rfl⟩
  exact ⟨c ∘ A.owner, rfl⟩

/-- Orthogonal pressure projection does not increase the pressure norm. -/
theorem stokesRectangleMacroelementProjection_norm_le (p : P) :
    ‖stokesRectangleMacroelementProjection A p‖ ≤ ‖p‖ :=
  (stokesRectangleMacroelementPressureSpace A).norm_starProjection_apply_le p

/-- The coarse pressure is invisible to the pressure jump form. -/
theorem stokesRectangleMacroelementPressureForm_eq_zero_of_mem (β : ℝ) {p : P}
    (hp : p ∈ stokesRectangleMacroelementPressureSpace A) :
    stokesRectangleMacroelementPressureForm A β p = 0 := by
  obtain ⟨c, rfl⟩ := hp
  ext q
  change stokesRectangleMacroelementPressureForm A β
    (stokesRectanglePZeroExpansion M (c ∘ A.owner)) q = 0
  rw [stokesRectangleMacroelementPressureForm_apply]
  simp only [stokesRectanglePZeroExpansion_mean]
  exact stokesRectangleMacroelementJump_eq_zero_of_macroconstant A β c _

private theorem stokesRectangleMacroelementPressureForm_symm (β : ℝ) (p q : P) :
    stokesRectangleMacroelementPressureForm A β p q =
      stokesRectangleMacroelementPressureForm A β q p := by
  classical
  rw [stokesRectangleMacroelementPressureForm_apply, stokesRectangleMacroelementPressureForm_apply]
  unfold stokesRectangleMacroelementJump
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

/-- The fine-cell fluctuation of a pressure after coarse projection has
area-weighted mean zero independently on every macroelement. -/
theorem stokesRectangleMacroelementProjection_fluctuation_mean_zero (p : P)
    (c : I → ℝ)
    (hc : stokesRectanglePZeroExpansion M c = p - stokesRectangleMacroelementProjection A p)
    (j : J) :
    ∑ i ∈ stokesRectangleMacroelementCells A j,
        ((M.cells i).width * (M.cells i).height) * c i = 0 := by
  classical
  let v (k : J) : ℝ := if k = j then 1 else 0
  let q := stokesRectanglePZeroExpansion M (v ∘ A.owner)
  have hq : q ∈ stokesRectangleMacroelementPressureSpace A := ⟨v, rfl⟩
  have h := (stokesRectangleMacroelementPressureSpace A).starProjection_inner_eq_zero p q hq
  change ⟪p - stokesRectangleMacroelementProjection A p, q⟫_ℝ = 0 at h
  rw [← hc] at h
  change ⟪stokesRectanglePZeroExpansion M c,
    stokesRectanglePZeroExpansion M (v ∘ A.owner)⟫_ℝ = 0 at h
  rw [stokesRectanglePZeroExpansion_inner] at h
  simp only [v, Function.comp_apply, mul_ite, mul_one, mul_zero] at h
  unfold stokesRectangleMacroelementCells
  rwa [Finset.sum_filter]

/-- The local pressure fluctuation bound on each macroelement assembles
into a bound for the fine-cell part orthogonal to the macroelement constants. -/
theorem stokesRectangleMacroelementPressureForm_controls_fluctuation
    {β γ : ℝ} (hβ : 0 ≤ β)
    (hlocal : ∀ (j : J) (c : I → ℝ),
      (∑ i ∈ stokesRectangleMacroelementCells A j,
          ((M.cells i).width * (M.cells i).height) * c i) = 0 →
        γ * (∑ i ∈ stokesRectangleMacroelementCells A j,
          ((M.cells i).width * (M.cells i).height) * c i ^ 2) ≤
          stokesRectangleMacroelementMeanArea A j *
            ∑ e : ↥(A.internal j), stokesRectanglePZeroJump A c j e ^ 2)
    {p : P} (hp : p ∈ LinearMap.range (stokesRectanglePZeroExpansion M)) :
    (β * γ) * ‖p - stokesRectangleMacroelementProjection A p‖ ^ 2 ≤
      stokesRectangleMacroelementPressureForm A β p p := by
  classical
  let p₀ := stokesRectangleMacroelementProjection A p
  let q := p - p₀
  have hp₀ : p₀ ∈ stokesRectangleMacroelementPressureSpace A :=
    (stokesRectangleMacroelementPressureSpace A).starProjection_apply_mem p
  have hq : q ∈ LinearMap.range (stokesRectanglePZeroExpansion M) :=
    Submodule.sub_mem _ hp (stokesRectangleMacroelementPressureSpace_le A hp₀)
  obtain ⟨c, hc⟩ := hq
  have hzero := stokesRectangleMacroelementPressureForm_eq_zero_of_mem A β hp₀
  have hz₁ (z : P) : stokesRectangleMacroelementPressureForm A β p₀ z = 0 :=
    DFunLike.congr_fun hzero z
  have hz₂ (z : P) : stokesRectangleMacroelementPressureForm A β z p₀ = 0 :=
    (stokesRectangleMacroelementPressureForm_symm A β z p₀).trans (hz₁ z)
  have hform : stokesRectangleMacroelementPressureForm A β q q =
      stokesRectangleMacroelementPressureForm A β p p := by
    change stokesRectangleMacroelementPressureForm A β (p - p₀) (p - p₀) = _
    simp only [map_sub, sub_apply, hz₁, hz₂, sub_zero]
  have hs (j : J) := hlocal j c
    (stokesRectangleMacroelementProjection_fluctuation_mean_zero A p c hc j)
  have hsum : (∑ i, ((M.cells i).width * (M.cells i).height) * c i ^ 2) =
      ∑ j, ∑ i ∈ stokesRectangleMacroelementCells A j,
        ((M.cells i).width * (M.cells i).height) * c i ^ 2 := by
    exact (Finset.sum_fiberwise Finset.univ A.owner
      (fun i => ((M.cells i).width * (M.cells i).height) * c i ^ 2)).symm
  change (β * γ) * ‖q‖ ^ 2 ≤ _
  rw [← hc, stokesRectanglePZeroExpansion_norm_sq, ← hform, ← hc,
    stokesRectangleMacroelementPressureForm_expansion, stokesRectangleMacroelementJump, mul_assoc,
    hsum]
  apply mul_le_mul_of_nonneg_left _ hβ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa only [pow_two] using hs j

end MacroProjection

section MacroApproximation

open Chapter01 Chapter06 SobolevMultiIndex
open scoped InnerProductSpace RealInnerProductSpace

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

local notation "P" => StokesPressure Ω
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

/-- A macroelement mesh whose coarse cells are rectangles and whose
coarse integration agrees with the collection of fine cells. -/
structure StokesRectangleMacroelementGeometry where
  coarse : PoissonRectanglePartition Ω J
  fine_cover (j : J) :
    (⋃ i ∈ stokesRectangleMacroelementCells A j, ((M.cells i).cell : Set V)) =ᵐ[volume]
      ((coarse.cells j).cell : Set V)

/-- The physical assembled pressure equals its coefficient almost
everywhere on each fine rectangle. -/
theorem stokesRectanglePZeroExpansion_ae_cell (p : I → ℝ) (i : I) :
    (stokesRectanglePZeroExpansion M p : V → ℝ) =ᵐ[μ[(M.cells i).cell]] fun _ => p i := by
  classical
  let T := (M.cells i).cell
  have hμ : μ[T] ≤ μ[Ω] := Measure.restrict_mono (M.cell_le i) le_rfl
  have hshape (j : I) : ((p j • stokesRectanglePressureBasis M j : P) : V → ℝ) =ᵐ[μ[T]]
      fun x => p j * ((M.cells j).cell : Set V).indicator (fun _ => (1 : ℝ)) x := by
    refine ((Lp.coeFn_smul (p j) (stokesRectanglePressureBasis M j)).filter_mono (ae_mono hμ)).trans ?_
    exact ((stokesRectanglePressureBasis_ae M j).filter_mono (ae_mono hμ)).mono fun x hx =>
      congrArg (p j * ·) hx
  rw [stokesRectanglePZeroExpansion_apply]
  refine ((Lp.coeFn_fun_finsetSum _ _).filter_mono (ae_mono hμ)).trans ?_
  filter_upwards [ae_all_iff.2 hshape, ae_restrict_mem T.isOpen.measurableSet] with x hx hi
  change (∑ j, (p j • stokesRectanglePressureBasis M j : P) x) = p i
  simp only [hx]
  rw [Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem hi, mul_one]
  · intro j _ hj
    have hn : x ∉ ((M.cells j).cell : Set V) :=
      Set.disjoint_left.mp (M.pairwise_disjoint (Ne.symm hj)) hi
    rw [Set.indicator_of_notMem hn, mul_zero]
  · simp

omit [Fintype J] in
private theorem macroPressureExpansion_ae
    (G : StokesRectangleMacroelementGeometry A) (a : J → ℝ) (j : J) :
    (stokesRectanglePZeroExpansion M (a ∘ A.owner) : V → ℝ) =ᵐ[μ[(G.coarse.cells j).cell]]
      fun _ => a j := by
  rw [← Measure.restrict_congr_set (G.fine_cover j), ae_eq_restrict_biUnion_finset_iff]
  intro i hi
  have hij : A.owner i = j := by
    classical
    exact (Finset.mem_filter.mp hi).2
  simpa only [Function.comp_apply, hij] using stokesRectanglePZeroExpansion_ae_cell (M := M)
    (a ∘ A.owner) i

private theorem rectanglePartition_gradNorm_sq_sum
    (G : PoissonRectanglePartition Ω J) (p : H[Ω]) :
    (∑ j, gradNorm (restrictL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 volume
      (G.cell_le j) p) ^ 2) = gradNorm p ^ 2 := by
  have hP := memSobolev_fn p
  have h := sobolevSeminorm_rpow_eq_sum (p := 2) ENNReal.ofNat_ne_top
    G.cell_le G.pairwise_disjoint G.ae_union hP
  simp only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), ENNReal.rpow_natCast] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun j _ => ENNReal.pow_ne_top
    (hP.mono_set (G.cell_le j)).sobolevSeminorm_ne_top)] at he
  have he' : poissonTriangleDerivativeSq Ω 1 (fn p) =
      ∑ j, poissonTriangleDerivativeSq (G.cells j).cell 1 (fn p) := by
    simpa only [poissonTriangleDerivativeSq, ENNReal.toReal_pow] using he
  rw [← poissonTriangleDerivativeSq_one p, he']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← poissonTriangleDerivativeSq_one]
  unfold poissonTriangleDerivativeSq
  rw [sobolevSeminorm_congr_ae (fn_restrictL (G.cell_le j) p)]

set_option maxHeartbeats 800000 in
-- The fine and coarse partitions use separate dependent Sobolev restrictions.
/-- The first-order approximation bound for the macroelement constants.
The mesh parameter bounds the longest sides of the physical macroelements. -/
theorem exists_stokesRectangleMacroelementProjection_error_le :
    ∃ C > 0, ∀ {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
      {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
      (A : StokesRectangleMacroelementPartition (J := J) M R)
      (G : StokesRectangleMacroelementGeometry A) (p : H[Ω]) (h : ℝ), 0 ≤ h →
      (∀ j, (G.coarse.cells j).size ≤ h) →
      ‖weakDeriv p 0 - stokesRectangleMacroelementProjection A (weakDeriv p 0)‖ ≤
        C * h * gradNorm p := by
  obtain ⟨C, hC, hPoincare⟩ := poissonRectangle_poincare_centered
  refine ⟨C, hC, ?_⟩
  intro Ω I J _ _ M R A G p h hh hmesh
  let p₀ : StokesPressure Ω := weakDeriv p 0
  let T (j : J) := (G.coarse.cells j).cell
  let u (j : J) := restrictL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 volume
    (G.coarse.cell_le j) p
  let m (j : J) := elementResidualMean (weakDeriv (u j) 0)
  let q : StokesPressure Ω := stokesRectanglePZeroExpansion M (m ∘ A.owner)
  have hq : q ∈ stokesRectangleMacroelementPressureSpace A := ⟨m, rfl⟩
  have hclose : ‖p₀ - stokesRectangleMacroelementProjection A p₀‖ ≤ ‖p₀ - q‖ := by
    change ‖p₀ - (stokesRectangleMacroelementPressureSpace A).starProjection p₀‖ ≤ _
    rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
    simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hq
  let F : StokesPressure Ω := p₀ - q
  let Fcell (j : J) : Lp ℝ 2 μ[T j] :=
    (Lp.monoMeasureL (Measure.restrict_mono (G.coarse.cell_le j) le_rfl)) F
  have hnorm : ‖F‖ ^ 2 = ∑ j, ‖Fcell j‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
    rw [← setIntegral_congr_set G.coarse.ae_union]
    have hi : IntegrableOn (fun x : V => F x * F x) (Ω : Set V) :=
      (Lp.memLp F).integrable_mul (Lp.memLp F)
    change (∫ x in ⋃ j, (T j : Set V), F x * F x) = _
    rw [integral_iUnion_fintype (fun j => (T j).isOpen.measurableSet) G.coarse.pairwise_disjoint
      (fun j => hi.mono_set (G.coarse.cell_le j))]
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
    have hj := Lp.coeFn_monoMeasureL (Measure.restrict_mono (G.coarse.cell_le j) le_rfl) F
    exact hj.symm.mul hj.symm
  have hcell (j : J) : ‖Fcell j‖ ≤ C * h * gradNorm (u j) := by
    let : IsFiniteMeasure μ[T j] := isFiniteMeasure_restrict.mpr
      (Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
    let f := weakDeriv (u j) 0
    let c := Lp.const 2 μ[T j] (m j)
    have hrep : Fcell j = f - c := by
      apply Lp.ext
      refine (Lp.coeFn_monoMeasureL _ F).trans ?_
      have hsub := (Lp.coeFn_sub p₀ q).filter_mono
        (ae_mono (Measure.restrict_mono (G.coarse.cell_le j) le_rfl))
      have hp := weakDeriv_restrictL (G.coarse.cell_le j) p 0
      have hq := macroPressureExpansion_ae A G m j
      have hconst := Lp.coeFn_const 2 μ[T j] (m j)
      exact ((hsub.trans (hp.symm.sub hq)).trans
          (Filter.EventuallyEq.rfl.sub hconst.symm)).trans (Lp.coeFn_sub f c).symm
    have hm := hPoincare (G.coarse.cells j) (u j)
    change ‖f - c‖ ≤ C * (G.coarse.cells j).size * gradNorm (u j) at hm
    rw [hrep]
    exact hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmesh j) hC.le) (gradNorm_nonneg _))
  refine hclose.trans ?_
  apply (sq_le_sq₀ (norm_nonneg F) (mul_nonneg (mul_nonneg hC.le hh) (gradNorm_nonneg p))).mp
  change ‖F‖ ^ 2 ≤ _
  rw [hnorm]
  calc
    _ ≤ ∑ j, (C * h * gradNorm (u j)) ^ 2 := Finset.sum_le_sum fun j _ =>
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hC.le hh) (gradNorm_nonneg _))).mpr (hcell j)
    _ = (C * h) ^ 2 * ∑ j, gradNorm (u j) ^ 2 := by
      simp only [mul_pow, Finset.mul_sum]
    _ = _ := by rw [rectanglePartition_gradNorm_sq_sum G.coarse p]; ring


end MacroApproximation

section PressureGauge

open Chapter01 Set
open scoped InnerProductSpace RealInnerProductSpace

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)
  [IsFiniteMeasure (volume.restrict (Ω : Set V))]

local notation "P" => StokesPressure Ω
local notation "μ[" T "]" => volume.restrict (T : Set V)

omit [Fintype J] in
/-- The global constant-one pressure belongs to the coarse pressure space. -/
theorem stokesRectangleMacroelementPressureSpace_one :
    stokesConstantPressure Ω ∈ stokesRectangleMacroelementPressureSpace A := by
  refine ⟨(fun _ => 1 : J → ℝ), ?_⟩
  change stokesRectanglePZeroExpansion M (fun _ => 1) = stokesConstantPressure Ω
  apply Lp.ext
  have h₀ : (stokesConstantPressure Ω : V → ℝ) =ᵐ[μ[Ω]] fun _ => (1 : ℝ) :=
    Lp.coeFn_const 2 μ[Ω] 1
  refine .trans ?_ h₀.symm
  have h : (stokesRectanglePZeroExpansion M (fun _ => 1) : V → ℝ) =ᵐ[
      volume.restrict (⋃ i, ((M.cells i).cell : Set V))] fun _ => 1 :=
    (ae_eq_restrict_iUnion_iff _ _ _).mpr fun i =>
      stokesRectanglePZeroExpansion_ae_cell (M := M) (fun _ => 1) i
  exact h.filter_mono (ae_mono (Measure.restrict_congr_set M.ae_union).ge)

/-- Projection onto macroelement constants preserves the zero-mean gauge. -/
theorem stokesRectangleMacroelementProjection_mem_meanZero {p : P}
    (hp : p ∈ stokesMeanZeroPressure Ω) :
    stokesRectangleMacroelementProjection A p ∈ stokesMeanZeroPressure Ω := by
  rw [mem_stokesMeanZeroPressure_iff_inner] at hp ⊢
  have h := (stokesRectangleMacroelementPressureSpace A).starProjection_inner_eq_zero
    p (stokesConstantPressure Ω) (stokesRectangleMacroelementPressureSpace_one A)
  change ⟪p - stokesRectangleMacroelementProjection A p, stokesConstantPressure Ω⟫_ℝ = 0 at h
  rw [real_inner_comm, inner_sub_right, hp, zero_sub, neg_eq_zero] at h
  exact h

/-- The cell-constant pressure space with its physical mean-zero gauge. -/
def stokesRectanglePZeroMeanZero (M : PoissonRectangleQ1Mesh Ω I) : Submodule ℝ P :=
  LinearMap.range (stokesRectanglePZeroExpansion M) ⊓ stokesMeanZeroPressure Ω

/-- Projection on the coarse constants, restricted to the gauged fine pressure space. -/
def stokesRectangleMacroelementGaugedProjection :
    stokesRectanglePZeroMeanZero M →L[ℝ] stokesRectanglePZeroMeanZero M :=
  ((stokesRectangleMacroelementProjection A).comp (stokesRectanglePZeroMeanZero M).subtypeL)
    |>.codRestrict (stokesRectanglePZeroMeanZero M) fun p => by
      have hproj : stokesRectangleMacroelementProjection A (p : P) ∈
          stokesRectangleMacroelementPressureSpace A :=
        (stokesRectangleMacroelementPressureSpace A).starProjection_apply_mem _
      exact ⟨stokesRectangleMacroelementPressureSpace_le A hproj,
        stokesRectangleMacroelementProjection_mem_meanZero A p.property.2⟩

/-- The gauged coarse projection inherits the orthogonal contraction bound. -/
theorem stokesRectangleMacroelementGaugedProjection_norm_le
    (p : stokesRectanglePZeroMeanZero M) :
    ‖stokesRectangleMacroelementGaugedProjection A p‖ ≤ ‖p‖ :=
  stokesRectangleMacroelementProjection_norm_le A (p : P)


end PressureGauge

end
end ElmanSilvesterWathen.Chapter03
