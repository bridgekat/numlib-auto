/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTileFace
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickDiscontinuousAffineMoments

/-! # Physical discontinuous affine brick pressures and assembled Q₂ center tests -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ContDiff InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonBrickMesh Ω I)
local notation "K" i => (M.partition.cell i : Set V)
local notation "mΩ" => volume.restrict (Ω : Set V)
local notation "E₂" => M.nodalAssembly poissonQ2BrickFamily

/-- The physical affine pressure polynomial has one constant and three linear
coefficients in the actual inverse affine brick chart. -/
def stokesBrickAffinePressure (i : I) (c : Option (Fin 3) → ℝ) (x : V) : ℝ :=
  ∑ d, c d * d.elim 1 (poissonBrickCoords (M.linear i) (M.origin i) x)

private theorem cell_measure_le (i : I) : volume.restrict (K i) ≤ mΩ :=
  Measure.restrict_mono (M.partition.cell_le i) le_rfl

/-- The physical discontinuous P₋₁ subspace of L² has independent affine data
on each open brick. -/
def stokesBrickPMinusOne : Submodule ℝ (StokesPressure Ω) where
  carrier := {p | ∀ i, ∃ c : Option (Fin 3) → ℝ,
    (p : V → ℝ) =ᵐ[volume.restrict (K i)] stokesBrickAffinePressure M i c}
  zero_mem' := by
    intro i
    refine ⟨0, ?_⟩
    filter_upwards [ae_mono (cell_measure_le M i) (Lp.coeFn_zero ℝ 2 mΩ)] with x hx
    rw [hx]
    simp [stokesBrickAffinePressure]
  add_mem' := by
    intro p q hp hq i
    obtain ⟨c, hc⟩ := hp i
    obtain ⟨d, hd⟩ := hq i
    refine ⟨c + d, ?_⟩
    filter_upwards [ae_mono (cell_measure_le M i) (Lp.coeFn_add p q), hc, hd] with x hx hc hd
    rw [hx, Pi.add_apply, hc, hd]
    simp [stokesBrickAffinePressure, add_mul, Finset.sum_add_distrib]
  smul_mem' := by
    intro t p hp i
    obtain ⟨c, hc⟩ := hp i
    refine ⟨t • c, ?_⟩
    filter_upwards [ae_mono (cell_measure_le M i) (Lp.coeFn_smul t p), hc] with x hx hc
    rw [hx, Pi.smul_apply, smul_eq_mul, hc]
    unfold stokesBrickAffinePressure
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => (mul_assoc _ _ _).symm

/-- Membership in the physical brick pressure space is cellwise affine representation. -/
theorem mem_stokesBrickPMinusOne_iff (p : StokesPressure Ω) :
    p ∈ stokesBrickPMinusOne M ↔ ∀ i, ∃ c : Option (Fin 3) → ℝ,
      (p : V → ℝ) =ᵐ[volume.restrict (K i)] stokesBrickAffinePressure M i c := Iff.rfl

private theorem center_mem (i : I) : (E₂).node i (fun _ => 1) ∈ K i := by
  change poissonQ2BrickFamily.node (M.linear i) (M.origin i) (fun _ => 1) ∈
    (poissonAffineBrick (M.linear i) (M.origin i) : Set V)
  rw [← poissonAffineBrick_image]
  refine ⟨poissonReferenceBrickTensorNode poissonQ2BrickFamily.axis (fun _ => 1), ?_, rfl⟩
  apply mem_axisBox.2
  intro k
  change (-1 : ℝ) < q2Axis 1 ∧ q2Axis 1 < 1
  norm_num [q2Axis]

/-- Every physical brick has a free center node for the conforming Q₂ family. -/
def stokesBrickQ2CenterNode (i : I) : (E₂).freeNodes :=
  ⟨(E₂).node i (fun _ => 1), ⟨⟨⟨i, fun _ => 1⟩, rfl⟩,
    fun h => h.2 (by rw [Ω.isOpen.interior_eq]; exact M.partition.cell_le i (center_mem M i))⟩⟩

private theorem center_node_off {i j : I} (hji : j ≠ i) (b : Fin 3 → Fin 3) :
    (E₂).node j b ≠ (stokesBrickQ2CenterNode M i : V) := by
  intro h
  have hsub : (K j) ⊆ (K i)ᶜ := fun _ hj hi =>
    Set.disjoint_left.1 (M.partition.cell_disjoint hji) hj hi
  have hm := (E₂).node_mem j b
  rw [h] at hm
  exact closure_minimal hsub (M.partition.cell i).isOpen.isClosed_compl hm (center_mem M i)

variable [Finite I]

private def partition : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.partition.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ h => (M.partition.cell_disjoint h).aedisjoint

local notation "w[" i "]" => (Subtype.val (stokesBrickTaylorHoodScalarHat M
  (stokesBrickQ2CenterNode M i)))

/-- The assembled no-slip Q₂ velocity directed along one coordinate at the cell center. -/
def stokesBrickQ2CenterVelocity (i : I) (a : Fin 3) : stokesBrickTaylorHoodVelocity M :=
  ⟨PiLp.single 2 a w[i], stokesBrickTaylorHoodScalarHat_single_mem M _ a⟩

private theorem center_partial_on {i : I} (C : StokesBrickCartesianCell M i) (a : Fin 3) :
    (weakDeriv w[i] (MultiIndexLE.single a) : V → ℝ) =ᵐ[volume.restrict (K i)]
      fun x => fderiv ℝ (stokesUnitBrickQ2Shape (fun _ => 1) ∘
        stokesBrickUnitCoordinates C.lower C.width) x (single a 1) := by
  apply (partition M).weakDeriv_eq_fderiv i w[i]
    (stokesBrickScaledQ2Shape_contDiff _ _ _).contDiffOn _ a
  refine (stokesBrickTaylorHoodScalarHat_ae_cell M (stokesBrickQ2CenterNode M i) i).trans ?_
  filter_upwards [ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx
  refine (stokesBrickTaylorHoodNodalHat_eqOn_of_incidence M (stokesBrickQ2CenterNode M i) i
    (some (fun _ => 1)) (fun b => ?_) hx).trans ?_
  · change (E₂).node i b = (E₂).node i (fun _ => 1) ↔ some (fun _ => 1) = some b
    rw [Option.some.injEq]
    exact ⟨fun h => ((E₂).node_injective i h).symm, fun h => congrArg ((E₂).node i) h.symm⟩
  · exact stokesBrickQ2Shape_eq_normalized_of_coords M i _ _ _ x (C.coords_eq x hx)

/-- The actual center velocity has zero weak divergence off its target brick. -/
theorem stokesBrickQ2CenterVelocity_divergence_off {i j : I} (hji : j ≠ i) (a : Fin 3) :
    (stokesDivergence Ω (stokesBrickQ2CenterVelocity M i a).val : V → ℝ) =ᵐ[
      volume.restrict (K j)] 0 := by
  change (stokesDivergence Ω (PiLp.single 2 a w[i]) : V → ℝ) =ᵐ[volume.restrict (K j)] 0
  rw [stokesDivergence_single]
  apply (partition M).weakDeriv_eq_zero j w[i] _ a
  refine (stokesBrickTaylorHoodScalarHat_ae_cell M (stokesBrickQ2CenterNode M i) j).trans ?_
  filter_upwards [ae_restrict_mem (M.partition.cell j).isOpen.measurableSet] with x hx
  exact stokesBrickTaylorHoodNodalHat_eqOn_of_incidence M (stokesBrickQ2CenterNode M i) j none
    (fun b => iff_of_false (center_node_off M hji b) (fun h => by cases h)) hx

omit [Finite I] in
private theorem polynomial_eq_scaled {i : I} (C : StokesBrickCartesianCell M i)
    (c : Option (Fin 3) → ℝ) {x : V} (hx : x ∈ K i) :
    stokesBrickAffinePressure M i c x =
      ∑ d, c d * stokesBrickUnitAffineMode d (stokesBrickUnitCoordinates C.lower C.width x) := by
  apply Finset.sum_congr rfl
  intro d _
  cases d with
  | none => rfl
  | some k => exact congrArg (fun t => c (some k) * t) (C.coords_eq x hx k)

set_option maxHeartbeats 2000000 in
-- The weak divergence restricts to the exact scaled Cartesian derivative on the target cell.
/-- Each assembled center test recovers one affine pressure slope with a
nonzero factor. Other cells, the constant mode, and the transverse slopes
contribute zero to this physical weak pressure form. -/
theorem stokesBrickQ2CenterVelocity_pressureRow {i : I} (C : StokesBrickCartesianCell M i)
    (a : Fin 3) (p : StokesPressure Ω) (c : Option (Fin 3) → ℝ)
    (hp : (p : V → ℝ) =ᵐ[volume.restrict (K i)] stokesBrickAffinePressure M i c) :
    stokesPressureForm Ω p (stokesBrickQ2CenterVelocity M i a).val =
      -(16 / 27 : ℝ) * (∏ k ∈ Finset.univ.erase a, C.width k) * c (some a) := by
  classical
  let _ := Fintype.ofFinite I
  let u := stokesBrickQ2CenterVelocity M i a
  let D (x : V) := fderiv ℝ (stokesUnitBrickQ2Shape (fun _ => 1) ∘
    stokesBrickUnitCoordinates C.lower C.width) x (single a 1)
  let m (d : Option (Fin 3)) (x : V) :=
    stokesBrickUnitAffineMode d (stokesBrickUnitCoordinates C.lower C.width x)
  change ⟪p, stokesDivergence Ω u.val⟫_ℝ = _
  rw [L2.inner_eq_integral_mul, (partition M).integral_mul_eq_sum, Finset.sum_eq_single i]
  · have hd : (stokesDivergence Ω u.val : V → ℝ) =ᵐ[volume.restrict (K i)] D := by
      change (stokesDivergence Ω (PiLp.single 2 a w[i]) : V → ℝ) =ᵐ[volume.restrict (K i)] D
      rw [stokesDivergence_single]
      exact center_partial_on M C a
    calc
      _ = ∫ x in K i, ∑ d, c d * (m d x * D x) := by
        apply integral_congr_ae
        filter_upwards [hp, hd, ae_restrict_mem (M.partition.cell i).isOpen.measurableSet]
          with x hpx hdx hx
        rw [hpx, hdx, polynomial_eq_scaled M C c hx, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => mul_assoc _ _ _
      _ = ∑ d, c d * ∫ x in K i, m d x * D x := by
        have hD : Continuous D :=
          ((stokesBrickScaledQ2Shape_contDiff C.lower C.width (fun _ => 1)).continuous_fderiv
            (by decide)).clm_apply continuous_const
        have hm (d : Option (Fin 3)) : Continuous (m d) := by
          cases d with
          | none => exact continuous_const
          | some k =>
            exact (continuous_const.mul (((EuclideanSpace.proj k : V →L[ℝ] ℝ).continuous.sub
              continuous_const).div_const _)).sub continuous_const
        have hi (d : Option (Fin 3)) (_ : d ∈ Finset.univ) :
            Integrable (fun x => c d * (m d x * D x)) (volume.restrict (K i)) :=
          memLp_one_iff_integrable.1
            ((continuous_const.mul ((hm d).mul hD)).memLp_restrict_of_isBounded
              (M.bounded.subset (M.partition.cell_le i)) 1)
        rw [integral_finsetSum Finset.univ hi]
        simp only [integral_const_mul]
      _ = _ := by
        simp_rw [C.cell_eq]
        have hmode (d : Option (Fin 3)) :
            (∫ x in (axisBox C.lower (C.lower + C.width) : Set V), m d x * D x) =
              if d = some a then -(16 / 27 : ℝ) * ∏ k ∈ Finset.univ.erase a, C.width k else 0 :=
          stokesBrickCenterAffineMode_pairing C.lower C.width C.width_pos a d
        simp_rw [hmode]
        rw [Finset.sum_eq_single (some a)]
        · rw [ite_eq_left rfl, mul_comm]
        · intro d _ hd
          rw [ite_eq_right hd, mul_zero]
        · simp
  · intro j _ hji
    apply integral_eq_zero_of_ae
    filter_upwards [stokesBrickQ2CenterVelocity_divergence_off M hji a] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  · simp

/-- The three center tests on one brick characterize constant pressure there. -/
theorem stokesBrickPMinusOne_centerKernel_cell {i : I} (C : StokesBrickCartesianCell M i)
    (p : stokesBrickPMinusOne M) :
    (∀ a, stokesPressureForm Ω p.val (stokesBrickQ2CenterVelocity M i a).val = 0) ↔
      ∃ v : ℝ, (p.val : V → ℝ) =ᵐ[volume.restrict (K i)] fun _ => v := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (mem_stokesBrickPMinusOne_iff M p.val).1 p.property i
    have hz (a : Fin 3) : c (some a) = 0 := by
      have hh := (stokesBrickQ2CenterVelocity_pressureRow M C a p.val c hc).symm.trans (h a)
      have hp : 0 < ∏ k ∈ Finset.univ.erase a, C.width k :=
        Finset.prod_pos fun k _ => C.width_pos k
      exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hp.ne')
    refine ⟨c none, hc.mono fun x hx => hx.trans ?_⟩
    unfold stokesBrickAffinePressure
    rw [Finset.sum_eq_single none]
    · simp
    · intro d _ hd
      cases d with
      | none => exact (hd rfl).elim
      | some a => rw [hz, zero_mul]
    · simp
  · rintro ⟨v, hv⟩ a
    let c : Option (Fin 3) → ℝ := fun d => d.elim v (fun _ => 0)
    have hc : (p.val : V → ℝ) =ᵐ[volume.restrict (K i)] stokesBrickAffinePressure M i c := by
      refine hv.mono fun x hx => hx.trans ?_
      unfold stokesBrickAffinePressure
      rw [Finset.sum_eq_single none]
      · simp [c]
      · intro d _ hd
        cases d with
        | none => exact (hd rfl).elim
        | some k => simp [c]
      · simp
    rw [stokesBrickQ2CenterVelocity_pressureRow M C a p.val c hc]
    simp [c]

/-- The kernel of all physical center tests consists exactly of the cellwise
constants in the discontinuous affine space. -/
theorem stokesBrickPMinusOne_centerKernel (C : ∀ i, StokesBrickCartesianCell M i)
    (p : stokesBrickPMinusOne M) :
    (∀ i a, stokesPressureForm Ω p.val (stokesBrickQ2CenterVelocity M i a).val = 0) ↔
      ∀ i, ∃ v : ℝ, (p.val : V → ℝ) =ᵐ[volume.restrict (K i)] fun _ => v :=
  forall_congr' fun i => stokesBrickPMinusOne_centerKernel_cell M (C i) p

/-- A whole-face normal Q₂ test measures the jump of constants on its two
incident bricks. The pressure on all other bricks is arbitrary. -/
theorem stokesBrickCellConstants_facePressureRow {A : Type*}
    {T : StokesBrickTaylorHoodTilePartition (A := A) M}
    (F : StokesBrickTaylorHoodTileInterface T) (p : StokesPressure Ω) (lo hi : ℝ)
    (hl : (p : V → ℝ) =ᵐ[volume.restrict (K F.lowCell)] fun _ => lo)
    (hh : (p : V → ℝ) =ᵐ[volume.restrict (K F.highCell)] fun _ => hi) :
    stokesPressureForm Ω p F.velocity.val = F.fluxMass * (lo - hi) := by
  classical
  let _ := Fintype.ofFinite I
  let c (i : I) := if i = F.lowCell then lo else hi
  let D := stokesDivergence Ω F.velocity.val
  change ⟪p, D⟫_ℝ = _
  rw [L2.inner_eq_integral_mul, (partition M).integral_mul_eq_sum]
  calc
    _ = ∑ i, c i * ∫ x in K i, D x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∫ x in K i, p x * D x) = c i * ∫ x in K i, D x
      rw [← integral_const_mul]
      have local_eq (y : ℝ) (hy : (p : V → ℝ) =ᵐ[volume.restrict (K i)] fun _ => y) :
          (∫ x in K i, p x * D x) = ∫ x in K i, y * D x :=
        integral_congr_ae (hy.mono fun x hx => congrArg (fun t : ℝ => t * D x) hx)
      by_cases hil : i = F.lowCell
      · subst i
        simpa only [c, ite_eq_left rfl] using local_eq lo hl
      by_cases hih : i = F.highCell
      · subst i
        simpa only [c, ite_eq_right hil] using local_eq hi hh
      have hD : (D : V → ℝ) =ᵐ[volume.restrict (K i)] 0 := by
        change (stokesDivergence Ω (PiLp.single 2 F.axis
          (stokesBrickTaylorHoodScalarHat M F.node).val) : V → ℝ) =ᵐ[volume.restrict (K i)] 0
        rw [stokesDivergence_single]
        exact F.partial_off i hil hih F.axis
      exact integral_congr_ae (hD.mono fun x hx => by
        change p x * D x = c i * D x
        rw [hx, Pi.zero_apply, mul_zero, mul_zero])
    _ = _ := by
      change (∑ i, c i * ∫ x in K i, stokesDivergence Ω F.velocity.val x) = _
      simp_rw [F.fineCell_flux, mul_sub, mul_ite, mul_zero]
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, c, F.lowCell_ne_highCell.symm,
        ite_false]
      ring

/-- The six cell-center velocities and the shared normal face velocity have
exactly the common constants as their pressure kernel on the two incident
bricks of a certified whole face. -/
theorem stokesBrickPMinusOne_twoCellKernel {A : Type*}
    {T : StokesBrickTaylorHoodTilePartition (A := A) M}
    (F : StokesBrickTaylorHoodTileInterface T) (p : stokesBrickPMinusOne M) :
    ((∀ a, stokesPressureForm Ω p.val (stokesBrickQ2CenterVelocity M F.lowCell a).val = 0) ∧
      (∀ a, stokesPressureForm Ω p.val (stokesBrickQ2CenterVelocity M F.highCell a).val = 0) ∧
      stokesPressureForm Ω p.val F.velocity.val = 0) ↔
      ∃ z : ℝ, ((p.val : V → ℝ) =ᵐ[volume.restrict (K F.lowCell)] fun _ => z) ∧
        (p.val : V → ℝ) =ᵐ[volume.restrict (K F.highCell)] fun _ => z := by
  rw [stokesBrickPMinusOne_centerKernel_cell M F.lowerCell p,
    stokesBrickPMinusOne_centerKernel_cell M F.upperCell p]
  constructor
  · rintro ⟨⟨lo, hl⟩, ⟨hi, hh⟩, hz⟩
    rw [stokesBrickCellConstants_facePressureRow M F p.val lo hi hl hh] at hz
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left F.fluxMass_pos.ne')
    exact ⟨lo, hl, he.symm ▸ hh⟩
  · rintro ⟨z, hl, hh⟩
    exact ⟨⟨z, hl⟩, ⟨z, hh⟩, by
      rw [stokesBrickCellConstants_facePressureRow M F p.val z z hl hh, sub_self, mul_zero]⟩

/-- After the center tests kill the slopes, the actual normal face test
forces equality of the two incident pressure constants. -/
theorem stokesBrickPMinusOne_kernel_constants_match {A : Type*}
    {T : StokesBrickTaylorHoodTilePartition (A := A) M}
    (C : ∀ i, StokesBrickCartesianCell M i) (p : stokesBrickPMinusOne M)
    (hp : ∀ v : stokesBrickTaylorHoodVelocity M, stokesPressureForm Ω p.val v.val = 0) :
    ∃ c : I → ℝ, (∀ i, (p.val : V → ℝ) =ᵐ[volume.restrict (K i)] fun _ => c i) ∧
      ∀ F : StokesBrickTaylorHoodTileInterface T, c F.lowCell = c F.highCell := by
  choose c hc using (stokesBrickPMinusOne_centerKernel M C p).1
    (fun i a => hp (stokesBrickQ2CenterVelocity M i a))
  refine ⟨c, hc, fun F => ?_⟩
  have h := (stokesBrickCellConstants_facePressureRow M F p.val _ _
    (hc F.lowCell) (hc F.highCell)).symm.trans (hp F.velocity)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left F.fluxMass_pos.ne')

end
end ElmanSilvesterWathen.Chapter03
