/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateCoefficientControl
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateCover

/-! # Physical pressure mass on a Cartesian Taylor–Hood plate -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set TopologicalSpace

noncomputable section

namespace StokesBrickTaylorHoodPlatePatch

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I}
local notation "C" => Fin 2 × Fin 2
local notation "E₁" => M.nodalAssembly poissonQ1BrickFamily
local notation "K" e => (M.partition.cell e : Set V)

variable (P : StokesBrickTaylorHoodPlatePatch M)

/-- The widths of one plate cell in the three Cartesian directions. -/
def cellWidths (c : C) : Fin 3 → ℝ := ![P.width.thin, P.width.first c.1, P.width.second c.2]

/-- All three physical cell widths are positive. -/
theorem cellWidths_pos (c : C) (k : Fin 3) : 0 < P.cellWidths c k := by
  fin_cases k
  · exact P.width.thin_pos
  · exact P.width.first_pos c.1
  · exact P.width.second_pos c.2

/-- The union of the four open brick cells. For volume norms the
interfaces have measure zero. -/
def domain : Opens V := ⨆ c : C, M.partition.cell (P.cell c)

/-- Each plate cell lies in the patch domain. -/
theorem cell_le_domain (c : C) : M.partition.cell (P.cell c) ≤ P.domain :=
  le_iSup (fun z => M.partition.cell (P.cell z)) c

/-- The physical plate lies in the fitted mesh domain. -/
theorem domain_le : P.domain ≤ Ω :=
  iSup_le fun c => M.partition.cell_le (P.cell c)

local notation "μP" => volume.restrict (P.domain : Set V)

/-- The plate volume decomposes into its actual four open cells. -/
theorem volume_restrict_eq_sum :
    μP = ∑ c : C, volume.restrict (K (P.cell c)) := by
  change volume.restrict ((⨆ c : C, M.partition.cell (P.cell c) : Opens V) : Set V) = _
  rw [Opens.coe_iSup, Measure.restrict_iUnion, Measure.sum_fintype]
  · intro c d hn
    exact M.partition.cell_disjoint (P.cell.injective.ne hn)
  · exact fun c => (M.partition.cell (P.cell c)).isOpen.measurableSet

/-- The restricted volume on the fitted plate is finite. -/
instance finiteVolume : IsFiniteMeasure μP :=
  isFiniteMeasure_restrict.2 ((M.bounded.subset P.domain_le).measure_lt_top.ne)

/-- The physical volume of the plate. -/
def volumeReal : ℝ := (μP).real univ

/-- The plate volume is the sum of the products of the physical cell widths. -/
theorem volumeReal_eq : P.volumeReal = ∑ c : C, ∏ k, P.cellWidths c k := by
  calc
    _ = ∫ _ : V, (1 : ℝ) ∂μP := by simp [volumeReal]
    _ = ∑ c : C, ∫ _ : V in K (P.cell c), (1 : ℝ) := by
      rw [P.volume_restrict_eq_sum]
      exact integral_finsetSum_measure fun c _ =>
        (integrable_const _).mono_measure (Measure.restrict_mono (P.cell_le_domain c) le_rfl)
    _ = _ := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have he : (K (P.cell c)) =
          (axisBox (P.lower c) (P.lower c + P.cellWidths c) : Set V) :=
        congrArg (fun o : Opens V => (o : Set V)) (P.cell_eq c)
      rw [he]
      have hf : (fun _ : V => (1 : ℝ)) =
          (fun x => ∏ k : Fin 3, (fun _t : ℝ => (1 : ℝ)) (x k)) := by
        funext x
        simp
      rw [hf]
      erw [integral_axisBox_prod (P.lower c) (P.lower c + P.cellWidths c)
        (fun _ _ => (1 : ℝ))]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hp := (P.cellWidths_pos c k).le
      rw [integral_const, smul_eq_mul, mul_one]
      let J := Ioo (P.lower c k) ((P.lower c + P.cellWidths c) k)
      change ((volume : Measure ℝ).restrict J).real univ = _
      rw [show ((volume : Measure ℝ).restrict J).real univ = volume.real J by
        simp [Measure.real]]
      unfold J
      rw [Real.volume_real_Ioo_of_le (by
        change P.lower c k ≤ P.lower c k + P.cellWidths c k
        linarith only [hp])]
      exact add_sub_cancel_left _ _

/-- The nondegenerate plate has positive physical volume. -/
theorem volumeReal_pos : 0 < P.volumeReal := by
  rw [P.volumeReal_eq]
  exact Finset.sum_pos (fun c _ => Finset.prod_pos fun k _ => P.cellWidths_pos c k)
    Finset.univ_nonempty

/-- A common upper bound on the widths gives the volume bound for four bricks. -/
theorem volumeReal_le {h : ℝ} (hh : ∀ c k, P.cellWidths c k ≤ h) :
    P.volumeReal ≤ 4 * h ^ 3 := by
  rw [P.volumeReal_eq]
  calc
    _ ≤ ∑ _ : C, ∏ _ : Fin 3, h :=
      Finset.sum_le_sum fun c _ => Finset.prod_le_prod₀
        (fun k _ => (P.cellWidths_pos c k).le) (fun k _ => hh c k)
    _ = _ := by norm_num [Finset.sum_const, Fintype.card_prod]

/-- Normalized coordinates of points in a cell are in the closed unit interval. -/
theorem unitCoord_mem (c : C) {x : V} (hx : x ∈ (M.partition.cell (P.cell c) : Set V)) (k : Fin 3) :
    (stokesBrickUnitCoordinates (P.lower c) (P.cellWidths c) x) k ∈ Icc (0 : ℝ) 1 := by
  have hh := P.cellWidths_pos c k
  have hx' : x ∈ (axisBox (P.lower c) (P.lower c + P.cellWidths c) : Set V) := by
    change x ∈ M.partition.cell (P.cell c) at hx
    rw [P.cell_eq c] at hx
    exact hx
  have hb := (mem_axisBox.1 hx') k
  change P.lower c k < x k ∧ x k < P.lower c k + P.cellWidths c k at hb
  change 0 ≤ (x k - P.lower c k) / P.cellWidths c k ∧
    (x k - P.lower c k) / P.cellWidths c k ≤ 1
  exact ⟨div_nonneg (sub_nonneg.2 hb.1.le) hh.le,
    (div_le_iff₀ hh).2 (by linarith only [hb.2])⟩

variable [Finite I]

/-- The assembled pressure restricted in volume to the plate. -/
def pressure (q : (E₁).nodes → ℝ) : StokesPressure P.domain :=
  Lp.monoMeasureL (Measure.restrict_mono P.domain_le le_rfl) (stokesBrickTaylorHoodPressure M q)

/-- The actual plate pressure minus its physical volume mean. -/
def fluctuation (q : (E₁).nodes → ℝ) : StokesPressure P.domain :=
  stokesPressureMeanZeroProjection P.domain (P.pressure q)

/-- Constant nodal data restrict to the same physical constant on the plate. -/
theorem pressure_const (t : ℝ) :
    P.pressure (fun _ => t) = t • stokesConstantPressure P.domain := by
  apply Lp.ext
  have hp (c : C) :
      (P.pressure (fun _ => t) : V → ℝ) =ᵐ[volume.restrict (K (P.cell c))] fun _ => t := by
    have hc : volume.restrict (K (P.cell c)) ≤ μP :=
      Measure.restrict_mono (P.cell_le_domain c) le_rfl
    have hP := Lp.coeFn_monoMeasureL (Measure.restrict_mono P.domain_le le_rfl)
      (stokesBrickTaylorHoodPressure M (fun _ => t))
    refine (hP.filter_mono (ae_mono hc)).trans ?_
    filter_upwards [stokesBrickTaylorHoodPressure_ae_cell M (fun _ => t) (P.cell c),
      ae_restrict_mem (M.partition.cell (P.cell c)).isOpen.measurableSet] with x hx hmem
    rw [hx]
    have hshape (b : Fin 3 → Fin 2) := P.pressure_shape c b hmem
    simp_rw [hshape, ← Finset.mul_sum]
    change t * (∑ b, stokesUnitBrickQ1Shape b (stokesBrickUnitCoordinates (P.lower c)
      (P.cellWidths c) x)) = t
    rw [stokesUnitBrickQ1Shape_sum, mul_one]
  have hae :
      (P.pressure (fun _ => t) : V → ℝ) =ᵐ[μP] fun _ => t := by
    let f : V → ℝ := P.pressure (fun _ => t)
    change ∀ᵐ x ∂μP, f x = t
    rw [P.volume_restrict_eq_sum, ← Measure.sum_fintype]
    exact Measure.ae_sum_iff.2 hp
  refine hae.trans ?_
  have hone : (stokesConstantPressure P.domain : V → ℝ) =ᵐ[μP] fun _ => 1 :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  filter_upwards [Lp.coeFn_smul t (stokesConstantPressure P.domain), hone] with x hx h1
  rw [hx, Pi.smul_apply, h1, smul_eq_mul, mul_one]

/-- The physical fluctuation is the restriction of the interpolant with
the actual volume mean subtracted from all nodal coefficients. -/
theorem fluctuation_eq_shift (q : (E₁).nodes → ℝ) :
    let m := (∫ x in (P.domain : Set V), P.pressure q x) / P.volumeReal
    P.fluctuation q = P.pressure (q - fun _ => m) := by
  intro m
  change stokesPressureMeanZeroProjection P.domain (P.pressure q) = _
  rw [stokesPressureMeanZeroProjection_eq_sub_average]
  have hp : P.pressure (q - fun _ => m) = P.pressure q - P.pressure (fun _ => m) := by
    simp only [pressure, map_sub]
  have hvol : P.volumeReal = (volume (P.domain : Set V)).toReal := by
    simp [volumeReal, Measure.real]
  rw [hp, P.pressure_const]
  simp only [m, hvol]

private theorem q1_nonneg (y : V) (hy : ∀ k, y k ∈ Icc (0 : ℝ) 1) (b : Fin 3 → Fin 2) :
    0 ≤ stokesUnitBrickQ1Shape b y := by
  unfold stokesUnitBrickQ1Shape
  refine Finset.prod_nonneg fun k _ => ?_
  generalize h : b k = v
  fin_cases v
  · simpa [stokesUnitP1Polynomial] using sub_nonneg.2 (hy k).2
  · simpa [stokesUnitP1Polynomial] using (hy k).1

set_option maxHeartbeats 2000000 in
-- The local L² density is a convex combination of the actual nodal data.
/-- The physical fluctuation mass is controlled by the volume and the
canonical anchored nodal fluctuation. -/
theorem fluctuation_norm_le (q : (E₁).nodes → ℝ) :
    ‖P.fluctuation q‖ ≤ Real.sqrt P.volumeReal *
      ‖stokesBrickPlateCoefficientFluctuation (fun b i j => q (P.vertex b i j))‖ := by
  let p (b : Fin 2) (i j : Fin 3) := q (P.vertex b i j)
  let A := ‖stokesBrickPlateCoefficientFluctuation p‖
  let t := p 0 0 0
  let w : StokesPressure P.domain := P.pressure q - t • stokesConstantPressure P.domain
  have hleast : ‖P.fluctuation q‖ ≤ ‖w‖ :=
    (stokesPressureMeanZeroProjection_isLeast P.domain (P.pressure q)).2 ⟨t, rfl⟩
  have hw (c : C) : ∀ᵐ x ∂volume.restrict (K (P.cell c)), |w x| ≤ A := by
    have hμ : volume.restrict (K (P.cell c)) ≤ μP :=
      Measure.restrict_mono (P.cell_le_domain c) le_rfl
    have hdiff := Lp.coeFn_sub (P.pressure q) (t • stokesConstantPressure P.domain)
    have hsm := Lp.coeFn_smul t (stokesConstantPressure P.domain)
    have hone := (memLp_const (μ := μP) (p := 2) (1 : ℝ)).coeFn_toLp
    have hP := Lp.coeFn_monoMeasureL (Measure.restrict_mono P.domain_le le_rfl)
      (stokesBrickTaylorHoodPressure M q)
    filter_upwards [hdiff.filter_mono (ae_mono hμ), hsm.filter_mono (ae_mono hμ),
      hone.filter_mono (ae_mono hμ), hP.filter_mono (ae_mono hμ),
      stokesBrickTaylorHoodPressure_ae_cell M q (P.cell c),
      ae_restrict_mem (M.partition.cell (P.cell c)).isOpen.measurableSet]
      with x hx hxt hx1 hxp hxq hmem
    change (stokesConstantPressure P.domain : V → ℝ) x = 1 at hx1
    change (P.pressure q : V → ℝ) x = _ at hxp
    change |(P.pressure q - t • stokesConstantPressure P.domain) x| ≤ A
    rw [hx, Pi.sub_apply, hxt, Pi.smul_apply, hx1, smul_eq_mul, mul_one, hxp, hxq]
    let y := stokesBrickUnitCoordinates (P.lower c) (P.cellWidths c) x
    have hshape (b : Fin 3 → Fin 2) := P.pressure_shape c b hmem
    simp_rw [hshape, P.vertex_eq]
    let d (b : Fin 3 → Fin 2) := p (b 0) (stokesTwoCellQ1Vertex c.1 (b 1))
      (stokesTwoCellQ1Vertex c.2 (b 2))
    change |(∑ b, d b * stokesUnitBrickQ1Shape b y) - t| ≤ A
    rw [show t = ∑ b, t * stokesUnitBrickQ1Shape b y by
      rw [← Finset.mul_sum, stokesUnitBrickQ1Shape_sum, mul_one], ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ b, A * stokesUnitBrickQ1Shape b y := Finset.sum_le_sum fun b _ => by
        have hnon := q1_nonneg y (P.unitCoord_mem c hmem) b
        rw [abs_mul, abs_of_nonneg hnon]
        apply mul_le_mul_of_nonneg_right _ hnon
        let f := stokesBrickPlateCoefficientFluctuation p
        change ‖f (b 0) (stokesTwoCellQ1Vertex c.1 (b 1))
          (stokesTwoCellQ1Vertex c.2 (b 2))‖ ≤ ‖f‖
        exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _))
      _ = A := by rw [← Finset.mul_sum, stokesUnitBrickQ1Shape_sum, mul_one]
  have hae : ∀ᵐ x ∂μP, |w x| ≤ A := by
    let f : V → ℝ := w
    change ∀ᵐ x ∂μP, |f x| ≤ A
    rw [P.volume_restrict_eq_sum, ← Measure.sum_fintype]
    exact Measure.ae_sum_iff.2 hw
  apply hleast.trans
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [L2.norm_sq_eq_integral_sq, mul_pow, Real.sq_sqrt (P.volumeReal_pos.le)]
  calc
    _ ≤ ∫ _ : V, A ^ 2 ∂μP := integral_mono_ae (Lp.memLp w).integrable_sq
      (integrable_const _) (hae.mono fun x hx => by
        change w x ^ 2 ≤ A ^ 2
        rw [← sq_abs (w x)]
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hx)
    _ = _ := by
      rw [integral_const, smul_eq_mul]
      rfl

end StokesBrickTaylorHoodPlatePatch
end
end ElmanSilvesterWathen.Chapter03
