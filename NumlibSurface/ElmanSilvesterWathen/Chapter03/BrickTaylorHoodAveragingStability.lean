/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodAveragingDiscrepancy
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorInterfaces
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTileFaceTransfer

/-! # Mesh-uniform gradient and physical face residual estimates for brick averaging -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}

local notation "U₀" => stokesZeroBoundaryVelocity Ω

section FineGrid

variable (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)

local notation "J" => StokesBrickFineTensorIndex nx ny nz
local notation "C[" i "]" => G.cartesianCell i (e := G.cells i) rfl
local notation "K[" i "]" => (M.partition.cell (G.cells i) : Set V)
local notation "mΩ" => volume.restrict (Ω : Set V)

namespace StokesBrickTaylorHoodTensorGrid

/-- The squared physical derivatives on the fine bricks sum to the global
gradient energy of the component. -/
theorem averagingCellEnergy_sum_eq (u : U₀) (k : Fin 3) :
    (∑ i : J, G.averagingCellEnergy i u k) = gradNorm (u.val k) ^ 2 := by
  let _ : Fintype I := Fintype.ofEquiv J G.cells
  unfold averagingCellEnergy
  rw [Finset.sum_comm, gradNorm, PiLp.norm_sq_eq_of_L2]
  simp only [grad_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  let D := weakDeriv (u.val k) (MultiIndexLE.single a)
  let f : V → ℝ := fun x => D x ^ 2
  simp only [L2.norm_sq_eq_integral_sq]
  change (∑ i : J, _) = ∫ x, f x ∂mΩ
  have hi : Integrable f mΩ := (Lp.memLp D).integrable_sq
  calc
    _ = ∑ i : J, ∫ x in K[i], f x := by
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
      exact (SobolevMultiIndex.weakDeriv_restrictL (M.partition.cell_le (G.cells i)) (u.val k)
        (MultiIndexLE.single a)).mono fun x hx => congrArg (fun b : ℝ => b ^ 2) hx
    _ = ∑ i : I, ∫ x in (M.partition.cell i : Set V), f x :=
      Equiv.sum_comp G.cells (fun i => ∫ x in (M.partition.cell i : Set V), f x)
    _ = _ := by
      rw [M.partition.volume_restrict_eq_sum]
      exact (integral_finsetSum_measure fun i _ =>
        hi.mono_measure (Measure.restrict_mono (M.partition.cell_le i) le_rfl)).symm

private theorem volume_le {h ρ : ℝ} (i : J) (hs : ∀ k, G.width i k ≤ ρ * h) :
    volume.real (K[i]) ≤ (ρ * h) ^ 3 := by
  rw [C[i].volumeReal_eq]
  calc
    _ ≤ ∏ _k : Fin 3, ρ * h := Finset.prod_le_prod₀
      (fun k _ => (G.width_pos i k).le) (fun k _ => hs k)
    _ = _ := by simp

private theorem area_le {h ρ : ℝ} (i : J) (a : Fin 3) (hs : ∀ k, G.width i k ≤ ρ * h) :
    C[i].traceArea a ≤ (ρ * h) ^ 2 := by
  have hc : (Finset.univ.erase a).card = 2 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
  change (∏ k ∈ Finset.univ.erase a, G.width i k) ≤ _
  calc
    _ ≤ ∏ _k ∈ Finset.univ.erase a, ρ * h := Finset.prod_le_prod₀
      (fun k _ => (G.width_pos i k).le) (fun k _ => hs k)
    _ = _ := by rw [Finset.prod_const, hc]

variable [Finite I]

local notation "Q[" u "]" => stokesBrickQ2VelocityAveragingL M u

private def averagedHomogeneous (u : U₀) : U₀ :=
  ⟨Q[u].val, stokesBrickTaylorHoodVelocity_le_zeroBoundary M Q[u].property⟩

set_option maxHeartbeats 2200000 in
-- Sum the physical derivative components after using the nodal discrepancy.
private theorem localGrad_sq_le {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h) (i : J) (u : U₀) (k : Fin 3) :
    G.averagingCellEnergy i (averagedHomogeneous (M := M) u) k ≤
      (48 * 26244) * ρ ^ 4 * G.averagingPatchEnergy i u k := by
  let δ := stokesBrickQ2AveragingDiscrepancy (M := M) (G.cells i) (u.val k)
  have hv := G.volume_le i (fun a => (hs i a).2)
  have hd := G.averagingDiscrepancy_sq_le hh hρ hs i u k
  change h * δ ^ 2 ≤ _ at hd
  unfold averagingCellEnergy
  calc
    _ ≤ ∑ _a : Fin 3, volume.real (K[i]) * ((4 / h) * δ) ^ 2 :=
      Finset.sum_le_sum fun a _ => C[i].averaging_partial_sq_le hh (fun k => (hs i k).1) u k a
    _ ≤ ∑ _a : Fin 3, (ρ * h) ^ 3 * ((4 / h) * δ) ^ 2 :=
      Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right hv (sq_nonneg _)
    _ = 48 * ρ ^ 3 * (h * δ ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hh.ne']
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)

/-- The concrete incident-mean Q₂ map has a mesh-uniform gradient norm bound
on Cartesian tensor bricks with common comparable-width bounds. -/
theorem averagingGradient_sq_le {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h) (u : U₀) :
    stokesVelocityGradientNorm Q[u].val ^ 2 ≤
      34012224 * ρ ^ 4 * stokesVelocityGradientNorm u.val ^ 2 := by
  have he (k : Fin 3) :
      gradNorm (Q[u].val k) ^ 2 ≤ 34012224 * ρ ^ 4 * gradNorm (u.val k) ^ 2 := by
    change gradNorm ((averagedHomogeneous (M := M) u).val k) ^ 2 ≤ _
    rw [← G.averagingCellEnergy_sum_eq, ← G.averagingCellEnergy_sum_eq]
    calc
      _ ≤ ∑ i : J, (48 * 26244) * ρ ^ 4 * G.averagingPatchEnergy i u k :=
        Finset.sum_le_sum fun i _ => G.localGrad_sq_le hh hρ hs i u k
      _ = (48 * 26244) * ρ ^ 4 * ∑ i : J, G.averagingPatchEnergy i u k := by
        rw [Finset.mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (G.averagingPatchEnergy_sum_le u k)
        (by positivity)).trans_eq (by ring)
  unfold stokesVelocityGradientNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => he k

set_option maxHeartbeats 2300000 in
-- The area term is divided by the cube of the common physical length.
/-- The actual interpolation error on a physical fine face satisfies the
scaled flux estimate needed for the tile face correction. -/
theorem averagingTraceResidual_scaled_sq_le {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h)
    (i : J) (u : U₀) (k a : Fin 3) (upper : Bool) :
    (C[i].globalIntegratedTraceL a upper (u.val k - Q[u].val k)) ^ 2 / h ^ 3 ≤
      (2 * ρ ^ 3 + 52488 * ρ ^ 5) * G.averagingPatchEnergy i u k := by
  let δ := stokesBrickQ2AveragingDiscrepancy (M := M) (G.cells i) (u.val k)
  let E := G.averagingPatchEnergy i u k
  let d := weakDeriv (stokesBrickCellRestrictL M (G.cells i) (u.val k)) (MultiIndexLE.single a)
  have hv := G.volume_le i (fun b => (hs i b).2)
  have ha := G.area_le i a (fun b => (hs i b).2)
  have hE : ‖d‖ ^ 2 ≤ E := by
    have he : ‖d‖ ^ 2 ≤ G.averagingCellEnergy i u k :=
      Finset.single_le_sum
        (f := fun b => ‖weakDeriv (stokesBrickCellRestrictL M (G.cells i) (u.val k))
          (MultiIndexLE.single b)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    exact he.trans (Finset.single_le_sum (f := fun j => G.averagingCellEnergy j u k)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((mem_stokesBrickAveragingPatch i i).2 (stokesBrickAveragingNear_refl i)))
  have hd : h * δ ^ 2 ≤ 26244 * ρ * E := G.averagingDiscrepancy_sq_le hh hρ hs i u k
  refine (div_le_iff₀ (pow_pos hh 3)).2 ?_
  calc
    _ ≤ 2 * (volume.real (K[i]) * ‖d‖ ^ 2 + C[i].traceArea a ^ 2 * δ ^ 2) :=
      C[i].averaging_traceResidual_sq_le u k a upper
    _ ≤ 2 * ((ρ * h) ^ 3 * E + ((ρ * h) ^ 2) ^ 2 * δ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (mul_le_mul hv hE (sq_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right ((sq_le_sq₀ (C[i].traceArea_pos a).le (sq_nonneg _)).2 ha)
          (sq_nonneg _))
    _ = h ^ 3 * (2 * ρ ^ 3 * E + 2 * ρ ^ 4 * (h * δ ^ 2)) := by ring
    _ ≤ h ^ 3 * (2 * ρ ^ 3 * E + 2 * ρ ^ 4 * (26244 * ρ * E)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hd (by positivity))) (pow_nonneg hh.le 3)
    _ = _ := by ring

end StokesBrickTaylorHoodTensorGrid
end FineGrid

namespace StokesBrickTaylorHoodTensorTiling

variable {G : StokesBrickTaylorHoodPairedTensorGrid M nx ny nz} [Finite I]
  (S : StokesBrickTaylorHoodTensorTiling G)

local notation "J" => StokesBrickFineTensorIndex nx (2 * ny) (2 * nz)
local notation "C[" i "]" => G.cartesianCell i (e := G.cells i) rfl

local notation "E" => StokesBrickTensorTileFaceIndex nx ny nz
local notation "H" => SobolevEuclidean 3 1 2 Ω
local notation "Q[" u "]" => stokesBrickQ2VelocityAveragingL M u

/-- Integrated oriented normal residuals of the concrete averaged velocity
on all the actual selected tile faces. -/
def averagingNormalResidualL : U₀ →L[ℝ] (E → ℝ) :=
  ContinuousLinearMap.pi fun e =>
    (C[e.lowFine].globalIntegratedTraceL e.axis true).comp
      (((PiLp.proj 2 (fun _ : Fin 3 => H) e.axis).comp (stokesZeroBoundaryVelocity Ω).subtypeL) -
        ((PiLp.proj 2 (fun _ : Fin 3 => H) e.axis).comp
          ((stokesBrickTaylorHoodVelocity M).subtypeL.comp (stokesBrickQ2VelocityAveragingL M))))

/-- Each residual is the actual integrated normal interpolation error from
the lower incident fine brick. -/
theorem averagingNormalResidualL_apply (e : E) (u : U₀) :
    averagingNormalResidualL (G := G) u e =
      C[e.lowFine].globalIntegratedTraceL e.axis true (u.val e.axis - Q[u].val e.axis) := rfl

/-- The upper brick gives the same integrated normal residual when the
same normal orientation is used. -/
theorem averagingNormalResidualL_eq_high (e : E) (u : U₀) :
    averagingNormalResidualL (G := G) u e =
      C[e.highFine].globalIntegratedTraceL e.axis false (u.val e.axis - Q[u].val e.axis) := by
  let v : U₀ := ⟨u.val - Q[u].val, (stokesZeroBoundaryVelocity Ω).sub_mem u.property
    (stokesBrickTaylorHoodVelocity_le_zeroBoundary M Q[u].property)⟩
  have hn : stokesBrickFineTensorCoord e.highFine e.axis =
      stokesBrickFineTensorCoord e.lowFine e.axis + 1 := by
    exact (e.highFine_coord e.axis).trans (by rw [ite_eq_left rfl])
  have ht (k : Fin 3) (hk : k ≠ e.axis) :
      stokesBrickFineTensorCoord e.highFine k = stokesBrickFineTensorCoord e.lowFine k := by
    simpa only [ite_eq_right hk, add_zero] using e.highFine_coord k
  exact C[e.lowFine].globalIntegratedTraceL_eq_of_matching C[e.highFine] e.axis
    (G.normal_eq hn) (fun k hk => (G.tangent_eq (ht k hk)).1)
      (fun k hk => (G.tangent_eq (ht k hk)).2) v e.axis

set_option maxHeartbeats 3000000 in
-- Regroup the faces by their lower bricks and use the checked overlap bound.
/-- The actual oriented face residuals have a mesh-uniform weighted
energy bound on the fitted tensor tiling. -/
theorem averagingNormalResidual_sq_sum_le (S : StokesBrickTaylorHoodTensorTiling G) {h ρ : ℝ}
    (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h) (u : U₀) :
    (∑ e : E, (averagingNormalResidualL (G := G) u e) ^ 2 / h ^ 3) ≤
      162 * (2 * ρ ^ 3 + 52488 * ρ ^ 5) * stokesVelocityGradientNorm u.val ^ 2 := by
  classical
  let r (e : E) := (averagingNormalResidualL (G := G) u e) ^ 2 / h ^ 3
  let P (i : J) := ∑ k : Fin 3, G.averagingPatchEnergy i u k
  let B := 2 * ρ ^ 3 + 52488 * ρ ^ 5
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hEp (i : J) (k : Fin 3) : 0 ≤ G.averagingPatchEnergy i u k :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP (i : J) : 0 ≤ P i := Finset.sum_nonneg fun _ _ => hEp i _
  have hf (e : E) : r e ≤ B * P e.lowFine := by
    have he := G.averagingTraceResidual_scaled_sq_le hh hρ hs e.lowFine u e.axis e.axis true
    exact he.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun k _ => hEp e.lowFine k) (Finset.mem_univ e.axis)) hB)
  let A (i : J) := (Finset.univ : Finset E).filter (fun e => e.lowFine = i)
  have hA (i : J) : (A i).card ≤ 6 := by
    have hsub : A i ⊆ S.faceFamily.incident (G.cells i) := by
      intro e he
      have he' := (Finset.mem_filter.mp he).2
      apply (S.faceFamily.mem_incident (G.cells i) e).2
      left
      change G.cells i = (S.plate e.low).cell e.lowSlot
      rw [S.cell_eq]
      exact congrArg G.cells he'.symm
    exact (Finset.card_le_card hsub).trans (S.faceFamily.incident_card_le (G.cells i))
  have hlocal (i : J) : (∑ e ∈ A i, r e) ≤ 6 * (B * P i) := by
    calc
      _ ≤ ∑ _e ∈ A i, B * P i := by
        refine Finset.sum_le_sum fun e he => ?_
        have hi := (Finset.mem_filter.mp he).2
        exact (hf e).trans_eq (by rw [hi])
      _ = ((A i).card : ℝ) * (B * P i) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hA i) (mul_nonneg hB (hP i))
  have hglobal : (∑ i : J, P i) ≤ 27 * ∑ k : Fin 3, gradNorm (u.val k) ^ 2 := by
    simp only [P, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun k _ => (G.averagingPatchEnergy_sum_le u k).trans_eq
      (congrArg (27 * ·) (G.averagingCellEnergy_sum_eq u k))
  change (∑ e : E, r e) ≤ _
  unfold stokesVelocityGradientNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc
    _ = ∑ i : J, ∑ e ∈ A i, r e := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (g := fun e : E => e.lowFine)
        (fun _ _ => Finset.mem_univ _) r
    _ ≤ ∑ i : J, 6 * (B * P i) := Finset.sum_le_sum fun i _ => hlocal i
    _ = 6 * B * ∑ i : J, P i := by simp only [mul_assoc, Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hglobal (by positivity)).trans_eq (by dsimp [B]; ring)

open StokesBrickTaylorHoodTileFaceFamily

private theorem velocityGradient_sq_le_norm_sq (u : U₀) :
    stokesVelocityGradientNorm u.val ^ 2 ≤ ‖u‖ ^ 2 :=
  (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).2 (stokesVelocityGradientNorm_le u.val)

set_option maxHeartbeats 2000000 in
-- Supply the previously abstract interpolant and residual estimates with physical maps.
/-- The concrete averaging and trace residual maps provide the nodal
transfer of Lemma 3.8 once their signed fine-face rows are assembled
into the physical tile divergence balance. -/
def averagingNodalTransfer_of_balance (S : StokesBrickTaylorHoodTensorTiling G)
    {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h)
    (hb : ∀ (u : U₀) a, tileMoments S.partition u.val a - tileMoments S.partition Q[u].val a =
      ∑ e : E, averagingNormalResidualL (G := G) u e * (S.faceFamily.face e).incidence a) :
    S.faceFamily.NodalTransfer (fun _ => h)
      (Real.sqrt (34012224 * ρ ^ 4)) (Real.sqrt (162 * (2 * ρ ^ 3 + 52488 * ρ ^ 5))) where
  interpolate := (stokesBrickQ2VelocityAveragingL M).toLinearMap
  residual := (averagingNormalResidualL (G := G)).toLinearMap
  interpolate_grad_le u := by
    change stokesVelocityGradientNorm Q[u].val ≤ Real.sqrt (34012224 * ρ ^ 4) * ‖u‖
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 34012224 * ρ ^ 4)]
    exact (G.averagingGradient_sq_le hh hρ hs u).trans
      (mul_le_mul_of_nonneg_left (velocityGradient_sq_le_norm_sq u) (by positivity))
  residual_sq_le u := by
    change (∑ e : E, (averagingNormalResidualL (G := G) u e) ^ 2 / h ^ 3) ≤
      Real.sqrt (162 * (2 * ρ ^ 3 + 52488 * ρ ^ 5)) ^ 2 * ‖u‖ ^ 2
    rw [Real.sq_sqrt (by positivity : 0 ≤ 162 * (2 * ρ ^ 3 + 52488 * ρ ^ 5))]
    exact (S.averagingNormalResidual_sq_sum_le hh hρ hs u).trans
      (mul_le_mul_of_nonneg_left (velocityGradient_sq_le_norm_sq u) (by positivity))
  balance := hb

end StokesBrickTaylorHoodTensorTiling

end
end ElmanSilvesterWathen.Chapter03
