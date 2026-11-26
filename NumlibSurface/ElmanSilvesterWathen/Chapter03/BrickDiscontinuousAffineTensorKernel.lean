/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickDiscontinuousAffineCenter
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTensorFineFaceVelocity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorTileIndex

/-! # Enclosed physical brick Q₂–P₋₁ kernel on the fitted tensor grid -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SimpleGraph TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonBrickMesh Ω I)
local notation "mΩ" => volume.restrict (Ω : Set V)
local notation "K[" i "]" => (M.partition.cell i : Set V)
local notation "P" => StokesPressure Ω

private theorem ae_of_cells {f g : V → ℝ}
    (h : ∀ i, f =ᵐ[volume.restrict K[i]] g) : f =ᵐ[mΩ] g := by
  classical
  let _ := Fintype.ofFinite I
  change ∀ᵐ x ∂mΩ, f x = g x
  rw [M.partition.volume_restrict_eq_sum, ae_finsetSum_measure_iff]
  exact fun i _ => h i

private abbrev finiteVolume : IsFiniteMeasure mΩ :=
  isFiniteMeasure_restrict.2 M.bounded.measure_lt_top.ne

/-- The physically enclosed brick pressure space uses the global volume-mean gauge. -/
def stokesBrickPMinusOneMeanZero : Submodule ℝ P :=
  let _ := finiteVolume M
  stokesBrickPMinusOne M ⊓ stokesMeanZeroPressure Ω

variable {M} {nx ny nz : ℕ}
local notation "J" => StokesBrickFineTensorIndex nx ny nz
local notation "F" => StokesBrickInteriorFineFace nx ny nz
local notation "ord[" i "]" => stokesBrickFineTensorCoord i

private theorem constant_along_fine_faces (c : J → ℝ) (h : ∀ e : F, c e.low = c e.high)
    (i j : J) : c i = c j := by
  let H : SimpleGraph J :=
    (pathGraph nx).boxProd ((pathGraph (2 * ny)).boxProd (pathGraph (2 * nz)))
  have step {x y : J} (a : Fin 3) (hs : ∀ k, ord[y] k =
      ord[x] k + if k = a then 1 else 0) : c x = c y := h ⟨(x, y, a), hs⟩
  have sx (a b : Fin nx) (y : Fin (2 * ny)) (z : Fin (2 * nz)) (hab : a.val + 1 = b.val) :
      c (a, y, z) = c (b, y, z) := step 0 (by
    intro k
    fin_cases k <;> simp [stokesBrickFineTensorCoord, hab])
  have sy (x : Fin nx) (a b : Fin (2 * ny)) (z : Fin (2 * nz)) (hab : a.val + 1 = b.val) :
      c (x, a, z) = c (x, b, z) := step 1 (by
    intro k
    fin_cases k <;> simp [stokesBrickFineTensorCoord, hab])
  have sz (x : Fin nx) (y : Fin (2 * ny)) (a b : Fin (2 * nz)) (hab : a.val + 1 = b.val) :
      c (x, y, a) = c (x, y, b) := step 2 (by
    intro k
    fin_cases k <;> simp [stokesBrickFineTensorCoord, hab])
  have ha : ∀ {x y}, H.Adj x y → c x = c y := by
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ hxy
    change (_ ∧ (y, z) = (y', z')) ∨ (_ ∧ x = x') at hxy
    rcases hxy with ⟨hd, he⟩ | ⟨hd, rfl⟩
    · cases he
      rcases pathGraph_adj.1 hd with hh | hh
      · exact sx _ _ _ _ hh
      · exact (sx _ _ _ _ hh).symm
    · change (_ ∧ z = z') ∨ (_ ∧ y = y') at hd
      rcases hd with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
      · rcases pathGraph_adj.1 hd with hh | hh
        · exact sy _ _ _ _ hh
        · exact (sy _ _ _ _ hh).symm
      · rcases pathGraph_adj.1 hd with hh | hh
        · exact sz _ _ _ _ hh
        · exact (sz _ _ _ _ hh).symm
  have hc : H.Preconnected := (preconnected_pathGraph _).boxProd
    ((preconnected_pathGraph _).boxProd (preconnected_pathGraph _))
  obtain ⟨w⟩ := hc i j
  induction w with
  | nil => rfl
  | cons e _ he => exact (ha e).trans he

variable (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)

/-- On a fitted tensor grid, the actual normal face test pairs a cellwise
constant pressure with exactly its jump across the two incident fine bricks. -/
theorem StokesBrickTaylorHoodTensorGrid.cellConstants_fineFacePressureRow
    (p : P) (c : J → ℝ) (h : ∀ i, (p : V → ℝ) =ᵐ[volume.restrict K[G.cells i]] fun _ => c i)
    (e : F) : stokesPressureForm Ω p (G.interiorFineFaceVelocity e).val =
      G.interiorFineFaceMass e * (c e.low - c e.high) := by
  classical
  let D := stokesDivergence Ω (G.interiorFineFaceVelocity e).val
  change ⟪p, D⟫_ℝ = _
  rw [L2.inner_eq_integral_mul, G.fineElementPartition.integral_mul_eq_sum]
  calc
    _ = ∑ i, c i * ∫ x in K[G.cells i], D x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∫ x in K[G.cells i], p x * D x) = _
      rw [← integral_const_mul]
      exact integral_congr_ae ((h i).mono fun x hx => congrArg (fun t : ℝ => t * D x) hx)
    _ = _ := by
      change (∑ i, c i * ∫ x in K[G.cells i],
        stokesDivergence Ω (G.interiorFineFaceVelocity e).val x) = _
      simp_rw [G.interiorFineFaceVelocity_cellFlux, mul_sub, mul_ite, mul_zero]
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

set_option maxHeartbeats 1500000 in
-- Use both independent families of actual homogeneous velocities before passing to the gauge.
/-- Every pressure in the physical Q₂–P₋₁ kernel is a single constant on a
fitted tensor grid. The fine-face tests also connect cells inside plates. -/
theorem stokesBrickQ2PMinusOne_tensorKernel_constants
    (G : StokesBrickTaylorHoodTensorGrid M nx ny nz) (p : stokesBrickPMinusOne M)
    (hc₀ : ∀ i a, stokesPressureForm Ω p.val (stokesBrickQ2CenterVelocity M i a).val = 0)
    (hf₀ : ∀ e, stokesPressureForm Ω p.val (G.interiorFineFaceVelocity e).val = 0) :
    let _ := finiteVolume M
    ∃ c : ℝ, p.val = c • stokesConstantPressure Ω := by
  let _ := finiteVolume M
  let C (i : I) := G.cartesianCell (G.cells.symm i) (G.cells.apply_symm_apply i).symm
  choose c hc using (stokesBrickPMinusOne_centerKernel M C p).1
    hc₀
  have hm (e : F) : c (G.cells e.low) = c (G.cells e.high) := by
    have he := (G.cellConstants_fineFacePressureRow p.val (c ∘ G.cells)
      (fun i => hc (G.cells i)) e).symm.trans (hf₀ e)
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (G.interiorFineFaceMass_pos e).ne')
  by_cases hi : Nonempty I
  · obtain ⟨i₀⟩ := hi
    have hv (i : I) : c i = c i₀ := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        constant_along_fine_faces (c ∘ G.cells) hm (G.cells.symm i) (G.cells.symm i₀)
    refine ⟨c i₀, Lp.ext (ae_of_cells M fun i => ?_)⟩
    have he := (Lp.coeFn_smul (c i₀) (stokesConstantPressure Ω)).trans
      ((memLp_const (μ := mΩ) (p := 2) (1 : ℝ)).coeFn_toLp.const_smul (c i₀))
    filter_upwards [hc i, ae_mono (Measure.restrict_mono (M.partition.cell_le i) le_rfl) he]
      with x hx hy
    rw [hx, hv i, hy, Pi.smul_apply, smul_eq_mul, mul_one]
  · exact ⟨0, Lp.ext (ae_of_cells M fun i => (hi ⟨i⟩).elim)⟩

/-- The volume-gauged physical pressure kernel on a fitted tensor grid is trivial. -/
theorem stokesBrickQ2PMinusOne_tensorMeanZero_kernel
    (G : StokesBrickTaylorHoodTensorGrid M nx ny nz) (p : stokesBrickPMinusOneMeanZero M)
    (hc₀ : ∀ i a, stokesPressureForm Ω p.val (stokesBrickQ2CenterVelocity M i a).val = 0)
    (hf₀ : ∀ e, stokesPressureForm Ω p.val (G.interiorFineFaceVelocity e).val = 0) : p = 0 := by
  let _ := finiteVolume M
  obtain ⟨c, hc⟩ := stokesBrickQ2PMinusOne_tensorKernel_constants G ⟨p.val, p.property.1⟩ hc₀ hf₀
  have hinner := (mem_stokesMeanZeroPressure_iff_inner Ω p.val).1 p.property.2
  apply Subtype.ext
  have he : ⟪p.val, p.val⟫_ℝ = 0 := calc
    ⟪p.val, p.val⟫_ℝ = ⟪c • stokesConstantPressure Ω, p.val⟫_ℝ :=
      congrArg (fun q => ⟪q, p.val⟫_ℝ) hc
    _ = 0 := by rw [real_inner_smul_left, hinner, mul_zero]
  rw [real_inner_self_eq_norm_sq] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)

private def evaluation (v : stokesBrickTaylorHoodVelocity M) :
    stokesBrickPMinusOneMeanZero M →ₗ[ℝ] ℝ where
  toFun p := stokesPressureForm Ω p.val v.val
  map_add' p q := by simp
  map_smul' t p := by simp

private def observations (G : StokesBrickTaylorHoodTensorGrid M nx ny nz) :
    stokesBrickPMinusOneMeanZero M →ₗ[ℝ] ((I × Fin 3 → ℝ) × (F → ℝ)) :=
  (LinearMap.pi fun i => evaluation (stokesBrickQ2CenterVelocity M i.1 i.2)).prod
    (LinearMap.pi fun e => evaluation (G.interiorFineFaceVelocity e))

set_option maxHeartbeats 2300000 in
-- Finite row observations inject the gauged space into a finite-dimensional product.
/-- Each fixed fitted tensor grid has a positive enclosed inf–sup constant
in the physical L² pressure and full H¹ velocity norms. -/
theorem stokesBrickQ2PMinusOne_finiteTensorInfSup
    (G : StokesBrickTaylorHoodTensorGrid M nx ny nz) :
    ∃ β > 0, ∀ p : stokesBrickPMinusOneMeanZero M,
      β * ‖p‖ ≤
        ‖(stokesPressureForm Ω p.val).comp (stokesBrickTaylorHoodVelocity M).subtypeL‖ := by
  let Q := stokesBrickPMinusOneMeanZero M
  let X := stokesBrickTaylorHoodVelocity M
  let _ := Fintype.ofFinite I
  have hinj : Function.Injective (observations G) := by
    apply LinearMap.ker_eq_bot.1
    apply le_antisymm ?_ bot_le
    intro p hp
    have h := LinearMap.mem_ker.1 hp
    refine (Submodule.mem_bot ℝ).2 (stokesBrickQ2PMinusOne_tensorMeanZero_kernel G p ?_ ?_)
    · intro i a
      exact congrArg (fun z : (I × Fin 3 → ℝ) × (F → ℝ) => z.1 (i, a)) h
    · intro e
      exact congrArg (fun z : (I × Fin 3 → ℝ) × (F → ℝ) => z.2 e) h
  let _ : FiniteDimensional ℝ Q := FiniteDimensional.of_injective (observations G) hinj
  let B : Q →ₗ[ℝ] (X →L[ℝ] ℝ) :=
    { toFun := fun p => (stokesPressureForm Ω p.val).comp X.subtypeL
      map_add' := by intro p q; ext v; simp
      map_smul' := by intro t p; ext v; simp }
  have hk : LinearMap.ker B = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro p hp
    have he := LinearMap.mem_ker.1 hp
    have hz (v : X) : stokesPressureForm Ω p.val v.val = 0 :=
      congrArg (fun b : X →L[ℝ] ℝ => b v) he
    exact (Submodule.mem_bot ℝ).2 (stokesBrickQ2PMinusOne_tensorMeanZero_kernel G p
      (fun i a => hz (stokesBrickQ2CenterVelocity M i a))
      (fun e => hz (G.interiorFineFaceVelocity e)))
  obtain ⟨L, hL, hanti⟩ := LinearMap.exists_antilipschitzWith B hk
  have hpos : 0 < (L : ℝ) := hL
  refine ⟨(L : ℝ)⁻¹, inv_pos.2 hpos, fun p => ?_⟩
  have he := hanti.le_mul_dist p 0
  rw [map_zero, dist_zero_right, dist_zero_right] at he
  change (L : ℝ)⁻¹ * ‖p‖ ≤ ‖B p‖
  rw [← div_eq_inv_mul, div_le_iff₀ hpos, mul_comm]
  exact he

end
end ElmanSilvesterWathen.Chapter03
