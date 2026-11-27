/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ParityTetrahedralCubeMesh

/-! # Physical corner pressure on every parity refinement -/

namespace ElmanSilvesterWathen.Chapter03.ParityTetrahedralCube

open Approximation.SimplexLagrange Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

private def zeroBox {N : ℕ} (hN : 0 < N) : Fin 3 → Fin N := fun _ => ⟨0, hN⟩

/-- The unchanged local corner pattern in the Cartesian box at the origin. -/
def cornerCell {N : ℕ} (hN : 0 < N) : CellIndex N :=
  (zeroBox hN, FiveTetrahedralCube.cornerCell)

private theorem zeroBox_parity {N : ℕ} (hN : 0 < N) : parity (zeroBox hN) = false := by
  simp [parity, lower, zeroBox]

private theorem cornerBit_zero :
    ∀ k : Fin 3, vertexBit false FiveTetrahedralCube.cornerCell 0 k = 0 := by
  decide

/-- The distinguished physical vertex stays at the origin at every scale. -/
theorem corner_vertex_eq_zero {N : ℕ} (hN : 0 < N) : vertex hN (cornerCell hN) 0 = 0 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  ext k
  have h := latticeVertex_eq hN (cornerCell hN) 0 k
  simp only [latticeVertex, cornerCell, zeroBox_parity, cornerBit_zero, add_zero] at h
  have hz : lower (zeroBox hN) k = 0 := rfl
  rw [hz, Int.cast_zero] at h
  exact (mul_eq_zero.1 h).resolve_left hn

/-- Only the distinguished corner tetrahedron uses the origin as a vertex. -/
theorem corner_vertex_incidence {N : ℕ} (hN : 0 < N) (j : CellIndex N)
    (hj : j ≠ cornerCell hN) (b : Fin 4) : vertex hN j b ≠ vertex hN (cornerCell hN) 0 := by
  intro he
  have hz : vertex hN j b = 0 := he.trans (corner_vertex_eq_zero hN)
  have ha : j.1 = zeroBox hN := by
    funext k
    apply Fin.ext
    have h := latticeVertex_eq hN j b k
    rw [hz] at h
    have hs : latticeVertex j b k = 0 := by
      exact_mod_cast (by simpa using h.symm : (latticeVertex j b k : ℝ) = 0)
    obtain hb | hb := vertexBit_cases (parity j.1) j.2 b k <;>
      simp only [latticeVertex, hb, lower] at hs <;>
      change (j.1 k : ℕ) = 0 <;> omega
  have hj' : j.2 ≠ FiveTetrahedralCube.cornerCell := by
    intro hc
    exact hj (Prod.ext ha hc)
  have hr := congrArg (localPoint hN j.1) he
  rw [localPoint_vertex] at hr
  change FiveTetrahedralCube.vertex j.2 b =
    localPoint hN j.1 (vertex hN (cornerCell hN) 0) at hr
  rw [ha] at hr
  have hr' := localPoint_vertex hN (cornerCell hN) 0
  exact FiveTetrahedralCube.corner_vertex_incidence j.2 hj' b (hr.trans hr')

private theorem cornerLocal_zeroBox {N : ℕ} (hN : 0 < N) (x : V) (k : Fin 3) :
    FiveTetrahedralCube.cornerLocal 0 (localPoint hN (zeroBox hN) x) k = (N : ℝ) * x k := by
  rw [FiveTetrahedralCube.cornerLocal, localPoint_apply, zeroBox_parity]
  fin_cases k <;>
    simp [FiveTetrahedralCube.cornerSign, FiveTetrahedralCube.cornerCoord, flipCoord, flips,
      relativeCoord, lower, zeroBox]

/-- The three faces through the origin lie on the coordinate walls of the fixed cube. -/
theorem corner_boundary_faces {N : ℕ} (hN : 0 < N) (s : Fin 4) (hs : s ≠ 0) :
    poissonTetrahedronFace (linear hN (cornerCell hN)) (origin hN (cornerCell hN))
      (Finset.univ.erase s) ⊆ frontier (cube : Set V) := by
  revert hs
  refine Fin.cases (fun h => (h rfl).elim) (fun k _ => ?_) s
  intro x hx
  obtain ⟨hc, hw⟩ := (mem_tetrahedronFace_iff_affineWeight _ _ _ _).1 hx
  have hz := hw k.succ (by simp)
  rw [weight_eq, tetrahedralAffineWeight_succ] at hz
  change (FiveTetrahedralCube.linear (some 0)).symm
    (localPoint hN (zeroBox hN) x - FiveTetrahedralCube.origin (some 0)) k = 0 at hz
  rw [FiveTetrahedralCube.corner_pullback, cornerLocal_zeroBox] at hz
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcoord := (mul_eq_zero.1 hz).resolve_left hn
  rw [frontier, cube.isOpen.interior_eq]
  exact ⟨closure_mono (SetLike.coe_subset_coe.2 (cell_le_cube hN (cornerCell hN))) hc,
    fun hi => (mem_axisBox.1 hi k).1.ne' hcoord⟩

private theorem cube_nonempty : (cube : Set V).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ => 1 / 2), mem_axisBox.2 fun _ => by norm_num⟩

/-- On every parity grid, the physical mean-zero continuous affine
pressure has a nonzero mode annihilating all homogeneous quadratic velocities. -/
theorem corner_pressure_annihilator {N : ℕ} (hN : 0 < N) :
    ∃ q : StokesPressure cube, IsTetrahedronTaylorHoodPressure (mesh hN) q ∧ q ≠ 0 ∧
      ∀ u : stokesTetrahedronP2Velocity (mesh hN), stokesPressureForm cube q u = 0 :=
  stokesTetrahedronTaylorHood_cornerPressureAnnihilator_of_boundary_faces (mesh hN)
    cube_nonempty (cornerCell hN) 0 (corner_vertex_incidence hN) (corner_boundary_faces hN)

/-- Even on a fixed parity grid there is no positive enclosed Taylor–Hood
pressure inf–sup constant in the physical velocity dual norm. -/
theorem not_positive_infsup {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) :
    ¬ ∀ q : StokesPressure cube, IsTetrahedronTaylorHoodPressure (mesh hN) q →
      β * ‖q‖ ≤
        ‖(stokesPressureForm cube q).comp (stokesTetrahedronP2Velocity (mesh hN)).subtypeL‖ := by
  obtain ⟨q, hq, hn, hann⟩ := corner_pressure_annihilator hN
  intro h
  have hzero : (stokesPressureForm cube q).comp
      (stokesTetrahedronP2Velocity (mesh hN)).subtypeL = 0 := by
    apply ContinuousLinearMap.ext
    exact hann
  have hq' := h q hq
  rw [hzero, norm_zero] at hq'
  exact (mul_pos hβ (norm_pos_iff.2 hn)).not_ge hq'

/-- Any grid with at least two subdivisions per axis has an interior free quadratic
node and therefore a nonzero physical homogeneous quadratic velocity space. -/
theorem velocity_ne_bot {N : ℕ} (hN : 0 < N) (hbig : 1 < N) :
    stokesTetrahedronP2Velocity (mesh hN) ≠ ⊥ := by
  classical
  let x : V := WithLp.toLp 2 (fun _ => 1 / (N : ℝ))
  have hn : (1 : ℝ) < N := by exact_mod_cast hbig
  have hx : x ∈ (cube : Set V) := by
    apply mem_axisBox.2
    intro k
    change 0 < 1 / (N : ℝ) ∧ 1 / (N : ℝ) < 1
    exact ⟨by positivity, (div_lt_one (by linarith : 0 < (N : ℝ))).2 hn⟩
  have hc := (subset_closure hx : x ∈ closure (cube : Set V))
  rw [closure_cube_eq hN] at hc
  obtain ⟨i, hi⟩ := mem_iUnion.1 hc
  obtain ⟨b, hb⟩ := vertex_of_latticePoint hN i hi (fun _ => 1) (by
    intro k
    change (N : ℝ) * (1 / (N : ℝ)) = ((1 : ℤ) : ℝ)
    rw [Int.cast_one]
    field_simp)
  have hf : x ∈ (mesh hN).freeNodes (p2Node (d := 3)) := by
    constructor
    · exact ⟨⟨i, .inl b⟩, hb⟩
    · intro h
      exact h.2 (cube.isOpen.interior_eq.symm ▸ hx)
  let a : (mesh hN).freeNodes (p2Node (d := 3)) := ⟨x, hf⟩
  let z : ((mesh hN).freeNodes (p2Node (d := 3))) → ℝ := Pi.single a 1
  let u := stokesTetrahedronP2VelocityExpansion (mesh hN) (fun _ => z)
  have hu : u ∈ stokesTetrahedronP2Velocity (mesh hN) := ⟨fun _ => z, rfl⟩
  intro hbot
  rw [hbot, Submodule.mem_bot] at hu
  have he : ((mesh hN).p2FreeExpansion z).val = 0 :=
    congrArg (fun v : StokesVelocity cube => v 0) hu
  have hp : (mesh hN).p2FreeExpansion z = (mesh hN).p2FreeExpansion 0 := by
    rw [map_zero]
    exact Subtype.ext he
  have hz := congrFun ((mesh hN).p2FreeExpansion_injective hp) a
  simp [z] at hz

end
end ElmanSilvesterWathen.Chapter03.ParityTetrahedralCube
