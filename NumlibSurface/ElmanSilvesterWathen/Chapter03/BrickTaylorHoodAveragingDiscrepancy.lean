/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Chebyshev
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodAveragingTensorGeometry

/-! # Uniform control of the actual nodal mean discrepancies on brick patches -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

namespace StokesBrickTaylorHoodTensorGrid

variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}
  (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)

local notation "J" => StokesBrickFineTensorIndex nx ny nz
local notation "U₀" => stokesZeroBoundaryVelocity Ω
local notation "C[" i "]" => G.cartesianCell i (e := G.cells i) rfl
local notation "jcoord[" i "]" => stokesBrickFineTensorCoord i
local notation "mean[" i "," u "," k "]" =>
  stokesBrickGlobalCellMeanL M (G.cells i) ((Subtype.val u) k)
local notation "dSq[" i "," u "," k "," a "]" =>
  (‖weakDeriv (stokesBrickCellRestrictL M (G.cells i) ((Subtype.val u) k))
    (MultiIndexLE.single a)‖ ^ 2)

/-- The normal and tangential derivative energies of one component on a fine brick. -/
def averagingCellEnergy (i : J) (u : U₀) (k : Fin 3) : ℝ :=
  ∑ a : Fin 3, dSq[i, u, k, a]

/-- Energy on the physical tensor averaging patch. -/
def averagingPatchEnergy (i : J) (u : U₀) (k : Fin 3) : ℝ :=
  ∑ j ∈ stokesBrickAveragingPatch i, G.averagingCellEnergy j u k

private theorem dSq_le_cellEnergy (i : J) (u : U₀) (k a : Fin 3) :
    dSq[i, u, k, a] ≤ G.averagingCellEnergy i u k :=
  Finset.single_le_sum (f := fun l => dSq[i, u, k, l]) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ a)

private theorem cellEnergy_nonneg (i : J) (u : U₀) (k : Fin 3) :
    0 ≤ G.averagingCellEnergy i u k := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem cellEnergy_le_patchEnergy {i j : J} (hj : stokesBrickAveragingNear i j)
    (u : U₀) (k : Fin 3) : G.averagingCellEnergy j u k ≤ G.averagingPatchEnergy i u k :=
  Finset.single_le_sum (fun l _ => G.cellEnergy_nonneg l u k)
    ((mem_stokesBrickAveragingPatch i j).2 hj)

private theorem hsq_le_traceArea (h : ℝ) (hh : 0 < h) (i : J) (a : Fin 3)
    (hw : ∀ k, h ≤ G.width i k) : h ^ 2 ≤ C[i].traceArea a := by
  have hc : (Finset.univ.erase a).card = 2 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
  calc
    _ = ∏ _k ∈ Finset.univ.erase a, h := by rw [Finset.prod_const, hc]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hh.le) (fun k _ => hw k)

private theorem mean_bound_of_mul_area {h A d b : ℝ} (hh : 0 < h) (ha : h ^ 2 ≤ A)
    (hb : (A * d) ^ 2 ≤ A * (h * b)) : h * d ^ 2 ≤ b := by
  apply (mul_le_mul_iff_of_pos_left hh).1
  have hA : 0 < A := (sq_pos_of_pos hh).trans_le ha
  calc
    _ = h ^ 2 * d ^ 2 := by ring
    _ ≤ A * d ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    _ ≤ _ := (mul_le_mul_iff_of_pos_left hA).1 (by
      calc
        _ = (A * d) ^ 2 := by ring
        _ ≤ _ := hb)

/-- The adjacent-cell mean jump has the correct physical scaling under
the common lower width and the normal width upper bound. -/
theorem averagingMean_step {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h)
    {i j : J} (a : Fin 3) (hn : jcoord[j] a = jcoord[i] a + 1)
    (ht : ∀ l ≠ a, jcoord[j] l = jcoord[i] l) (u : U₀) (k : Fin 3) :
    h * (mean[i, u, k] - mean[j, u, k]) ^ 2 ≤
      2 * ρ * (G.averagingCellEnergy i u k + G.averagingCellEnergy j u k) := by
  let A := C[i].traceArea a
  have harea : C[j].traceArea a = A := Finset.prod_congr rfl fun l hl =>
    ((G.tangent_eq (ht l (Finset.mem_erase.mp hl).1)).2).symm
  have hrow := C[i].cellMean_jump_sq_mul_area_le C[j] a (G.normal_eq hn)
    (fun l hl => (G.tangent_eq (ht l hl)).1) (fun l hl => (G.tangent_eq (ht l hl)).2) u k
  rw [← C[i].width_mul_traceArea a, ← C[j].width_mul_traceArea a, harea] at hrow
  apply mean_bound_of_mul_area hh (G.hsq_le_traceArea h hh i a (fun l => (hs i l).1))
  refine hrow.trans ?_
  have hweight (l : J) :
      (C[l].width a * A) * dSq[l, u, k, a] ≤ (ρ * h * A) * G.averagingCellEnergy l u k :=
    mul_le_mul (mul_le_mul_of_nonneg_right (hs l a).2 (C[i].traceArea_pos a).le)
      (G.dSq_le_cellEnergy l u k a) (sq_nonneg _)
      (mul_nonneg (mul_nonneg hρ.le hh.le) (C[i].traceArea_pos a).le)
  exact (mul_le_mul_of_nonneg_left (add_le_add (hweight i) (hweight j)) (by norm_num)).trans_eq
    (by ring)

/-- At an essential physical node its incident cell mean is bounded using
the homogeneous exterior-face anchor. -/
theorem averagingMean_boundary {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h)
    (i : J) {x : V} (hx : x ∈ closure (M.partition.cell (G.cells i) : Set V))
    (hxΩ : x ∈ frontier (Ω : Set V)) (u : U₀) (k : Fin 3) :
    h * mean[i, u, k] ^ 2 ≤ ρ * G.averagingCellEnergy i u k := by
  obtain ⟨a, s, hb⟩ := G.exists_exterior_face_of_mem_frontier i hx hxΩ
  let A := C[i].traceArea a
  have hrow := C[i].cellMean_sq_mul_area_le_of_frontier a s hb u k
  rw [← C[i].width_mul_traceArea a] at hrow
  apply mean_bound_of_mul_area hh (G.hsq_le_traceArea h hh i a (fun l => (hs i l).1))
  refine hrow.trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (hs i a).2 (C[i].traceArea_pos a).le)
    (G.dSq_le_cellEnergy i u k a) (sq_nonneg _)
    (mul_nonneg (mul_nonneg hρ.le hh.le) (C[i].traceArea_pos a).le)).trans_eq (by ring)

set_option maxHeartbeats 2100000 in
-- Any axial step in the patch is either stationary or crosses one physical side.
private theorem step_le_patch {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h)
    {i p q : J} (hp : stokesBrickAveragingNear i p) (hq : stokesBrickAveragingNear i q)
    (a : Fin 3) (hne : stokesBrickAveragingNear p q)
    (ht : ∀ l ≠ a, jcoord[q] l = jcoord[p] l) (u : U₀) (k : Fin 3) :
    h * (mean[p, u, k] - mean[q, u, k]) ^ 2 ≤ 4 * ρ * G.averagingPatchEnergy i u k := by
  have hE := G.cellEnergy_le_patchEnergy hp u k
  have hF := G.cellEnergy_le_patchEnergy hq u k
  have hpatch : 0 ≤ G.averagingPatchEnergy i u k := (G.cellEnergy_nonneg p u k).trans hE
  have ht' := hne a
  by_cases he : jcoord[q] a = jcoord[p] a
  · have hAll (l : Fin 3) : jcoord[q] l = jcoord[p] l := by
      by_cases hl : l = a
      · subst l
        exact he
      · exact ht l hl
    have heq : q = p := Prod.ext (Fin.ext (hAll 0))
      (Prod.ext (Fin.ext (hAll 1)) (Fin.ext (hAll 2)))
    subst q
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    positivity
  · have hb : 2 * ρ * (G.averagingCellEnergy p u k + G.averagingCellEnergy q u k) ≤
        4 * ρ * G.averagingPatchEnergy i u k := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hE hF) (by positivity : 0 ≤ 2 * ρ)
      nlinarith only [h]
    by_cases hdir : jcoord[q] a = jcoord[p] a + 1
    · exact (G.averagingMean_step hh hρ hs a hdir ht u k).trans hb
    · have hrev : jcoord[p] a = jcoord[q] a + 1 := by omega
      have hr := G.averagingMean_step hh hρ hs a hrev (fun l hl => (ht l hl).symm) u k
      calc
        _ = h * (mean[q, u, k] - mean[p, u, k]) ^ 2 := by ring
        _ ≤ _ := hr.trans (by
          rw [add_comm (G.averagingCellEnergy q u k) (G.averagingCellEnergy p u k)]
          exact hb)

set_option maxHeartbeats 3100000 in
-- Follow the three coordinate directions inside the one-step tensor patch.
/-- Any two means in local nodal incidence differ by a uniformly scaled
patch-energy bound, using a path of at most three physical faces. -/
theorem averagingMean_jump_of_near {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h)
    {i j : J} (hij : stokesBrickAveragingNear i j) (u : U₀) (k : Fin 3) :
    h * (mean[i, u, k] - mean[j, u, k]) ^ 2 ≤ 36 * ρ * G.averagingPatchEnergy i u k := by
  let p : J := (j.1, i.2.1, i.2.2)
  let q : J := (j.1, j.2.1, i.2.2)
  have hip : stokesBrickAveragingNear i p := by
    intro a
    fin_cases a
    · exact hij 0
    · exact stokesBrickAveragingNear_refl i 1
    · exact stokesBrickAveragingNear_refl i 2
  have hiq : stokesBrickAveragingNear i q := by
    intro a
    fin_cases a
    · exact hij 0
    · exact hij 1
    · exact stokesBrickAveragingNear_refl i 2
  have hpq : stokesBrickAveragingNear p q := by
    intro a
    fin_cases a
    · exact stokesBrickAveragingNear_refl p 0
    · exact hij 1
    · exact stokesBrickAveragingNear_refl p 2
  have hqj : stokesBrickAveragingNear q j := by
    intro a
    fin_cases a
    · exact stokesBrickAveragingNear_refl j 0
    · exact stokesBrickAveragingNear_refl j 1
    · exact hij 2
  have h₀ := G.step_le_patch hh hρ hs (stokesBrickAveragingNear_refl i) hip 0 hip
    (fun l hl => by fin_cases l <;> simp_all [p, stokesBrickFineTensorCoord]) u k
  have h₁ := G.step_le_patch hh hρ hs hip hiq 1 hpq
    (fun l hl => by fin_cases l <;> simp_all [p, q, stokesBrickFineTensorCoord]) u k
  have h₂ := G.step_le_patch hh hρ hs hiq hij 2 hqj
    (fun l hl => by fin_cases l <;> simp_all [q, stokesBrickFineTensorCoord]) u k
  let a := mean[i, u, k] - mean[p, u, k]
  let b := mean[p, u, k] - mean[q, u, k]
  let c := mean[q, u, k] - mean[j, u, k]
  have hsum : (mean[i, u, k] - mean[j, u, k]) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [show mean[i, u, k] - mean[j, u, k] = a + b + c by dsimp [a, b, c]; ring]
    nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  change h * a ^ 2 ≤ _ at h₀
  change h * b ^ 2 ≤ _ at h₁
  change h * c ^ 2 ≤ _ at h₂
  exact (mul_le_mul_of_nonneg_left hsum hh.le).trans
    (by nlinarith only [h₀, h₁, h₂])

local notation "E₂" => M.nodalAssembly poissonQ2BrickFamily

set_option maxHeartbeats 2300000 in
-- A free node shares its actual position with the chosen incident averaging cell.
/-- Each actual nodal coefficient, including the zero value at a boundary node,
differs from the brick mean by a scaled patch-energy bound. -/
theorem averagingCoefficient_discrepancy_sq_le {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h)
    (i : J) (u : U₀) (k : Fin 3) (b : Fin 3 → Fin 3) :
    h * (stokesBrickQ2AveragingCoefficient M (G.cells i) (u.val k) b -
      mean[i, u, k]) ^ 2 ≤
      36 * ρ * G.averagingPatchEnergy i u k := by
  let x := (E₂).node (G.cells i) b
  have hcell : x ∈ closure (M.partition.cell (G.cells i) : Set V) := (E₂).node_mem _ _
  by_cases hb : x ∈ frontier (Ω : Set V)
  · rw [stokesBrickQ2AveragingCoefficient_boundary M _ _ _ hb, zero_sub, neg_sq]
    refine (G.averagingMean_boundary hh hρ hs i hcell hb u k).trans ?_
    have he := G.cellEnergy_le_patchEnergy (stokesBrickAveragingNear_refl i) u k
    have hp := (G.cellEnergy_nonneg i u k).trans he
    exact (mul_le_mul_of_nonneg_left he hρ.le).trans (by nlinarith only [mul_nonneg hρ.le hp])
  · let z : (E₂).freeNodes := ⟨x, ⟨⟨⟨G.cells i, b⟩, rfl⟩, hb⟩⟩
    let j := G.cells.symm (stokesBrickQ2NodeIncidence M z).1
    have hj : G.cells j = (stokesBrickQ2NodeIncidence M z).1 := G.cells.apply_symm_apply _
    have hnode : x ∈ closure (M.partition.cell (G.cells j) : Set V) := by
      rw [hj]
      have he := stokesBrickQ2NodeIncidence_node M z
      change (E₂).node (stokesBrickQ2NodeIncidence M z).1
        (stokesBrickQ2NodeIncidence M z).2 = x at he
      rw [← he]
      exact (E₂).node_mem _ _
    have hne := G.averagingNear_of_mem_closures hcell hnode
    rw [stokesBrickQ2AveragingCoefficient_free M _ _ _ z.property]
    change h * (stokesBrickGlobalCellMeanL M (stokesBrickQ2NodeIncidence M z).1 (u.val k) -
      mean[i, u, k]) ^ 2 ≤ _
    rw [← hj]
    have he := G.averagingMean_jump_of_near hh hρ hs hne u k
    calc
      _ = h * (mean[i, u, k] - mean[j, u, k]) ^ 2 := by ring
      _ ≤ _ := he

set_option maxHeartbeats 2100000 in
-- There are exactly twenty-seven scalar Q₂ slots in one fine brick.
/-- The actual discrepancy in the local gradient and residual estimates is
controlled by the physical patch energy. Its constant is independent of the
number of fine cells. -/
theorem averagingDiscrepancy_sq_le {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h)
    (i : J) (u : U₀) (k : Fin 3) :
    h * stokesBrickQ2AveragingDiscrepancy (M := M) (G.cells i) ((Subtype.val u) k) ^ 2 ≤
      26244 * ρ * G.averagingPatchEnergy i u k := by
  let d (b : Fin 3 → Fin 3) :=
    stokesBrickQ2AveragingCoefficient M (G.cells i) ((Subtype.val u) k) b - mean[i, u, k]
  have hc : ((Finset.univ : Finset (Fin 3 → Fin 3)).card : ℝ) = 27 := by
    norm_num [Fintype.card_fun]
  have he : (∑ b, |d b|) ^ 2 ≤ 27 * ∑ b, d b ^ 2 := by
    simpa only [hc, sq_abs] using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun b => |d b|))
  change h * (∑ b, |d b|) ^ 2 ≤ _
  calc
    _ ≤ h * (27 * ∑ b, d b ^ 2) := mul_le_mul_of_nonneg_left he hh.le
    _ = 27 * ∑ b, h * d b ^ 2 := by rw [← Finset.mul_sum]; ring
    _ ≤ 27 * ∑ _b : Fin 3 → Fin 3, 36 * ρ * G.averagingPatchEnergy i u k :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun b _ => G.averagingCoefficient_discrepancy_sq_le hh hρ hs i u k b)
        (by norm_num)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
      ring

/-- The physical patch energies sum with at most twenty-sevenfold overlap. -/
theorem averagingPatchEnergy_sum_le (u : U₀) (k : Fin 3) :
    (∑ i : J, G.averagingPatchEnergy i u k) ≤ 27 * ∑ i : J, G.averagingCellEnergy i u k := by
  classical
  have he : (∑ i : J, G.averagingPatchEnergy i u k) =
      ∑ j : J, ((stokesBrickAveragingPatch j).card : ℝ) * G.averagingCellEnergy j u k := by
    simp only [averagingPatchEnergy, stokesBrickAveragingPatch, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : (∑ i : J, if stokesBrickAveragingNear i j then G.averagingCellEnergy j u k else 0) =
        ∑ i ∈ stokesBrickAveragingPatch j, G.averagingCellEnergy j u k := by
      simp only [stokesBrickAveragingPatch, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hn : stokesBrickAveragingNear i j ↔ stokesBrickAveragingNear j i :=
        ⟨stokesBrickAveragingNear_symm, stokesBrickAveragingNear_symm⟩
      simp only [hn]
    simpa only [Finset.sum_const, nsmul_eq_mul, stokesBrickAveragingPatch] using heq
  rw [he, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast stokesBrickAveragingPatch_card_le i) (G.cellEnergy_nonneg i u k)

end StokesBrickTaylorHoodTensorGrid
end
end ElmanSilvesterWathen.Chapter03
