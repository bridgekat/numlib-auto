/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodSpaces

/-!
# Local free-edge control of tetrahedral Taylor–Hood pressures

On each cell, assume the graph of the four vertices and free midpoint
edges is connected. The edge differences control the affine pressure
gradient with a constant depending only on the inverse chart shape
bound. One interior vertex on each tetrahedron implies this hypothesis.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)
local notation "v(" i ", " r ")" => poissonTetrahedronVertex (M.linear i) (M.origin i) r
local notation "K(" i ")" => (M.partition.cell i : Set V)
local notation "b(" i ", " r ")" => stokesTetrahedronPhysicalBarycentric M i r
local notation "Db(" i ", " r ")" => stokesTetrahedronPhysicalBarycentricDerivative M i r
local notation "Dp(" p ", " i ")" => stokesTetrahedronP1Derivative M p i
local notation "𝓔(" i ")" => stokesTetrahedronFreeEdges M i
local notation "C(" p ", " i ", " e ")" => stokesTetrahedronEdgeCoefficient M p i e
local notation "h(" i ")" => stokesTetrahedronChartScale M i
local notation "inv(" i ")" => ‖ContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearEquiv.symm (M.linear i))‖

/-- The free midpoint edges form a simple graph on the four local vertices. -/
def stokesTetrahedronFreeEdgeGraph (i : I) : SimpleGraph (Fin 4) where
  Adj a b := ∃ h : a ≠ b, stokesTetrahedronEdgeOf a b h ∈ 𝓔(i)
  symm := ⟨fun a b ⟨h, hm⟩ => ⟨h.symm, by
    have he : stokesTetrahedronEdgeOf a b h = stokesTetrahedronEdgeOf b a h.symm :=
      Subtype.ext (Finset.pair_comm _ _)
    exact he ▸ hm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- The geometric mesh condition for the local Taylor–Hood estimate.
Every pair of vertices of every tetrahedron is joined by free local edges. -/
def StokesTetrahedronFreeEdgeConnected : Prop :=
  ∀ i, (stokesTetrahedronFreeEdgeGraph M i).Preconnected

/-- An interior vertex connects the four vertices of its tetrahedron by
the actual free midpoint edges. -/
theorem stokesTetrahedronFreeEdgeGraph_preconnected_of_interior_vertex
    (i : I) (h : ∃ a : Fin 4, v(i, a) ∈ (Ω : Set V)) :
    (stokesTetrahedronFreeEdgeGraph M i).Preconnected := by
  intro b c
  obtain ⟨a, ha⟩ := h
  have hreach (r : Fin 4) : (stokesTetrahedronFreeEdgeGraph M i).Reachable a r := by
    by_cases hr : a = r
    · subst r
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨hr, (mem_stokesTetrahedronFreeEdges M).2
        (stokesTetrahedron_midpoint_free_of_interior_vertex M i a r hr ha)⟩
  exact (hreach b).symm.trans (hreach c)

/-- One interior vertex on each cell suffices for the free-edge condition. -/
theorem stokesTetrahedronFreeEdgeConnected_of_interior_vertex
    (h : ∀ i, ∃ a : Fin 4, v(i, a) ∈ (Ω : Set V)) :
    StokesTetrahedronFreeEdgeConnected M :=
  fun i => stokesTetrahedronFreeEdgeGraph_preconnected_of_interior_vertex M i (h i)

/-- The sum of squared pressure differences over the free physical edges
of a cell. Each summand uses the actual symmetric midpoint coefficient. -/
def stokesTetrahedronCellChordEnergy (p : V → ℝ) (i : I) : ℝ :=
  ∑ e ∈ 𝓔(i), Dp(p, i) (C(p, i, e))

local notation "E(" p ", " i ")" => stokesTetrahedronCellChordEnergy M p i

private theorem edge_energy_nonneg (p : V → ℝ) (i : I) (e : Edge 3) :
    0 ≤ Dp(p, i) (C(p, i, e)) := by
  obtain ⟨a, b', hab, he⟩ := Finset.card_eq_two.mp e.card
  rw [stokesTetrahedronP1Derivative_edgeCoefficient M p i e hab he]
  exact sq_nonneg _

/-- The physical cell energy is nonnegative. -/
theorem stokesTetrahedronCellChordEnergy_nonneg (p : V → ℝ) (i : I) :
    0 ≤ E(p, i) := Finset.sum_nonneg fun e _ => edge_energy_nonneg M p i e

/-- Every free edge pressure difference is bounded by the square root
of the sum of all the squared free edge pressure differences on the cell. -/
theorem stokesTetrahedron_abs_edgeDifference_le (p : V → ℝ) (i : I) {e : Edge 3}
    (hm : e ∈ 𝓔(i)) {a b' : Fin 4} (hab : a ≠ b') (he : e.val = {a, b'}) :
    |p (v(i, b')) - p (v(i, a))| ≤ Real.sqrt E(p, i) := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs, Real.sq_sqrt (stokesTetrahedronCellChordEnergy_nonneg M p i),
    ← stokesTetrahedronP1Derivative_edgeCoefficient M p i e hab he]
  exact Finset.single_le_sum (fun e _ => edge_energy_nonneg M p i e) hm

/-- If each edge pressure jump is bounded, the pressure difference along
a walk is bounded by that edge bound times the walk length. -/
theorem stokesPressureDist_le_walk_length_mul {X : Type*} {G : SimpleGraph X}
    (f : X → ℝ) {B : ℝ} (h : ∀ ⦃a b'⦄, G.Adj a b' → dist (f a) (f b') ≤ B)
    {a b' : X} (w : G.Walk a b') : dist (f a) (f b') ≤ (w.length : ℝ) * B := by
  induction w with
  | nil => simp
  | cons e w hw =>
    exact (dist_triangle _ _ _).trans ((add_le_add (h e) hw).trans_eq
      (by simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]; ring))

private theorem vertex_difference_le (p : V → ℝ) (i : I)
    (hc : (stokesTetrahedronFreeEdgeGraph M i).Preconnected) (a r : Fin 4) :
    |p (v(i, r)) - p (v(i, a))| ≤ 3 * Real.sqrt E(p, i) := by
  let B := Real.sqrt E(p, i)
  obtain ⟨w, hw⟩ := (hc r a).exists_isPath
  have hl : w.length ≤ 3 := by
    have ht := hw.length_lt
    simpa only [Fintype.card_fin, Nat.lt_succ_iff] using ht
  have hs {u z : Fin 4} (hu : (stokesTetrahedronFreeEdgeGraph M i).Adj u z) :
      dist (p (v(i, u))) (p (v(i, z))) ≤ B := by
    obtain ⟨hne, hm⟩ := hu
    rw [dist_comm, Real.dist_eq]
    exact stokesTetrahedron_abs_edgeDifference_le M p i hm hne rfl
  rw [← Real.dist_eq]
  exact (stokesPressureDist_le_walk_length_mul (fun q => p (v(i, q))) (fun {_ _} e => hs e) w).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Real.sqrt_nonneg _))

private theorem sum_bary_derivative (i : I) : ∑ r : Fin 4, Db(i, r) = 0 := by
  have h : HasFDerivAt (fun x => ∑ r : Fin 4, b(i, r) x) (∑ r : Fin 4, Db(i, r)) (0 : V) :=
    HasFDerivAt.fun_sum fun r _ => stokesTetrahedronBarycentric_hasFDerivAt M i r 0
  have he : (fun x => ∑ r : Fin 4, b(i, r) x) = fun _x : V => (1 : ℝ) :=
    funext fun _ => sum_bary _
  rw [he] at h
  rw [← h.fderiv]
  simp

/-- The cell derivative is controlled by the four nodal differences
from vertex zero and the norm of the inverse physical chart. -/
theorem stokesTetrahedronP1Derivative_norm_le_vertexDifferences
    (p : V → ℝ) (i : I) {B : ℝ} (hB : ∀ r : Fin 4, |p (v(i, r)) - p (v(i, 0))| ≤ B) :
    ‖Dp(p, i)‖ ≤ 12 * inv(i) * B := by
  have hcent : Dp(p, i) = ∑ r : Fin 4, (p (v(i, r)) - p (v(i, 0))) • Db(i, r) := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_bary_derivative M i,
      smul_zero, sub_zero, stokesTetrahedronP1Derivative]
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [hcent]
  calc
    _ ≤ ∑ r : Fin 4, ‖(p (v(i, r)) - p (v(i, 0))) • Db(i, r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r : Fin 4, B * (3 * inv(i)) := by
      apply Finset.sum_le_sum
      intro r _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hB r) (stokesTetrahedronBarycentricDerivative_norm_le M i r)
        (norm_nonneg _) hB₀
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- On a cell with connected free edges the inverse chart norm and the
free-edge pressure differences bound its physical affine gradient. -/
theorem stokesTetrahedronP1Derivative_norm_le_chordEnergy (p : V → ℝ) (i : I)
    (hc : (stokesTetrahedronFreeEdgeGraph M i).Preconnected) :
    ‖Dp(p, i)‖ ≤ 36 * inv(i) * Real.sqrt E(p, i) :=
  (stokesTetrahedronP1Derivative_norm_le_vertexDifferences M p i
    (vertex_difference_le M p i hc 0)).trans_eq (by ring)

/-- The physical chart-weighted cell pressure gradient is bounded by the
free-edge energy with a constant depending only on shape. -/
theorem stokesTetrahedronP1Derivative_sq_le_chordEnergy (p : V → ℝ) (i : I)
    (hc : (stokesTetrahedronFreeEdgeGraph M i).Preconnected) {σ : ℝ}
    (hshape : h(i) * inv(i) ≤ σ) :
    h(i) ^ 2 * ‖Dp(p, i)‖ ^ 2 ≤ 1296 * σ ^ 2 * E(p, i) := by
  have hh := stokesTetrahedronChartScale_pos M i
  have he := stokesTetrahedronCellChordEnergy_nonneg M p i
  have hbound : h(i) * ‖Dp(p, i)‖ ≤ 36 * σ * Real.sqrt E(p, i) := by
    calc
      _ ≤ h(i) * (36 * inv(i) * Real.sqrt E(p, i)) :=
        mul_le_mul_of_nonneg_left (stokesTetrahedronP1Derivative_norm_le_chordEnergy M p i hc) hh.le
      _ = 36 * (h(i) * inv(i)) * Real.sqrt E(p, i) := by ring
      _ ≤ _ := by gcongr
  calc
    _ = (h(i) * ‖Dp(p, i)‖) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ (36 * σ * Real.sqrt E(p, i)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hh.le (norm_nonneg _)) hbound 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt he]; ring

end
end ElmanSilvesterWathen.Chapter03
