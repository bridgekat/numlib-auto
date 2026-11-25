/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.ExtensionCover
import Numlib.Analysis.Sobolev.RectangularExtensionHigher
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleLipschitzGeometry

/-!
# Second-order Sobolev extension on fitted rectangular meshes

Small coordinate boxes reduce the extension problem to a box, halfbox, quarter box, or a
three-quadrant patch. An open cover of the compact closure and a partition of unity assemble
the bounded patch extensions.
-/

open EuclideanSpace Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

private def centeredBox (z : V) (ε : ℝ) : Opens V :=
  axisBox (fun i ↦ z i - ε) (fun i ↦ z i + ε)

private theorem mem_centeredBox {z x : V} {ε : ℝ} :
    x ∈ centeredBox z ε ↔ ∀ i : Fin 2, |x i - z i| < ε := by
  rw [centeredBox, mem_axisBox]
  apply forall_congr'
  intro i
  rw [abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;>
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

private theorem mem_centeredBox_self (z : V) {ε : ℝ} (hε : 0 < ε) : z ∈ centeredBox z ε := by
  exact mem_centeredBox.2 fun i ↦ by simpa using hε

private theorem centeredBox_third_subset_ball (z : V) (r : ℝ) :
    (centeredBox z (r / 3) : Set V) ⊆ Metric.ball z r := by
  intro x hx
  have hxcoord := mem_centeredBox.1 hx
  have hdecomp : x - z = single (0 : Fin 2) (x 0 - z 0) + single (1 : Fin 2) (x 1 - z 1) := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply, PiLp.sub_apply]
  rw [Metric.mem_ball, dist_eq_norm]
  calc
    ‖x - z‖ = ‖single (0 : Fin 2) (x 0 - z 0) + single (1 : Fin 2) (x 1 - z 1)‖ :=
      congrArg norm hdecomp
    _ ≤ ‖single (0 : Fin 2) (x 0 - z 0)‖ + ‖single (1 : Fin 2) (x 1 - z 1)‖ :=
      norm_add_le _ _
    _ = |x 0 - z 0| + |x 1 - z 1| := by simp [Real.norm_eq_abs]
    _ < r := by linarith only [hxcoord 0, hxcoord 1, abs_nonneg (x 0 - z 0)]

private theorem clippedBox_extension {D : Opens V} (z : V) (ε : ℝ) (hε : 0 < ε)
    (J : Finset (Fin 2)) (s : Fin 2 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hD : ∀ x : V, x ∈ D ↔ x ∈ centeredBox z ε ∧ ∀ i ∈ J, 0 < s i * (x i - z i)) :
    IsSobolevExtensionDomainOfOrder 2 2 2 D := by
  let a (i : Fin 2) := if i ∈ J ∧ s i = 1 then z i else z i - ε
  let b (i : Fin 2) := if i ∈ J ∧ s i = -1 then z i else z i + ε
  have hnegative : (-1 : ℝ) ≠ 1 := by norm_num
  have hpositive : (1 : ℝ) ≠ -1 := hnegative.symm
  have hnonempty (i : Fin 2) : a i < b i := by
    rcases hs i with h | h <;> by_cases hi : i ∈ J <;>
      simp [a, b, h, hi, hnegative, hpositive] <;> linarith only [hε]
  have hcoord (x : V) (i : Fin 2) :
      (a i < x i ∧ x i < b i) ↔
        (z i - ε < x i ∧ x i < z i + ε) ∧ (i ∈ J → 0 < s i * (x i - z i)) := by
    by_cases hi : i ∈ J
    · rcases hs i with h | h
      · simp only [a, b, h, hi, true_and, ite_true, hpositive, ite_false,
          one_mul, sub_pos, forall_const]
        constructor
        · rintro ⟨hl, hu⟩
          exact ⟨⟨by linarith only [hl, hε], hu⟩, hl⟩
        · rintro ⟨⟨_, hu⟩, hl⟩
          exact ⟨hl, hu⟩
      · simp only [a, b, h, hi, true_and, hnegative, ite_false, ite_true,
          neg_one_mul, neg_pos, sub_neg, forall_const]
        constructor
        · rintro ⟨hl, hu⟩
          exact ⟨⟨hl, by linarith only [hu, hε]⟩, hu⟩
        · rintro ⟨⟨hl, _⟩, hu⟩
          exact ⟨hl, hu⟩
    · simp [a, b, hi]
  have hbox : D = axisBox a b := by
    ext x
    change x ∈ D ↔ x ∈ axisBox a b
    constructor
    · intro hx
      obtain ⟨hbox, hJ⟩ := (hD x).1 hx
      exact mem_axisBox.2 fun i ↦ (hcoord x i).2 ⟨mem_axisBox.1 hbox i, hJ i⟩
    · intro hx
      have hi (i : Fin 2) := (hcoord x i).1 (mem_axisBox.1 hx i)
      exact (hD x).2 ⟨mem_axisBox.2 fun i ↦ (hi i).1, fun i ↦ (hi i).2⟩
  rw [hbox]
  exact SobolevEuclidean.isSobolevExtensionDomainOfOrder_axisBoxH2 a b hnonempty

private theorem exists_boundary_extension_patch {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I)
    (hfit : interior (⋃ i, closure ((M.cells i).cell : Set V)) = (Ω : Set V))
    (hno : PoissonRectangleNoPinchedVertices M) {z : V} (hz : z ∈ frontier (Ω : Set V)) :
    ∃ U : Opens V, z ∈ U ∧ IsSobolevExtensionDomainOfOrder 2 2 2 (Ω ⊓ U) := by
  obtain ⟨r, hr, C, hC⟩ := poissonRectangle_exists_boundary_cone M hfit hno hz
  let ε := r / 3
  have hε : 0 < ε := by positivity
  let U := centeredBox z ε
  have hmodel (x : V) : x ∈ Ω ⊓ U ↔ x ∈ U ∧ 0 < C.height z x := by
    change (x ∈ Ω ∧ x ∈ U) ↔ _
    rw [and_comm]
    exact and_congr_right fun hx ↦ hC x (centeredBox_third_subset_ball z r hx)
  refine ⟨U, mem_centeredBox_self z hε, ?_⟩
  cases C with
  | halfPlane i s hs =>
    refine clippedBox_extension z ε hε {i} (fun _ ↦ s) (fun _ ↦ hs) ?_
    intro x
    simpa only [RectangleBoundaryCone.height, Finset.mem_singleton, forall_eq] using hmodel x
  | quadrant s hs =>
    refine clippedBox_extension z ε hε Finset.univ s hs ?_
    intro x
    simpa only [RectangleBoundaryCone.height, lt_min_iff, Finset.mem_univ, forall_true_left,
      Fin.forall_fin_two] using hmodel x
  | reentrant s hs =>
    refine SobolevEuclidean.isSobolevExtensionDomainOfOrder_reentrantAxisBoxH2 z
      (fun _ ↦ ε) s (fun _ ↦ hε) (fun i ↦ ?_) ?_
    · rcases hs i with h | h <;> simp [h]
    · intro x
      simpa only [RectangleBoundaryCone.height, lt_max_iff, U, mem_centeredBox] using hmodel x

private theorem exists_interior_extension_patch {Ω : Opens V} {z : V} (hz : z ∈ Ω) :
    ∃ U : Opens V, z ∈ U ∧ IsSobolevExtensionDomainOfOrder 2 2 2 (Ω ⊓ U) := by
  obtain ⟨r, hr, hΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen z hz
  let U := centeredBox z (r / 3)
  have hsub : U ≤ Ω := (centeredBox_third_subset_ball z r).trans hΩ
  refine ⟨U, mem_centeredBox_self z (by positivity), ?_⟩
  rw [inf_eq_right.mpr hsub]
  exact SobolevEuclidean.isSobolevExtensionDomainOfOrder_axisBoxH2 _ _
    (fun _ ↦ by linarith only [hr])

/-- The fitted, finite rectangular domains in Section 1.5 of [elman2014finite] admit a bounded
linear $H^2$ extension when their face-to-face mesh has no pinched vertices. The patch extensions
agree almost everywhere on the actual domain and are assembled by a finite partition of unity. -/
theorem poissonRectangleFittedSobolevExtension {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I)
    (hfit : interior (⋃ i, closure ((M.cells i).cell : Set V)) = (Ω : Set V))
    (hno : PoissonRectangleNoPinchedVertices M) :
    IsSobolevExtensionDomainOfOrder 2 2 2 Ω := by
  classical
  have hcompact : IsCompact (closure (Ω : Set V)) :=
    M.triangulation.boundaryData.isBounded.isCompact_closure
  have hlocal (z : ↥(closure (Ω : Set V))) :
      ∃ U : Opens V, z.val ∈ U ∧ IsSobolevExtensionDomainOfOrder 2 2 2 (Ω ⊓ U) := by
    by_cases hz : z.val ∈ Ω
    · exact exists_interior_extension_patch hz
    · apply exists_boundary_extension_patch M hfit hno
      rw [Ω.isOpen.frontier_eq]
      exact ⟨z.property, hz⟩
  choose U hU hExt using hlocal
  have hcover : closure (Ω : Set V) ⊆ ⋃ z, (U z : Set V) :=
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hU ⟨z, hz⟩⟩
  obtain ⟨F, hF⟩ := hcompact.elim_finite_subcover _ (fun z ↦ (U z).isOpen) hcover
  refine IsSobolevExtensionDomainOfOrder.of_finiteCover
    (U := fun z : ↥F ↦ U z.val) hcompact ?_ (fun z ↦ hExt z.val)
  intro x hx
  obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (hF hx)
  exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzx⟩

end
end ElmanSilvesterWathen.Chapter01
