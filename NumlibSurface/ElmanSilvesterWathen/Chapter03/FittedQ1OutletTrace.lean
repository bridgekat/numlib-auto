/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleH2Continuity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleSquareTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularVelocityApproximation

/-!
# Physical essential traces of square outlet Q₁ nodal lifts

Every point of the three essential sides, including the outlet corners,
lies on a whole essential mesh side. The trace of the velocity lift
depends on the values at the endpoints of those sides.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "B" => squareStokesBoundaryData
local notation "T" => squareStokesTraceFamily
local notation "Γ" => poiseuilleOutletᶜ
local notation "U" => StokesVelocity S
local notation "H" => SobolevEuclidean 2 1 2 S
local notation "μS" => volume.restrict (S : Set V)

private theorem squareOutlet_measurable : MeasurableSet poiseuilleOutlet :=
  (measurableSet_eq_fun (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
    measurable_const).inter ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
      measurableSet_Ioo)

private theorem squareOutlet_mem_essential {x : V} (hx : x ∈ frontier (S : Set V))
    (he : x ∈ Γ) : x ∈ poiseuilleEssential := by
  rw [squareStokesDomain.isOpen.frontier_eq] at hx
  have hbox := (mem_closure_squareDomain_iff x).mp hx.1
  by_cases hl : x 0 = -1
  · exact Or.inl ⟨hl, hbox.2⟩
  by_cases hb : x 1 = -1
  · exact Or.inr ⟨hbox.1, Or.inl hb⟩
  by_cases ht : x 1 = 1
  · exact Or.inr ⟨hbox.1, Or.inr ht⟩
  have hy : x 1 ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hbox.2.1 (Ne.symm hb), lt_of_le_of_ne hbox.2.2 ht⟩
  have hr : x 0 = 1 := by
    by_contra hn
    exact hx.2 ⟨⟨lt_of_le_of_ne hbox.1.1 (Ne.symm hl), lt_of_le_of_ne hbox.1.2 hn⟩, hy⟩
  exact False.elim (he ⟨hr, hy⟩)

private theorem squareOutlet_essential_ae :
    ∀ᵐ x ∂(B).σ.restrict Γ, x ∈ poiseuilleEssential := by
  filter_upwards [ae_restrict_of_ae (B).ae_mem_frontier,
    ae_restrict_mem squareOutlet_measurable.compl] with x hx he
  exact squareOutlet_mem_essential hx he

/-- Both coordinate intervals of each fitted cell lie inside the square. -/
theorem squareOutlet_cellBounds {I : Type*} (M : PoissonRectangleQ1Mesh S I) (i : I)
    (k : Fin 2) :
    -1 ≤ (M.cells i).coordLower k ∧ (M.cells i).coordUpper k ≤ 1 := by
  let C := M.cells i
  let l : V := WithLp.toLp 2 C.coordLower
  let r : V := WithLp.toLp 2 C.coordUpper
  have hl : l ∈ closure (C.cell : Set V) := (C.mem_closure_cell_iff_coords l).2
    (fun j => ⟨le_rfl, (C.coordLower_lt_upper j).le⟩)
  have hr : r ∈ closure (C.cell : Set V) := (C.mem_closure_cell_iff_coords r).2
    (fun j => ⟨(C.coordLower_lt_upper j).le, le_rfl⟩)
  have hL := (mem_closure_squareDomain_iff l).1 (closure_mono (M.cell_le i) hl)
  have hR := (mem_closure_squareDomain_iff r).1 (closure_mono (M.cell_le i) hr)
  fin_cases k
  · exact ⟨hL.1.1, hR.1.2⟩
  · exact ⟨hL.2.1, hR.2.2⟩

local notation "normalCoord" => (![1, 0, 1, 0] : Fin 4 → Fin 2)

private theorem side_coord {C : PoissonRectangle} (e : Fin 4) {x : V} (hx : x ∈ C.edge e) :
    x (normalCoord e) = if 0 < poissonRectangleSideNormalSign e
      then C.coordUpper (normalCoord e) else C.coordLower (normalCoord e) := by
  have h := poissonRectangle_side_endpoints_normal_coord C e
  rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  rw [AffineMap.lineMap_apply_module']
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, h.1, h.2,
    sub_self, mul_zero, zero_add]

/-- Any point on the three essential walls lies on a whole essential side
of a mesh cell. In particular, both endpoints of that side are prescribed. -/
theorem squareQ1Outlet_essential_cover {I : Type*} (M : PoissonRectangleQ1Mesh S I) :
    ∀ x ∈ poiseuilleEssential, ∃ i e, x ∈ (M.cells i).edge e ∧
      (M.cells i).edge e ⊆ poiseuilleEssential := by
  intro x hx
  have hbox : x ∈ closure (S : Set V) := by
    apply (mem_closure_squareDomain_iff x).2
    rcases hx with ⟨hl, hy⟩ | ⟨hx, hb | ht⟩
    · exact ⟨by rw [hl]; norm_num, hy⟩
    · exact ⟨hx, by rw [hb]; norm_num⟩
    · exact ⟨hx, by rw [ht]; norm_num⟩
  obtain ⟨t, ht⟩ := mem_iUnion.mp (M.triangulation.closure_eq_iUnion_closedK ▸ hbox)
  let i := M.owner t
  let C := M.cells i
  have hc : x ∈ closure (C.cell : Set V) := M.triangle_in_cell t ht
  have hbox' {z : V} {e : Fin 4} (hz : z ∈ C.edge e) :=
    (mem_closure_squareDomain_iff z).1 (closure_mono (M.cell_le i)
      (C.edge_subset_closure_cell e hz))
  rcases hx with ⟨hl, _⟩ | ⟨_, hb | ht⟩
  · have hleft := (C.coords_of_mem_closure 0 hc).1
    rw [hl] at hleft
    have he : C.coordLower 0 = -1 := le_antisymm hleft (squareOutlet_cellBounds M i 0).1
    refine ⟨i, 3, poissonRectangle_mem_side_of_normal_eq C 3 hc ?_, fun z hz => ?_⟩
    · norm_num [poissonRectangleSideNormalSign]
      exact hl.trans he.symm
    · have hz' := side_coord 3 hz
      norm_num [poissonRectangleSideNormalSign] at hz'
      exact Or.inl ⟨hz'.trans he, (hbox' hz).2⟩
  · have hbottom := (C.coords_of_mem_closure 1 hc).1
    rw [hb] at hbottom
    have he : C.coordLower 1 = -1 := le_antisymm hbottom (squareOutlet_cellBounds M i 1).1
    refine ⟨i, 0, poissonRectangle_mem_side_of_normal_eq C 0 hc ?_, fun z hz => ?_⟩
    · norm_num [poissonRectangleSideNormalSign]
      exact hb.trans he.symm
    · have hz' := side_coord 0 hz
      norm_num [poissonRectangleSideNormalSign] at hz'
      exact Or.inr ⟨(hbox' hz).1, Or.inl (hz'.trans he)⟩
  · have htop := (C.coords_of_mem_closure 1 hc).2
    rw [ht] at htop
    have he : C.coordUpper 1 = 1 := le_antisymm (squareOutlet_cellBounds M i 1).2 htop
    refine ⟨i, 2, poissonRectangle_mem_side_of_normal_eq C 2 hc ?_, fun z hz => ?_⟩
    · norm_num [poissonRectangleSideNormalSign]
      exact ht.trans he.symm
    · have hz' := side_coord 2 hz
      norm_num [poissonRectangleSideNormalSign] at hz'
      exact Or.inr ⟨(hbox' hz).1, Or.inr (hz'.trans he)⟩

private theorem scalarTrace_of_rep {u : H} {f : V → ℝ}
    (hu : fn u =ᵐ[μS] f) (hf : ContinuousOn f (closure (S : Set V))) :
    (poissonBoundaryTrace T Γ u : V → ℝ) =ᵐ[(B).σ.restrict Γ] f :=
  (poissonBoundaryTrace_ae_eq T Γ u).trans (ae_restrict_of_ae
    ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top u f hu hf))

/-- If two extensions give the same prescribed wall values,
their componentwise nodal velocity lifts have the same physical essential
trace. The extensions can differ throughout the interior. -/
theorem squareQ1Outlet_nodalTrace_congr {I : Type*} (M : PoissonRectangleQ1Mesh S I)
    {f g : Fin 2 → V → ℝ} (hag : ∀ a, EqOn (f a) (g a) poiseuilleEssential) :
    stokesBoundaryTrace S T Γ (stokesRectangleQ1VelocityInterpolant M f) =
      stokesBoundaryTrace S T Γ (stokesRectangleQ1VelocityInterpolant M g) := by
  apply PiLp.ext
  intro a
  simp only [stokesBoundaryTrace_apply]
  change poissonBoundaryTrace T Γ (M.q1Interp (f a)) =
    poissonBoundaryTrace T Γ (M.q1Interp (g a))
  have heq : M.glued (f a) =ᵐ[(B).σ.restrict Γ] M.glued (g a) := by
    filter_upwards [squareOutlet_essential_ae] with x hx
    obtain ⟨i, e, he, hside⟩ := squareQ1Outlet_essential_cover M x hx
    have hc := (M.cells i).edge_subset_closure_cell e he
    rw [M.glued_on_cell (f a) i hc, M.glued_on_cell (g a) i hc]
    apply PoissonRectangle.interpolate_eqOn_shared_edge rfl rfl
    · exact hag a (hside (left_mem_segment ℝ _ _))
    · exact hag a (hside (right_mem_segment ℝ _ _))
    · exact he
  exact Lp.ext ((scalarTrace_of_rep (M.fn_q1Interp _) (M.continuousOn_glued _)).trans
    (heq.trans (scalarTrace_of_rep (M.fn_q1Interp _) (M.continuousOn_glued _)).symm))

/-- An arclength trace has at most one continuous representative on the
closed essential walls. This includes the endpoint values used by the
nodal interpolation. -/
theorem squareQ1Outlet_eqOn_essential_of_ae_eq {f g : V → ℝ}
    (hf : ContinuousOn f (closure (S : Set V))) (hg : ContinuousOn g (closure (S : Set V)))
    (hfg : f =ᵐ[(B).σ.restrict Γ] g) : EqOn f g poiseuilleEssential := by
  let J : Set ℝ := Ioo (-1) 1
  let K : Set ℝ := Icc (-1) 1
  let μ : Measure ℝ := volume.restrict J
  let l (t : ℝ) := planeVector (-1) t
  let r (t : ℝ) := planeVector 1 t
  let b (t : ℝ) := planeVector t (-1)
  let s (t : ℝ) := planeVector t 1
  have hJK : J ⊆ K := Ioo_subset_Icc_self
  have hK : K = closure J := (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)).symm
  have hσ : (B).σ = μ.map l + μ.map r + μ.map b + μ.map s := rfl
  have addRight (α β : Measure V) : α ≤ α + β := Measure.le_iff.2 fun E _ => by
    rw [Measure.add_apply α β E]
    exact le_add_of_nonneg_right bot_le
  have addLeft (α β : Measure V) : β ≤ α + β := by
    rw [add_comm]
    exact addRight β α
  have hside (e : ℝ → V) (he : Continuous e) (hΓ : MapsTo e J Γ)
      (hcl : MapsTo e K (closure (S : Set V))) (hle : μ.map e ≤ (B).σ) :
      EqOn (f ∘ e) (g ∘ e) K := by
    have hμΓ : ∀ᵐ x ∂μ.map e, x ∈ Γ :=
      (ae_map_iff he.measurable.aemeasurable squareOutlet_measurable.compl).2
        ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx => hΓ hx)
    have hle' : μ.map e ≤ (B).σ.restrict Γ := by
      calc
        μ.map e = (μ.map e).restrict Γ := (Measure.restrict_eq_self_of_ae_mem hμΓ).symm
        _ ≤ _ := Measure.restrict_mono_measure hle Γ
    have hfg' : f ∘ e =ᵐ[μ] g ∘ e := ae_of_ae_map he.measurable.aemeasurable (ae_mono hle' hfg)
    have hf' := hf.comp he.continuousOn hcl
    have hg' := hg.comp he.continuousOn hcl
    have hJ : EqOn (f ∘ e) (g ∘ e) J :=
      Measure.eqOn_open_of_ae_eq hfg' isOpen_Ioo (hf'.mono hJK) (hg'.mono hJK)
    exact hJ.of_subset_closure hf' hg' hJK hK.le
  have hl : EqOn (f ∘ l) (g ∘ l) K := by
    apply hside l
    · unfold l planeVector
      fun_prop
    · intro t _
      norm_num [l, poiseuilleOutlet]
    · intro t ht
      exact (mem_closure_squareDomain_iff _).2 (by simpa [l, K] using ht)
    · rw [hσ]
      calc
        μ.map l ≤ μ.map l + μ.map r := addRight _ _
        _ ≤ μ.map l + μ.map r + μ.map b := addRight _ _
        _ ≤ _ := addRight _ _
  have hb : EqOn (f ∘ b) (g ∘ b) K := by
    apply hside b
    · unfold b planeVector
      fun_prop
    · intro t _
      simp [b, poiseuilleOutlet]
    · intro t ht
      exact (mem_closure_squareDomain_iff _).2 (by simpa [b, K] using ht)
    · rw [hσ]
      exact (addLeft (μ.map l + μ.map r) (μ.map b)).trans (addRight _ _)
  have ht : EqOn (f ∘ s) (g ∘ s) K := by
    apply hside s
    · unfold s planeVector
      fun_prop
    · intro t _
      simp [s, poiseuilleOutlet]
    · intro t ht
      exact (mem_closure_squareDomain_iff _).2 (by simpa [s, K] using ht)
    · rw [hσ]
      exact addLeft _ _
  intro x hx
  rcases hx with ⟨hx₀, hx₁⟩ | ⟨hx₀, hx₁ | hx₁⟩
  · have he : l (x 1) = x := by
      apply PiLp.ext
      intro k
      fin_cases k <;> simp [l, hx₀]
    simpa only [Function.comp_apply, he] using hl hx₁
  · have he : b (x 0) = x := by
      apply PiLp.ext
      intro k
      fin_cases k <;> simp [b, hx₁]
    simpa only [Function.comp_apply, he] using hb hx₀
  · have he : s (x 0) = x := by
      apply PiLp.ext
      intro k
      fin_cases k <;> simp [s, hx₁]
    simpa only [Function.comp_apply, he] using ht hx₀

/-- The physical nodal trace is determined by the prescribed arclength
class whenever that class has a continuous representative. -/
theorem squareQ1Outlet_nodalTrace_congr_of_ae_eq {I : Type*} (M : PoissonRectangleQ1Mesh S I)
    {f g : Fin 2 → V → ℝ}
    (hf : ∀ a, ContinuousOn (f a) (closure (S : Set V)))
    (hg : ∀ a, ContinuousOn (g a) (closure (S : Set V)))
    (hfg : ∀ a, f a =ᵐ[(B).σ.restrict Γ] g a) :
    stokesBoundaryTrace S T Γ (stokesRectangleQ1VelocityInterpolant M f) =
      stokesBoundaryTrace S T Γ (stokesRectangleQ1VelocityInterpolant M g) :=
  squareQ1Outlet_nodalTrace_congr M
    (fun a => squareQ1Outlet_eqOn_essential_of_ae_eq (hf a) (hg a) (hfg a))

/-- The nodal lift realizes the original essential trace exactly when
the prescribed values are affine on every whole essential mesh side. -/
theorem squareQ1Outlet_nodalTrace_eq_of_affine {I : Type*} (M : PoissonRectangleQ1Mesh S I)
    {f : Fin 2 → V → ℝ} {wD : StokesBoundaryValues ((B).σ.restrict Γ)}
    (hdata : ∀ a, (wD a : V → ℝ) =ᵐ[(B).σ.restrict Γ] f a)
    (haff : ∀ a i e, (M.cells i).edge e ⊆ poiseuilleEssential → ∀ t ∈ Icc (0 : ℝ) 1,
      let b := (M.cells i).vertex (PoissonRectangle.edgeStart e)
      let c := (M.cells i).vertex (PoissonRectangle.edgeEnd e)
      f a (AffineMap.lineMap b c t) = (1 - t) * f a b + t * f a c) :
    stokesBoundaryTrace S T Γ (stokesRectangleQ1VelocityInterpolant M f) = wD := by
  apply PiLp.ext
  intro a
  simp only [stokesBoundaryTrace_apply]
  change poissonBoundaryTrace T Γ (M.q1Interp (f a)) = wD a
  have hf : M.glued (f a) =ᵐ[(B).σ.restrict Γ] f a := by
    filter_upwards [squareOutlet_essential_ae] with x hx
    obtain ⟨i, e, he, hside⟩ := squareQ1Outlet_essential_cover M x hx
    rw [M.glued_on_cell (f a) i ((M.cells i).edge_subset_closure_cell e he)]
    rw [PoissonRectangle.edge, segment_eq_image_lineMap] at he
    obtain ⟨t, ht, rfl⟩ := he
    rw [(M.cells i).interpolate_lineMap]
    exact (haff a i e hside t ht).symm
  exact Lp.ext ((scalarTrace_of_rep (M.fn_q1Interp _) (M.continuousOn_glued _)).trans
    (hf.trans (hdata a).symm))

end
end ElmanSilvesterWathen.Chapter03
