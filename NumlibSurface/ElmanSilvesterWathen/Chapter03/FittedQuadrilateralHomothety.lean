/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StackedTrapezoidGlobalInfSup

/-! # Physical homotheties of fitted quadrilateral Taylor–Hood spaces -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 ContinuousLinearMap EuclideanSpace Filter
  MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₀[" D "]" => SobolevEuclideanZero 2 1 2 D
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "m[" D "]" => volume.restrict (D : Set V)
local notation "LP" => Fin 2 → Fin 2
local notation "LV" => Fin 2 → Fin 3

private def homothety {s : ℝ} (hs : 0 < s) (c : V) : V ≃ₜ V where
  toFun x := c + s • x
  invFun y := s⁻¹ • (y - c)
  left_inv x := by dsimp; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  right_inv y := by dsimp; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The open physical image of a domain under a positive homothety. -/
def stokesQuadrilateralHomotheticDomain (Ω : Opens V) {s : ℝ} (hs : 0 < s) (c : V) :
    Opens V :=
  ⟨homothety hs c '' (Ω : Set V), (homothety hs c).isOpenMap _ Ω.isOpen⟩

private theorem homothety_segment {s : ℝ} (hs : 0 < s) (c x y : V) :
    homothety hs c '' segment ℝ x y =
      segment ℝ (homothety hs c x) (homothety hs c y) := by
  let L : V →ᵃ[ℝ] V :=
    { toFun := homothety hs c
      linear := s • LinearMap.id
      map_vadd' := fun a b => by
        simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_coe, id_eq]
        change c + s • (b + a) = s • b + (c + s • a)
        rw [smul_add]
        abel }
  exact image_segment ℝ L x y

private theorem homothety_cell {s : ℝ} (hs : 0 < s) (c : V) (v : Fin 4 → V) :
    quadrilateralCell (fun j => homothety hs c (v j)) = homothety hs c '' quadrilateralCell v :=
  quadrilateralCell_similarity c s v

private theorem homothety_openCell {s : ℝ} (hs : 0 < s) (c : V) (v : Fin 4 → V) :
    (quadrilateralOpenCell (fun j => homothety hs c (v j)) : Set V) =
      homothety hs c '' (quadrilateralOpenCell v : Set V) := by
  change interior (quadrilateralCell (fun j => homothety hs c (v j))) =
    homothety hs c '' interior (quadrilateralCell v)
  rw [homothety_cell, (homothety hs c).image_interior]

private theorem homothety_strictConvex {s : ℝ} (hs : 0 < s) (c : V) {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) :
    IsCyclicStrictConvexQuadrilateral (fun j => homothety hs c (v j)) := by
  have hdet (j : Fin 4) :
      (quadrilateralJacobian (fun i => homothety hs c (v i))
        (quadrilateralReferenceVertex j)).det =
          s ^ 2 * (quadrilateralJacobian v (quadrilateralReferenceVertex j)).det := by
    change (quadrilateralJacobian (fun i => c + s • v i)
      (quadrilateralReferenceVertex j)).det = _
    rw [quadrilateralJacobian_similarity, Matrix.det_smul, Fintype.card_fin]
  apply (isCyclicStrictConvexQuadrilateral_iff_corner_det_sign _).mpr
  rcases (isCyclicStrictConvexQuadrilateral_iff_corner_det_sign _).mp hv with hp | hn
  · exact Or.inl fun j => hdet j ▸ mul_pos (sq_pos_of_ne_zero hs.ne') (hp j)
  · exact Or.inr fun j => hdet j ▸ mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hs.ne') (hn j)

/-- A positive homothety takes an actual fitted quadrilateral mesh to an
actual fitted quadrilateral mesh on the physical image domain. -/
def PoissonConvexQuadrilateralMesh.homothetic {Ω : Opens V} {I : Type*}
    (M : PoissonConvexQuadrilateralMesh Ω I) {s : ℝ} (hs : 0 < s) (c : V) :
    PoissonConvexQuadrilateralMesh (stokesQuadrilateralHomotheticDomain Ω hs c) I where
  vertex i j := homothety hs c (M.vertex i j)
  strictConvex i := homothety_strictConvex hs c (M.strictConvex i)
  cell_le := by
    intro i x hx
    change x ∈ (quadrilateralOpenCell (fun j => homothety hs c (M.vertex i j)) : Set V) at hx
    rw [homothety_openCell] at hx
    exact image_mono (M.cell_le i) hx
  closure_eq := by
    change closure (homothety hs c '' (Ω : Set V)) = _
    rw [← (homothety hs c).image_closure, M.closure_eq, Set.image_iUnion]
    simp only [homothety_cell]
  cell_disjoint := by
    intro i j hij
    rw [homothety_openCell, homothety_openCell]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact Set.disjoint_left.mp (M.cell_disjoint hij) hx ((homothety hs c).injective hyx ▸ hy)
  shared_faces := by
    intro i j hij x hx
    rcases hx with ⟨hx, hy⟩
    rw [homothety_cell] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, he⟩ := hy
    have hu' : u ∈ quadrilateralCell (M.vertex j) := (homothety hs c).injective he ▸ hv
    rcases M.shared_faces hij u ⟨hu, hu'⟩ with ⟨a, b, ha, hb⟩ | ⟨a, b, hab, hh⟩
    · exact Or.inl ⟨a, b, congrArg (homothety hs c) ha, congrArg (homothety hs c) hb⟩
    · refine Or.inr ⟨a, b, ?_, ?_⟩
      · rw [← homothety_segment]
        exact mem_image_of_mem _ hab
      · rcases hh with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨congrArg (homothety hs c) ha, congrArg (homothety hs c) hb⟩
        · exact Or.inr ⟨congrArg (homothety hs c) ha, congrArg (homothety hs c) hb⟩
  boundary_faces := by
    intro x hx
    change x ∈ frontier (homothety hs c '' (Ω : Set V)) at hx
    rw [← (homothety hs c).image_frontier] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨i, a, hm, hsub⟩ := M.boundary_faces u hu
    refine ⟨i, a, ?_, ?_⟩
    · rw [← homothety_segment]
      exact mem_image_of_mem _ hm
    · change _ ⊆ frontier (homothety hs c '' (Ω : Set V))
      rw [← homothety_segment, ← (homothety hs c).image_frontier]
      exact image_mono hsub


section Nodes

variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)
  {s : ℝ} (hs : 0 < s) (c : V)

local notation "N" => PoissonConvexQuadrilateralMesh.homothetic M hs c

omit [Finite I] in
private theorem node_transport {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (i : I) (r : Fin 2 → Fin (k + 1)) :
    (N).node G i r = homothety hs c (M.node G i r) := by
  change quadrilateralElementMap (fun j => c + s • M.vertex i j)
    (poissonReferenceTensorNode G.axis r) =
      c + s • quadrilateralElementMap (M.vertex i) (poissonReferenceTensorNode G.axis r)
  exact quadrilateralElementMap_similarity c s _ _

private theorem nodes_image {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (hr : ∀ i, G.axis i.rev = -G.axis i) :
    ((N).assembly G hr).nodes = homothety hs c '' (M.assembly G hr).nodes := by
  ext x
  constructor
  · rintro ⟨⟨i, r⟩, rfl⟩
    exact ⟨M.node G i r, ⟨(i, r), rfl⟩, (node_transport M hs c G i r).symm⟩
  · rintro ⟨_, ⟨⟨i, r⟩, rfl⟩, rfl⟩
    exact ⟨(i, r), node_transport M hs c G i r⟩

private def subtypeImageEquiv (h : V ≃ₜ V) (S T : Set V) (he : T = h '' S) :
    S ≃ T :=
  Equiv.ofBijective (fun z => ⟨h z, he.symm ▸ mem_image_of_mem h z.property⟩)
    ⟨fun u v hh => Subtype.ext (h.injective (congrArg Subtype.val hh)), by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx, hxy⟩ := he ▸ hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

/-- A homothety gives an equivalence between the actual mapped tensor nodes
of the original and transformed fitted meshes. -/
def PoissonConvexQuadrilateralMesh.homotheticNodeEquiv {k : ℕ}
    (G : PoissonRectangleNodalGrid k) (hr : ∀ i, G.axis i.rev = -G.axis i) :
    (M.assembly G hr).nodes ≃ ((N).assembly G hr).nodes :=
  subtypeImageEquiv (homothety hs c) _ _ (nodes_image M hs c G hr)

private theorem freeNodes_image {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (hr : ∀ i, G.axis i.rev = -G.axis i) :
    ((N).assembly G hr).freeNodes = homothety hs c '' (M.assembly G hr).freeNodes := by
  unfold AffineNodalAssembly.freeNodes
  rw [nodes_image M hs c G hr]
  change (_ \ frontier (homothety hs c '' (Ω : Set V))) = _
  rw [← (homothety hs c).image_frontier]
  exact (Set.image_sdiff (homothety hs c).injective _ _).symm

/-- The physical homogeneous free nodes correspond under the same positive
homothety, including the exact transformed boundary exclusion. -/
def PoissonConvexQuadrilateralMesh.homotheticFreeNodeEquiv {k : ℕ}
    (G : PoissonRectangleNodalGrid k) (hr : ∀ i, G.axis i.rev = -G.axis i) :
    (M.assembly G hr).freeNodes ≃ ((N).assembly G hr).freeNodes :=
  subtypeImageEquiv (homothety hs c) _ _ (freeNodes_image M hs c G hr)

end Nodes

section FullBasis

variable {D : Opens V} {I ι κ : Type*} [Finite I]
  (Q : PoissonConvexQuadrilateralMesh D I)

private def freeInclusion : Q.q2Assembly.freeNodes ↪ Q.q2Assembly.nodes :=
  ⟨fun z => ⟨z.val, z.property.1⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : Q.q2Assembly.nodes => (z : V)) h)⟩

private def fullBasis (p : ι ≃ Q.q1Assembly.nodes) (v : κ ≃ Q.q2Assembly.freeNodes)
    {π : I → LP → ι} {adj : I → κ → LV → Prop}
    (hp : ∀ i r, p (π i r) = Q.q1Assembly.nodeIndex i r)
    (hv : ∀ i k r, (v k : V) = (Q.q2Assembly.nodeIndex i r : V) ↔ adj i k r) :
    StokesQuadrilateralMacroelementBasis π adj Q :=
  StokesQuadrilateralMacroelementBasis.ofNodes Q p (v.toEmbedding.trans (freeInclusion Q))
    (fun i r => (hp i r).symm) (fun i k r => Subtype.ext_iff.trans (hv i k r))

private theorem fullBasis_pressureSpace_eq (p : ι ≃ Q.q1Assembly.nodes)
    (v : κ ≃ Q.q2Assembly.freeNodes)
    {π : I → LP → ι} {adj : I → κ → LV → Prop}
    (hp : ∀ i r, p (π i r) = Q.q1Assembly.nodeIndex i r)
    (hv : ∀ i k r, (v k : V) = (Q.q2Assembly.nodeIndex i r : V) ↔ adj i k r) :
    (fullBasis Q p v hp hv).pressureSpace = stokesQuadrilateralQ1PressureSpace Q := by
  apply le_antisymm _ (stokesQuadrilateralQ1PressureSpace_le_basis (fullBasis Q p v hp hv))
  change Submodule.span ℝ (range fun j => stokesQuadrilateralQ1NodalPressure Q (p j)) ≤ _
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact ⟨Q.q1Assembly.nodeData (Pi.basisFun ℝ Q.q1Assembly.nodes (p j)), rfl⟩

private theorem freeBasis_eq (z : Q.q2Assembly.freeNodes) :
    (Q.q2Assembly.basis (by decide) z).val.val =
      stokesQuadrilateralQ2NodalVelocity Q (freeInclusion Q z) := by
  classical
  let A := Q.q2Assembly
  let za := freeInclusion Q z
  symm
  change A.sobolevInterpolate (by decide) 2 (A.nodeData (Pi.basisFun ℝ A.nodes za)) =
    (A.basis (by decide) z).val.val
  rw [A.basis_apply, ← A.sobolevInterpolate_freeData]
  apply A.sobolevInterpolate_eq_of_node_eq
  intro x hx
  let xn : A.nodes := ⟨x, hx⟩
  rw [show x = (xn : V) from rfl, A.nodeData_at, Pi.basisFun_apply]
  by_cases hf : x ∈ A.freeNodes
  · let xf : A.freeNodes := ⟨x, hf⟩
    have he : xn = za ↔ xf = z := by simp only [Subtype.ext_iff]; rfl
    rw [show (xn : V) = (xf : V) from rfl, A.freeData_at]
    by_cases hh : xn = za
    · rw [hh, he.mp hh, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hh, Pi.single_eq_of_ne (mt he.mpr hh)]
  · have hne : xn ≠ za := by
      intro hh
      have he : x = (z : V) := congrArg (fun w : A.nodes => (w : V)) hh
      exact hf (he.symm ▸ z.property)
    rw [A.freeData_eqOn_zero _ hf, Pi.single_eq_of_ne hne]
    rfl

private theorem freeNode_mem_domain (z : Q.q2Assembly.freeNodes) : (z : V) ∈ (D : Set V) := by
  obtain ⟨⟨i, r⟩, he⟩ := z.property.1
  have hc : (z : V) ∈ closure (D : Set V) := by
    rw [← he]
    exact closure_mono (Q.partition.cell_le i) (Q.q2Assembly.node_mem i r)
  by_contra hn
  apply z.property.2
  exact ⟨hc, by rwa [D.isOpen.interior_eq]⟩

private def singleVelocity (a : Fin 2) : H[D] →ₗ[ℝ] StokesVelocity D :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → H[D])).symm.toLinearMap.comp
    (LinearMap.single ℝ (fun _ : Fin 2 => H[D]) a)

private theorem fullBasis_velocitySpace_eq (p : ι ≃ Q.q1Assembly.nodes)
    (v : κ ≃ Q.q2Assembly.freeNodes) [Finite κ]
    {π : I → LP → ι} {adj : I → κ → LV → Prop}
    (hp : ∀ i r, p (π i r) = Q.q1Assembly.nodeIndex i r)
    (hv : ∀ i k r, (v k : V) = (Q.q2Assembly.nodeIndex i r : V) ↔ adj i k r) :
    (fullBasis Q p v hp hv).velocitySpace = stokesQuadrilateralQ2VelocitySpace Q := by
  classical
  let B := fullBasis Q p v hp hv
  apply le_antisymm (stokesQuadrilateralVelocityBasis_le_Q2 B
    (fun k => freeNode_mem_domain Q (v k))) ?_
  intro u hu
  have he : (∑ a : Fin 2, singleVelocity a (u a)) = u := by
    apply PiLp.ext
    intro b
    change (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin 2 => H[D]) b)
      (∑ a : Fin 2, singleVelocity a (u a)) = u b
    rw [map_sum]
    change (∑ a : Fin 2, PiLp.single (β := fun _ : Fin 2 => H[D]) 2 a (u a) b) = u b
    simp [PiLp.single_apply]
  rw [← he]
  refine Submodule.sum_mem _ fun a _ => ?_
  obtain ⟨w, hw, hew⟩ := hu a
  let A := Q.q2Assembly
  let f : A.space (by decide) := ⟨w, hw⟩
  let L := (singleVelocity (D := D) a).comp ((H₀[D]).subtype.comp
    (A.space (by decide)).subtype)
  have hL : L f = singleVelocity a (u a) := congrArg (singleVelocity a) hew
  let : Fintype A.freeNodes := Fintype.ofFinite _
  rw [← hL, ← (A.basis (by decide)).sum_equivFun f, map_sum]
  refine Submodule.sum_mem _ fun z _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  change PiLp.single 2 a (A.basis (by decide) z).val.val ∈ B.velocitySpace
  rw [freeBasis_eq Q z]
  have hz := (B.velocityBasis (a, v.symm z)).property
  rw [B.velocityBasis_eq] at hz
  change PiLp.single 2 a (stokesQuadrilateralQ2NodalVelocity Q
    (freeInclusion Q (v (v.symm z)))) ∈ B.velocitySpace at hz
  rwa [v.apply_symm_apply] at hz

end FullBasis

section PhysicalForms

variable {D : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh D I)
  {s : ℝ} (hs : 0 < s) (c : V)

local notation "Dₛ" => stokesQuadrilateralHomotheticDomain D hs c
local notation "Mₛ" => PoissonConvexQuadrilateralMesh.homothetic M hs c

open PoissonRectangleNodalGrid

set_option maxHeartbeats 2500000 in
-- Match both actual nodal bases and rewrite the dependent physical spans.
/-- Exact transport of the physical mapped Taylor–Hood spaces and forms under
one common planar homothety. Pressure norm and signed pressure work scale by
the length factor, the pressure integral by its square, and the velocity
gradient norm is invariant. -/
theorem stokesQuadrilateralHomothetic_similarityForms
    [IsFiniteMeasure m[D]] [IsFiniteMeasure m[Dₛ]] :
    ∃ (P : stokesQuadrilateralQ1PressureSpace M ≃ₗ[ℝ]
        stokesQuadrilateralQ1PressureSpace Mₛ)
      (U : stokesQuadrilateralQ2VelocitySpace M ≃ₗ[ℝ]
        stokesQuadrilateralQ2VelocitySpace Mₛ),
      (∀ q, ‖P q‖ = s * ‖q‖) ∧
      (∀ q, (∫ x in (Dₛ : Set V), (P q : StokesPressure Dₛ) x) =
        s ^ 2 * (∫ x in (D : Set V), (q : StokesPressure D) x)) ∧
      (∀ v, stokesVelocityGradientNorm (U v : StokesVelocity Dₛ) =
        stokesVelocityGradientNorm (v : StokesVelocity D)) ∧
      (∀ q v, stokesPressureForm Dₛ (P q : StokesPressure Dₛ) (U v) =
        s * stokesPressureForm D (q : StokesPressure D) v) := by
  let π (i : I) (r : LP) := M.q1Assembly.nodeIndex i r
  let adj (i : I) (k : M.q2Assembly.freeNodes) (r : LV) : Prop :=
    (k : V) = (M.q2Assembly.nodeIndex i r : V)
  let p := PoissonConvexQuadrilateralMesh.homotheticNodeEquiv M hs c
    (evenlySpaced (k := 1) (by decide))
    (evenlySpaced_axis_rev (by decide))
  let v := PoissonConvexQuadrilateralMesh.homotheticFreeNodeEquiv M hs c
    (evenlySpaced (k := 2) (by decide))
    (evenlySpaced_axis_rev (by decide))
  have hp (i : I) (r : LP) : p (π i r) = (Mₛ).q1Assembly.nodeIndex i r :=
    Subtype.ext (node_transport M hs c _ i r).symm
  have hv (i : I) (k : M.q2Assembly.freeNodes) (r : LV) :
      (v k : V) = ((Mₛ).q2Assembly.nodeIndex i r : V) ↔ adj i k r := by
    change homothety hs c (k : V) = (Mₛ).node _ i r ↔ _
    rw [node_transport M hs c]
    exact (homothety hs c).injective.eq_iff
  let B₀ := fullBasis M (Equiv.refl _) (Equiv.refl _) (π := π) (adj := adj)
    (fun _ _ => rfl) (fun _ _ _ => Iff.rfl)
  let B₁ := fullBasis Mₛ p v hp hv
  have hp₀ : B₀.pressureSpace = stokesQuadrilateralQ1PressureSpace M :=
    fullBasis_pressureSpace_eq M _ _ _ _
  have hv₀ : B₀.velocitySpace = stokesQuadrilateralQ2VelocitySpace M :=
    fullBasis_velocitySpace_eq M _ _ _ _
  have hp₁ : B₁.pressureSpace = stokesQuadrilateralQ1PressureSpace Mₛ :=
    fullBasis_pressureSpace_eq Mₛ p v hp hv
  have hv₁ : B₁.velocitySpace = stokesQuadrilateralQ2VelocitySpace Mₛ :=
    fullBasis_velocitySpace_eq Mₛ p v hp hv
  have h := stokesQuadrilateralMacroelement_similarityForms B₀ B₁ hs c
    (fun _ _ => rfl)
  rwa [hp₀, hv₀, hp₁, hv₁] at h

end PhysicalForms

private theorem finiteVolume {D : Opens V} {I : Type*} [Finite I]
    (M : PoissonConvexQuadrilateralMesh D I) : IsFiniteMeasure m[D] :=
  isFiniteMeasure_restrict.mpr (M.partition.bounded.measure_lt_top (μ := volume)).ne

private theorem gradientNorm_smul {D : Opens V} {s : ℝ} (hs : 0 ≤ s)
    (v : StokesVelocity D) :
    stokesVelocityGradientNorm (s • v) = s * stokesVelocityGradientNorm v := by
  have he : stokesVelocityGradientNorm (s • v) ^ 2 =
      (s * stokesVelocityGradientNorm v) ^ 2 := by
    rw [mul_pow, ← stokesVelocityForm_self_eq_gradientNorm_sq D (s • v),
      ← stokesVelocityForm_self_eq_gradientNorm_sq D v]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hs (Real.sqrt_nonneg _))).mp he

private theorem signedTestOfOpNorm {D : Opens V}
    (X : Submodule ℝ (StokesVelocity D)) (p : StokesPressure D) {β : ℝ}
    (hβ : 0 < β) (hb : β * ‖p‖ ≤ ‖(stokesPressureForm D p).comp X.subtypeL‖) :
    ∃ v : X, ‖v‖ ≤ ‖p‖ ∧ (β / 2) * ‖p‖ ^ 2 ≤ stokesPressureForm D p v := by
  by_cases hp : p = 0
  · subst p
    exact ⟨0, by simp, by simp⟩
  let F := (stokesPressureForm D p).comp X.subtypeL
  have hlt : (β / 2) * ‖p‖ < ‖F‖ :=
    (mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.mpr hp)).trans_le hb
  obtain ⟨w, hw, hF⟩ := F.exists_lt_apply_of_lt_opNorm hlt
  rw [Real.norm_eq_abs] at hF
  obtain ⟨z, hz, hpz⟩ : ∃ z : X, ‖z‖ ≤ 1 ∧ (β / 2) * ‖p‖ ≤ F z := by
    by_cases hw' : 0 ≤ F w
    · exact ⟨w, hw.le, (by rwa [abs_of_nonneg hw'] at hF : _ < F w).le⟩
    · refine ⟨-w, by simpa only [norm_neg] using hw.le, ?_⟩
      rw [map_neg]
      rw [abs_of_neg (lt_of_not_ge hw')] at hF
      exact hF.le
  refine ⟨‖p‖ • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg p)]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg p)).trans_eq (mul_one _)
  · change _ ≤ F (‖p‖ • z)
    rw [map_smul, smul_eq_mul]
    calc
      _ = ‖p‖ * ((β / 2) * ‖p‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpz (norm_nonneg p)

local notation "Slope" => Icc (-(1 / 2) : ℝ) (1 / 2)
local notation "Image[" t "," h "," c "]" =>
  stokesQuadrilateralHomotheticDomain (stokesStackedTrapezoidDomain t) h c
local notation "Mesh[" ht "," hs "," c "]" =>
  PoissonConvexQuadrilateralMesh.homothetic (stokesStackedTrapezoidMesh ht) hs c

set_option maxHeartbeats 1600000 in
-- Instantiate the two physical measures and transport the dependent pressure gauges.
/-- The physical enclosed mapped Q₂–Q₁ pair on the stacked trapezoids has a
uniform signed pressure test, in the gradient norm, at every positive
length scale and under every translation. -/
theorem stokesStackedTrapezoid_homothetic_uniform_gradientTest :
    ∃ γ > 0, ∀ (t : ℝ) (ht : t ∈ Slope) (s : ℝ) (hs : 0 < s) (c : V),
      let _ : IsFiniteMeasure m[Image[t, hs, c]] := finiteVolume Mesh[ht, hs, c]
      ∀ p : ↥(stokesQuadrilateralQ1PressureSpace Mesh[ht, hs, c] ⊓
          stokesMeanZeroPressure Image[t, hs, c]),
        ∃ v : stokesQuadrilateralQ2VelocitySpace Mesh[ht, hs, c],
          stokesVelocityGradientNorm (v : StokesVelocity Image[t, hs, c]) ≤ ‖p‖ ∧
          γ * ‖p‖ ^ 2 ≤ stokesPressureForm Image[t, hs, c]
            (p : StokesPressure Image[t, hs, c]) v := by
  obtain ⟨β, hβ, htest⟩ := stokesStackedTrapezoid_uniform_TaylorHood_infSup
  refine ⟨β / 2, by positivity, fun t ht s hs c => ?_⟩
  intro hfinite p
  let _ : IsFiniteMeasure m[Image[t, hs, c]] := hfinite
  let D := stokesStackedTrapezoidDomain t
  let M := stokesStackedTrapezoidMesh ht
  let _ : IsFiniteMeasure m[D] := finiteVolume M
  obtain ⟨P, U, hn, hmean, hg, hb⟩ := stokesQuadrilateralHomothetic_similarityForms M hs c
  let p₁ : stokesQuadrilateralQ1PressureSpace Mesh[ht, hs, c] := ⟨p, p.property.1⟩
  let q := P.symm p₁
  have hP : P q = p₁ := P.apply_symm_apply _
  have hq := hmean q
  rw [hP] at hq
  have hzero := (mem_stokesMeanZeroPressure Image[t, hs, c] _).mp p.property.2
  change (∫ x in (Image[t, hs, c] : Set V), (p : StokesPressure Image[t, hs, c]) x) = _ at hq
  rw [hzero] at hq
  have hqzero := (mul_eq_zero.mp hq.symm).resolve_left (pow_ne_zero 2 hs.ne')
  let q₀ : ↥(stokesQuadrilateralQ1PressureSpace M ⊓ stokesMeanZeroPressure D) :=
    ⟨q, q.property, (mem_stokesMeanZeroPressure D _).mpr hqzero⟩
  obtain ⟨w, hw, hpw⟩ := signedTestOfOpNorm (stokesQuadrilateralQ2VelocitySpace M)
    (q : StokesPressure D) hβ (htest t ht q₀)
  have hpn := hn q
  rw [hP] at hpn
  change ‖p‖ = s * ‖q‖ at hpn
  refine ⟨s • U w, ?_, ?_⟩
  · change stokesVelocityGradientNorm (s • (U w : StokesVelocity Image[t, hs, c])) ≤ ‖p‖
    rw [gradientNorm_smul hs.le, hg, hpn]
    exact mul_le_mul_of_nonneg_left ((stokesVelocityGradientNorm_le _).trans hw) hs.le
  · have he := hb q w
    rw [hP] at he
    change _ ≤ stokesPressureForm Image[t, hs, c]
      (p : StokesPressure Image[t, hs, c]) (s • (U w : StokesVelocity Image[t, hs, c]))
    rw [map_smul, smul_eq_mul, he, hpn]
    calc
      _ = s ^ 2 * ((β / 2) * ‖q‖ ^ 2) := by ring
      _ ≤ s ^ 2 * stokesPressureForm D (q : StokesPressure D) w :=
        mul_le_mul_of_nonneg_left hpw (sq_nonneg s)
      _ = _ := by ring

private theorem norm_sq_le_of_diameter {D : Opens V} {R : ℝ} (hR : 0 ≤ R)
    (hD : Bornology.IsBounded (D : Set V)) (hdiam : Metric.diam (D : Set V) ≤ R)
    {x₀ : V} (hx₀ : x₀ ∈ (D : Set V)) (v : H₀[D]) :
    ‖(v : H[D])‖ ^ 2 ≤ (1 + (2 * (R + 1)) ^ 2) *
      ∑ j, ‖weakDeriv (v : H[D]) (MultiIndexLE.single j)‖ ^ 2 := by
  let k : Fin 2 := Fin.last 1
  let W := 2 * (R + 1)
  have hs : (D : Set V) ⊆ EuclideanSpace.slab 1 (x₀ k - (R + 1)) (x₀ k + (R + 1)) := by
    intro x hx
    have h := (PiLp.norm_apply_le (x - x₀) k).trans
      ((dist_eq_norm x x₀).symm.le.trans ((Metric.dist_le_diam_of_mem hD hx hx₀).trans hdiam))
    change |x k - x₀ k| ≤ R at h
    change x₀ k - (R + 1) < x k ∧ x k < x₀ k + (R + 1)
    exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  have hL := SobolevEuclideanZero.norm_fnL_le_of_subset_slab (p := 2)
    (by norm_num) (by linarith : x₀ k - (R + 1) ≤ x₀ k + (R + 1)) hs v
  rw [fnL_eq_weakDeriv_zero, show x₀ k + (R + 1) - (x₀ k - (R + 1)) = W by dsimp [W]; ring]
    at hL
  have h0 : ‖weakDeriv (v : H[D]) 0‖ ≤ W * gradNorm (v : H[D]) :=
    hL.trans (mul_le_mul_of_nonneg_left (norm_weakDeriv_single_le_gradNorm _ _) (by positivity))
  have hnorm := norm_eq_gradNorm (p := 2) (by norm_num) (v : H[D])
  have hgrad := gradNorm_eq_sum (p := 2) (by norm_num) (v : H[D])
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow] at hnorm hgrad
  change _ ≤ (1 + W ^ 2) * _
  calc
    ‖(v : H[D])‖ ^ 2 =
        ‖weakDeriv (v : H[D]) 0‖ ^ 2 + gradNorm (v : H[D]) ^ 2 := by
      have he := congrArg (fun r : ℝ => r ^ 2) hnorm
      rwa [Real.sq_sqrt (by positivity)] at he
    _ ≤ (1 + W ^ 2) * gradNorm (v : H[D]) ^ 2 := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) h0 2
      rw [mul_pow] at hh
      linarith
    _ = _ := by rw [hgrad, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private theorem stacked_nonempty {t : ℝ} (ht : t ∈ Slope) :
    (stokesStackedTrapezoidDomain t : Set V).Nonempty := by
  let x : V := WithLp.toLp 2 ![-(1 / 2 : ℝ), 0]
  have hx : x ∈ ((stokesStackedTrapezoidPartition ht).cell 0 : Set V) := by
    rw [stokesStackedTrapezoidColumn_mem ht 0 x]
    change (-(1 / 2 : ℝ)) ∈ Ioo (-1 : ℝ) 0 ∧
      (0 : ℝ) ∈ Ioo (-(1 + t * -(1 / 2))) (1 + t * -(1 / 2))
    exact ⟨by norm_num, by constructor <;> linarith [ht.2]⟩
  exact ⟨x, (stokesStackedTrapezoidColumnEmbedding ht 0).domain_le hx⟩

private theorem velocity_norm_le_of_diameter {D : Opens V} {I : Type*} [Finite I]
    (M : PoissonConvexQuadrilateralMesh D I) {R : ℝ} (hR : 0 ≤ R)
    (hdiam : Metric.diam (D : Set V) ≤ R) {x₀ : V} (hx₀ : x₀ ∈ (D : Set V))
    (v : stokesQuadrilateralQ2VelocitySpace M) :
    ‖v‖ ≤ Real.sqrt (1 + (2 * (R + 1)) ^ 2) *
      stokesVelocityGradientNorm (v : StokesVelocity D) := by
  have hsq : ‖v‖ ^ 2 ≤ (1 + (2 * (R + 1)) ^ 2) * stokesVelocityForm D v v := by
    change ‖(v : StokesVelocity D)‖ ^ 2 ≤ _
    rw [PiLp.norm_sq_eq_of_L2, stokesVelocityForm_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Elliptic.dirichletForm_self_eq]
    obtain ⟨w, _, he⟩ := v.property a
    change w.val = (v : StokesVelocity D) a at he
    rw [← he]
    exact norm_sq_le_of_diameter hR M.partition.bounded hdiam hx₀ w
  have hnon : 0 ≤ stokesVelocityGradientNorm (v : StokesVelocity D) := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hnon)).mp
  rwa [mul_pow, Real.sq_sqrt (by positivity), ← stokesVelocityForm_self_eq_gradientNorm_sq]

set_option maxHeartbeats 1400000 in
-- Compare the gradient test with the physical full Sobolev operator norm.
/-- A prescribed upper physical diameter gives one positive enclosed
Taylor–Hood inf–sup constant in the full velocity H¹ norm for the translated
and positively rescaled stacked family. -/
theorem stokesStackedTrapezoid_homothetic_uniform_TaylorHood_infSup
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ β > 0, ∀ (t : ℝ) (ht : t ∈ Slope) (s : ℝ) (hs : 0 < s) (c : V),
      Metric.diam (Image[t, hs, c] : Set V) ≤ R →
      let _ : IsFiniteMeasure m[Image[t, hs, c]] := finiteVolume Mesh[ht, hs, c]
      ∀ p : ↥(stokesQuadrilateralQ1PressureSpace Mesh[ht, hs, c] ⊓
          stokesMeanZeroPressure Image[t, hs, c]),
        β * ‖p‖ ≤ ‖(stokesPressureForm Image[t, hs, c]
          (p : StokesPressure Image[t, hs, c])).comp
          (stokesQuadrilateralQ2VelocitySpace Mesh[ht, hs, c]).subtypeL‖ := by
  obtain ⟨γ, hγ, htest⟩ := stokesStackedTrapezoid_homothetic_uniform_gradientTest
  let K := Real.sqrt (1 + (2 * (R + 1)) ^ 2)
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  refine ⟨γ / K, div_pos hγ hK, fun t ht s hs c hdiam => ?_⟩
  intro hfinite p
  let _ : IsFiniteMeasure m[Image[t, hs, c]] := hfinite
  by_cases hp : ‖p‖ = 0
  · rw [hp, mul_zero]
    exact norm_nonneg _
  obtain ⟨x, hx⟩ := stacked_nonempty ht
  have hx' : homothety hs c x ∈ (Image[t, hs, c] : Set V) := mem_image_of_mem _ hx
  obtain ⟨v, hv, hb⟩ := htest t ht s hs c p
  have hnorm : ‖v‖ ≤ K * ‖p‖ :=
    (velocity_norm_le_of_diameter Mesh[ht, hs, c] hR hdiam hx' v).trans
      (mul_le_mul_of_nonneg_left hv hK.le)
  let F := (stokesPressureForm Image[t, hs, c]
    (p : StokesPressure Image[t, hs, c])).comp
      (stokesQuadrilateralQ2VelocitySpace Mesh[ht, hs, c]).subtypeL
  have h : γ * ‖p‖ ^ 2 ≤ ‖F‖ * (K * ‖p‖) := by
    calc
      _ ≤ F v := hb
      _ ≤ ‖F v‖ := le_abs_self _
      _ ≤ ‖F‖ * ‖v‖ := F.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
  change γ / K * ‖p‖ ≤ ‖F‖
  have h' : (γ * ‖p‖) * ‖p‖ ≤ ((‖F‖ * K) * ‖p‖) := by
    simpa only [pow_two, mul_assoc] using h
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  exact le_of_mul_le_mul_right h' (lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp))

end
end ElmanSilvesterWathen.Chapter03
