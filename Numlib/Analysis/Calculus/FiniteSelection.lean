/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous selections from finite families

Local active sets can only lose indices near a point. A continuous finite
selection of Lipschitz functions on a convex domain has their common
Lipschitz bound. This gives the local Lipschitz property of piecewise
continuously differentiable functions.
-/

open Set Filter Metric Topology
open scoped NNReal

section Topological

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pieces whose values agree with the selected value at $x$. -/
def activePieces (f : X → Y) (P : ι → X → Y) (x : X) : Set ι :=
  {i | f x = P i x}

/-- A continuous function on a domain that selects a value from the given family there.
Finiteness is imposed on the index type in the results using it. -/
def IsFiniteSelectionOn (f : X → Y) (P : ι → X → Y) (D : Set X) : Prop :=
  ContinuousOn f D ∧ ∀ x ∈ D, (activePieces f P x).Nonempty

variable [Finite ι] [T2Space Y] {f : X → Y} {P : ι → X → Y} {D : Set X} {a : X}

/-- Near a point of the domain, only pieces that are active at that point can be selected. -/
theorem IsFiniteSelectionOn.eventually_activePieces_subset (hf : IsFiniteSelectionOn f P D)
    (hp : ∀ i, ContinuousOn (P i) D) (ha : a ∈ D) :
    ∀ᶠ x in 𝓝[D] a, activePieces f P x ⊆ activePieces f P a := by
  change ∀ᶠ x in 𝓝[D] a, ∀ i, f x = P i x → f a = P i a
  refine Filter.eventually_all.mpr fun i ↦ ?_
  by_cases hi : f a = P i a
  · exact Eventually.of_forall fun _ _ ↦ hi
  · have hne : ∀ᶠ x in 𝓝[D] a, f x ≠ P i x :=
      (((hf.1 a ha).prodMk (hp i a ha)).tendsto.eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
          (show (f a, P i a) ∈ {p : Y × Y | p.1 ≠ p.2} from hi)))
    exact hne.mono fun _ h he ↦ (h he).elim

end Topological

section Normed

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [Finite ι] {f : E → F} {P : ι → E → F} {D : Set E}

/-- A continuous finite selection of Lipschitz functions on a convex domain
has the same common Lipschitz bound. -/
theorem IsFiniteSelectionOn.lipschitzOnWith (hf : IsFiniteSelectionOn f P D)
    (hD : Convex ℝ D) {K : ℝ≥0} (hK : ∀ i, LipschitzOnWith K (P i) D) :
    LipschitzOnWith K f D := by
  have hlocal (x : E) (hx : x ∈ D) :
      ∀ᶠ y in 𝓝 x, y ∈ D → dist (f x) (f y) ≤ (K : ℝ) * dist x y := by
    rw [← eventually_nhdsWithin_iff]
    filter_upwards [hf.eventually_activePieces_subset (fun i ↦ (hK i).continuousOn) hx,
      self_mem_nhdsWithin] with y hactive hy
    obtain ⟨i, hi⟩ := hf.2 y hy
    have hix := hactive hi
    change f x = P i x at hix
    change f y = P i y at hi
    rw [hix, hi]
    exact (hK i).dist_le_mul x hx y hy
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  let g : ℝ → E := fun t ↦ x + t • (y - x)
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = x := by simp [g]
  have hg1 : g 1 = y := by simp [g]
  have hseg : MapsTo g (Icc (0 : ℝ) 1) D := by
    intro t ht
    have he : g t = (1 - t) • x + t • y := by dsimp [g]; module
    rw [he]
    exact hD hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hgdist (t u : ℝ) : dist (g t) (g u) = |u - t| * dist x y := by
    rw [dist_comm (g t), dist_eq_norm, dist_comm x, dist_eq_norm]
    have he : g u - g t = (u - t) • (y - x) := by dsimp [g]; module
    rw [he, norm_smul, Real.norm_eq_abs]
  let T := {t : ℝ | dist (f x) (f (g t)) ≤ K * t * dist x y}
  have hfg : ContinuousOn (fun t ↦ dist (f x) (f (g t))) (Icc (0 : ℝ) 1) :=
    fun t ht ↦ tendsto_const_nhds.dist ((hf.1.comp hg.continuousOn hseg t ht).tendsto)
  have hT : IsClosed (T ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le hfg
      (show ContinuousOn (fun t : ℝ ↦ (K : ℝ) * t * dist x y) (Icc 0 1) by fun_prop)
  have h0 : 0 ∈ T := by simp [T, hg0]
  have h1 : (1 : ℝ) ∈ T := by
    refine hT.mem_of_ge_of_forall_exists_gt h0 zero_le_one ?_
    intro t ht
    have htD : g t ∈ D := hseg ⟨ht.2.1, ht.2.2.le⟩
    have hev :
        ∀ᶠ u in 𝓝[>] t, g u ∈ D → dist (f (g t)) (f (g u)) ≤ K * dist (g t) (g u) :=
      ((hg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).eventually (hlocal (g t) htD)
    have hnear : ∀ᶠ u in 𝓝[>] t, u ∈ Ioo t 1 := Ioo_mem_nhdsGT ht.2.2
    obtain ⟨u, hu, hub⟩ := (hnear.and hev).exists
    have hub' := hub (hseg ⟨ht.2.1.trans hu.1.le, hu.2.le⟩)
    rw [hgdist, abs_of_nonneg (sub_nonneg.mpr hu.1.le)] at hub'
    have htT : dist (f x) (f (g t)) ≤ (K : ℝ) * t * dist x y := ht.1
    refine ⟨u, ?_, hu.1, hu.2.le⟩
    change dist (f x) (f (g u)) ≤ (K : ℝ) * u * dist x y
    calc
      _ ≤ dist (f x) (f (g t)) + dist (f (g t)) (f (g u)) := dist_triangle _ _ _
      _ ≤ (K : ℝ) * t * dist x y + (K : ℝ) * ((u - t) * dist x y) := add_le_add htT hub'
      _ = _ := by ring
  simpa only [T, mem_ofPred_eq, hg1, mul_one] using h1

variable [NormedSpace ℝ F]

/-- A continuous finite selection whose specified pieces are continuously differentiable
on its domain. -/
def IsPiecewiseC1WithOn (f : E → F) (P : ι → E → F) (D : Set E) : Prop :=
  IsFiniteSelectionOn f P D ∧ ∀ i, ContDiffOn ℝ 1 (P i) D

/-- A continuous piecewise smooth map is locally Lipschitz at every point of an open domain. -/
theorem IsPiecewiseC1WithOn.exists_lipschitzOnWith {a : E}
    (hf : IsPiecewiseC1WithOn f P D) (hD : IsOpen D) (ha : a ∈ D) :
    ∃ r > 0, ball a r ⊆ D ∧ ∃ K : ℝ≥0, LipschitzOnWith K f (ball a r) := by
  classical
  let := Fintype.ofFinite ι
  have hl (i : ι) : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 a, LipschitzOnWith K (P i) U :=
    ((hf.2 i a ha).contDiffAt (hD.mem_nhds ha)).exists_lipschitzOnWith
  choose K U hU hKU using hl
  have hall : ∀ᶠ x in 𝓝 a, ∀ i, x ∈ U i := Filter.eventually_all.mpr hU
  have hcommon : (D ∩ ⋂ i, U i) ∈ 𝓝 a :=
    inter_mem (hD.mem_nhds ha) (hall.mono fun _ hx ↦ mem_iInter.mpr hx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hcommon
  have hballD : ball a r ⊆ D := hball.trans inter_subset_left
  have hsel : IsFiniteSelectionOn f P (ball a r) :=
    ⟨hf.1.1.mono hballD, fun x hx ↦ hf.1.2 x (hballD hx)⟩
  let K' : ℝ≥0 := Finset.univ.sup K
  refine ⟨r, hr, hballD, K', hsel.lipschitzOnWith (convex_ball _ _) fun i ↦ ?_⟩
  have hballU : ball a r ⊆ U i := fun x hx ↦ mem_iInter.mp (hball hx).2 i
  exact ((hKU i).weaken (Finset.le_sup (Finset.mem_univ i))).mono hballU

end Normed
