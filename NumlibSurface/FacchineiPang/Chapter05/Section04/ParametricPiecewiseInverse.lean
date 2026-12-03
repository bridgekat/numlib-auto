/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.PiecewiseInverse
import Numlib.Analysis.Calculus.FiniteSelection.Composition
import Numlib.Analysis.Variational.Inequality.Projection
import Numlib.Optimization.Constrained.LICQMultiplierReconstruction
import Numlib.Topology.Degree.InvarianceOfDomain
import Numlib.Topology.LocalHomeomorphism.Parametric

/-!
# Local parametric solution branches from uniform normal-map bounds
-/

open Filter Metric Set Topology
open scoped NNReal Topology

namespace FacchineiPang.Chapter05

variable {n m k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => EuclideanSpace ℝ (Fin m)
local notation "Q" => E × M
local notation "V" => EuclideanSpace ℝ (Fin n ⊕ Fin m)
local notation "V₂" => EuclideanSpace ℝ ((Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m))

private theorem isOpen_image_prod_of_injOn (d : BrouwerDegree V) (d₂ : BrouwerDegree V₂)
    {f : Q → Q} {S : Set Q} (hS : IsOpen S) (hf : ContinuousOn f S) (hi : InjOn f S) :
    IsOpen (f '' S) := by
  let e : V ≃L[ℝ] Q := EuclideanSpace.sumEquivProd
  let T := e ⁻¹' S
  let F (x : V) := e.symm (f (e x))
  have hT : IsOpen T := hS.preimage e.continuous
  have hF : ContinuousOn F T := e.symm.continuous.comp_continuousOn
    (hf.comp e.continuous.continuousOn (fun _ hx => hx))
  have hI : InjOn F T := fun x hx y hy hxy => e.injective (hi hx hy (e.symm.injective hxy))
  have he : f '' S = e.symm ⁻¹' (F '' T) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.symm x, by simpa [T], by simp [F]⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨e x, hx, by simpa [F] using congrArg e hxy⟩
  rw [he]
  exact (d.isOpen_image_of_injOn_of_product_degree d₂ hT hF hI).preimage e.symm.continuous

/-- A corrected form of **Theorem 5.4.6** of [facchinei2003finite]. A uniform
inverse Lipschitz estimate for the nearby normal maps gives the locally unique
piecewise `C¹` solution branch when the parametric projector is piecewise `C¹`. -/
theorem theorem_5_4_6_of_uniform_normal_inverse_bound (d : BrouwerDegree V) (d₂ : BrouwerDegree V₂)
    {K : M → Set E} {F : Q → E} {x : E} {p₀ : M}
    (hne : ∀ p, (K p).Nonempty) (hcl : ∀ p, IsClosed (K p)) (hc : ∀ p, Convex ℝ (K p))
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K p₀) x)
    (hF : ContDiffAt ℝ 1 F (x, p₀))
    {U : Set Q} (hU : IsOpen U) (hqU : (x - F (x, p₀), p₀) ∈ U)
    {P : Fin k → Q → E}
    (hpc : IsPiecewiseC1WithOn (fun q : Q => bestApprox (K q.2) q.1) P U)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {L : ℝ≥0}
    (hInv : ∀ p ∈ ball p₀ s, ∀ z ∈ ball (x - F (x, p₀)) r,
      ∀ w ∈ ball (x - F (x, p₀)) r, dist z w ≤ (L : ℝ) *
        dist (variationalInequalityNormalMap (K p) (fun y => F (y, p)) z)
          (variationalInequalityNormalMap (K p) (fun y => F (y, p)) w)) :
    ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ ∃ W : Set M, IsOpen W ∧ p₀ ∈ W ∧
      ∃ (u : M → E) (l : ℕ) (R : Fin l → M → E), u p₀ = x ∧ IsPiecewiseC1WithOn u R W ∧
        ∀ p ∈ W, u p ∈ N ∧ IsVariationalInequalitySolution (fun v => F (v, p)) 0 0 (K p) (u p) ∧
          ∀ y ∈ N, IsVariationalInequalitySolution (fun v => F (v, p)) 0 0 (K p) y → y = u p := by
  classical
  let z₀ := x - F (x, p₀)
  let q₀ : Q := (z₀, p₀)
  let proj (q : Q) := bestApprox (K q.2) q.1
  let normal (q : Q) := variationalInequalityNormalMap (K q.2) (fun y => F (y, q.2)) q.1
  let Γ (q : Q) : Q := (normal q, q.2)
  let input (q : Q) : Q := (q.1 - F q, q.2)
  let target (p : M) : Q := (0, p)
  have hproj (p : M) (y : E)
      (hy : IsVariationalInequalitySolution (fun v => F (v, p)) 0 0 (K p) y) :
      proj (input (y, p)) = y := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero (hne p) (hcl p) (hc p)).mp hy)).symm
  have htarget (p : M) (y : E)
      (hy : IsVariationalInequalitySolution (fun v => F (v, p)) 0 0 (K p) y) :
      Γ (input (y, p)) = target p := by
    refine Prod.ext ?_ ?_
    · change F (proj (input (y, p)), p) + (y - F (y, p)) - proj (input (y, p)) = 0
      rw [hproj p y hy]
      abel
    · rfl
  have hxP : proj q₀ = x := hproj p₀ x hx
  have hq₀ : Γ q₀ = target p₀ := htarget p₀ x hx
  let H (w : E × Q) : Q := (F (w.1, w.2.2) + w.2.1 - w.1, w.2.2)
  have hH : ContDiffAt ℝ 1 H (proj q₀, q₀) := by
    rw [hxP]
    have harg : ContDiffAt ℝ 1 (fun w : E × Q => (w.1, w.2.2)) (x, q₀) :=
      contDiffAt_fst.prodMk contDiffAt_snd.snd
    exact (((hF.comp (x, q₀) harg).add contDiffAt_snd.fst).sub contDiffAt_fst).prodMk
      contDiffAt_snd.snd
  obtain ⟨D, hDU, hD, hqD, hΓ⟩ := Constrained.IsPiecewiseC1WithOn.exists_comp_prod_near
    hU hqU hpc hH
  obtain ⟨ρ, hρ, hball, C, hLip⟩ := hΓ.exists_lipschitzOnWith hD hqD
  let δ := min ρ (min r s)
  have hδ : 0 < δ := lt_min hρ (lt_min hr hs)
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδr : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hδs : δ ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ball z₀ δ ×ˢ ball p₀ δ ⊆ ball q₀ ρ := by
    intro q hq
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hq.1).trans_le hδρ, (mem_ball.mp hq.2).trans_le hδρ⟩
  have hΓinv : IsLocallyLipschitzHomeomorphAtOn D Γ q₀ :=
    isLocallyLipschitzHomeomorphAtOn_prod_of_uniform_slice_inverse_bound hδ hδ (hsub.trans hball)
      (hLip.mono hsub) (fun p hp y hy w hw => hInv p (ball_subset_ball hδs hp) y
        (ball_subset_ball hδr hy) w (ball_subset_ball hδr hw))
  have hOpen {S : Set Q} {A B : ℝ≥0} (hS : IsOpen S) (hL : LipschitzOnWith A Γ S)
      (hB : AntilipschitzWith B (fun q : S => Γ q)) : IsOpen (Γ '' S) :=
    isOpen_image_prod_of_injOn d d₂ hS hL.continuousOn (fun y hy z hz he =>
      congrArg Subtype.val (hB.injective (show Γ (⟨y, hy⟩ : S) = Γ (⟨z, hz⟩ : S) from he)))
  obtain ⟨D₀, hD₀D, hD₀, hqD₀, O, hO, hqO, G, B, _, _, hGmem, ⟨hLeft, hRight⟩, _, hGpc⟩ :=
    hΓ.exists_piecewiseC1_local_inverse hD hqD hΓinv hOpen
  let W₀ := target ⁻¹' O
  have ht : ContDiff ℝ 1 target := contDiff_const.prodMk contDiff_id
  have hW₀ : IsOpen W₀ := hO.preimage ht.continuous
  have hpW₀ : p₀ ∈ W₀ := by
    change target p₀ ∈ O
    rw [← hq₀]
    exact hqO
  let g := G ∘ target
  have hgp₀ : g p₀ = q₀ := by
    change G (target p₀) = q₀
    rw [← hq₀]
    exact hLeft hqD₀
  have hgPC : IsPiecewiseC1WithOn g (fun i => B i ∘ target) W₀ := by
    refine ⟨⟨hGpc.1.1.comp ht.continuous.continuousOn (fun _ hp => hp), ?_⟩, ?_⟩
    · intro p hp
      exact hGpc.1.2 (target p) hp
    · intro i
      exact (hGpc.2 i).comp ht.contDiffOn fun _ hp => hp
  have hprojg : proj (g p₀) = x := by rw [hgp₀, hxP]
  have hgpU : g p₀ ∈ U := by rw [hgp₀]; exact hqU
  let u := proj ∘ g
  obtain ⟨W₁, hW₁W₀, hW₁, hpW₁, huPC⟩ := hpc.exists_comp_near hgPC hU hW₀ hpW₀ hgpU
  have hu₀ : u p₀ = x := hprojg
  have huVI (p : M) (hp : p ∈ W₀) :
      IsVariationalInequalitySolution (fun v => F (v, p)) 0 0 (K p) (u p) := by
    have h := hRight (show target p ∈ O from hp)
    change Γ (g p) = target p at h
    have he : (g p).2 = p := congrArg Prod.snd h
    have hn : variationalInequalityNormalMap (K p) (fun v => F (v, p)) (g p).1 = 0 := by
      have hf : normal (g p) = 0 := congrArg Prod.fst h
      simpa only [normal, he] using hf
    have hsol := ((variationalInequalityNormalMap_eq_zero_iff (hne p) (hcl p) (hc p)).mp hn).1
    simpa only [u, Function.comp_apply, proj, he] using hsol
  have hinp : ContinuousAt input (x, p₀) :=
    (continuousAt_fst.sub hF.continuousAt).prodMk continuousAt_snd
  obtain ⟨N₀, hN₀, W₂, hW₂, hin⟩ := mem_nhds_prod_iff.mp
    (hinp.eventually (hD₀.mem_nhds hqD₀))
  let N := interior N₀
  have hxN : x ∈ N := mem_interior_iff_mem_nhds.mpr hN₀
  let W := (W₁ ∩ u ⁻¹' N) ∩ interior W₂
  have hW : IsOpen W := (huPC.1.1.isOpen_inter_preimage hW₁ isOpen_interior).inter isOpen_interior
  have hpW : p₀ ∈ W := by
    refine ⟨⟨hpW₁, ?_⟩, mem_interior_iff_mem_nhds.mpr hW₂⟩
    change u p₀ ∈ N
    rwa [hu₀]
  let I := Fin k × activePieces g (fun i => B i ∘ target) p₀
  let := Fintype.ofFinite I
  let e := Fintype.equivFin I
  refine ⟨N, isOpen_interior, hxN, W, hW, hpW, u, _,
    fun i => (fun j => P j.1 ∘ (B j.2 ∘ target)) (e.symm i), hu₀, ?_, ?_⟩
  · refine ⟨⟨huPC.1.1.mono (fun _ hp => hp.1.1), ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨i, hi⟩ := huPC.1.2 p hp.1.1
      refine ⟨e i, ?_⟩
      change u p = (P (e.symm (e i)).1 ∘ (B (e.symm (e i)).2 ∘ target)) p
      rw [Equiv.symm_apply_apply]
      exact hi
    · intro i
      exact (huPC.2 (e.symm i)).mono fun _ hp => hp.1.1
  · intro p hp
    have hp₀ := hW₁W₀ hp.1.1
    refine ⟨hp.1.2, huVI p hp₀, fun y hy hsol => ?_⟩
    have hinD : input (y, p) ∈ D₀ := hin ⟨interior_subset hy, interior_subset hp.2⟩
    have he := hLeft hinD
    change G (Γ (input (y, p))) = input (y, p) at he
    rw [htarget p y hsol] at he
    change g p = input (y, p) at he
    change y = proj (g p)
    rw [he, hproj p y hsol]

end FacchineiPang.Chapter05
