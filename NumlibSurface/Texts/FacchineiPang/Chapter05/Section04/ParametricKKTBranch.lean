/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.LICQMultiplierReconstruction
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.LICQParametricBranch

/-!
# The primal-dual KKT branch under LICQ and SCOC
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter05

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "M" => EuclideanSpace ℝ ι

/-- **Theorem 5.4.15(a)** of [facchinei2003finite]. Under LICQ and SCOC the
local piecewise C¹ KKT branch is unique throughout a primal neighborhood
with unrestricted multiplier coordinates. -/
theorem theorem_5_4_15_a
    {F : E × P → E} {g : ι → E × P → ℝ} {x : E} {p₀ : P} {ell : M}
    (hF : ContDiffAt ℝ 1 F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hK : IsShiftedParametricKKT F g (0, p₀) (x, ell))
    (hind : LinearIndependent ℝ (fun i : {i // g i (x, p₀) = 0} =>
      partialGradient (g i) (x, p₀)))
    (hscoc : HasStrongCoherentOrientation {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀))
      (parametricLagrangianPrimalJacobian F g (x, p₀))) :
    ∃ (z : P → E × M) (N : Set E) (W : Set P) (k : ℕ) (B : Fin k → P → E × M),
      IsOpen N ∧ x ∈ N ∧ IsOpen W ∧ p₀ ∈ W ∧ z p₀ = (x, ell) ∧
      IsPiecewiseC1WithOn z B W ∧ ∀ p ∈ W, (z p).1 ∈ N ∧
        ∀ s : E × M, s.1 ∈ N → (IsShiftedParametricKKT F g (0, p) s ↔ s = z p) := by
  classical
  obtain ⟨v, S, k, C, hS, hS₀, hv₀, hvPC, hvK, hvUniq⟩ :=
    exists_piecewiseC1_shifted_parametric_kkt_of_licq_scoc_local hF hg hK hind hscoc
  let J := Finset.univ.filter (fun i => g i (x, p₀) = 0)
  let jToActive (i : J) : {i // g i (x, p₀) = 0} := ⟨i, (Finset.mem_filter.mp i.2).2⟩
  have hindJ : LinearIndependent ℝ (fun i : J => partialGradient (g i) (x, p₀)) :=
    hind.comp jToActive fun i j he =>
      Subtype.ext (congrArg (fun a : {i // g i (x, p₀) = 0} => a.val) he)
  have hslack (i : ι) (hi : i ∉ J) : g i (x, p₀) < 0 :=
    lt_of_le_of_ne (hK.2 i).2.1 (fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
  obtain ⟨l, hl, hrec⟩ := theorem_5_4_15_smooth_multiplier_reconstruction J hF hg hslack hindJ
  let L (q : E × P) : M := WithLp.toLp 2 (fun i => if hi : i ∈ J then l q ⟨i, hi⟩ else 0)
  have hL : ContinuousAt L (x, p₀) := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : ι => ℝ)).continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    by_cases hi : i ∈ J
    · have he : (fun q : E × P => if hj : i ∈ J then l q ⟨i, hj⟩ else 0) =
          (fun w : EuclideanSpace ℝ J => w ⟨i, hi⟩) ∘ l :=
        funext fun q => dite_eq_left hi
      rw [he]
      exact (PiLp.continuous_apply 2 (fun _ : J => ℝ) ⟨i, hi⟩).continuousAt.comp hl.continuousAt
    · simp only [dite_eq_right hi]
      exact continuousAt_const
  have hrec' : ∀ᶠ q in 𝓝 (x, p₀), ∀ μ : M,
      IsShiftedParametricKKT F g (0, q.2) (q.1, μ) → L q = μ := by
    filter_upwards [hrec] with q hq
    intro μ hμ
    have hh := hq μ (fun i => (hμ.2 i).2.2) hμ.1
    apply PiLp.ext
    intro i
    change (if hi : i ∈ J then l q ⟨i, hi⟩ else 0) = μ i
    split_ifs with hi
    · exact hh.1 ⟨i, hi⟩
    · exact (hh.2 i hi).symm
  have hL₀ : L (x, p₀) = ell := hrec'.self_of_nhds ell hK
  let j (p : P) : E × P := (0, p)
  let z (p : P) := v (j p)
  let T (q : E × P) : (E × P) × (E × M) := (j q.2, (q.1, L q))
  have hj : ContDiff ℝ 1 j := contDiff_const.prodMk contDiff_id
  have hT : Tendsto T (𝓝 (x, p₀)) (𝓝 ((0, p₀), (x, ell))) := by
    have hc : ContinuousAt T (x, p₀) :=
      (hj.continuous.continuousAt.comp continuous_snd.continuousAt).prodMk
        (continuous_fst.continuousAt.prodMk hL)
    simpa only [T, j, hL₀] using hc.tendsto
  have hnear : ∀ᶠ q in 𝓝 (x, p₀), ∀ μ : M,
      IsShiftedParametricKKT F g (0, q.2) (q.1, μ) → (q.1, μ) = z q.2 := by
    filter_upwards [hrec', hT.eventually hvUniq] with q hq hr
    intro μ hμ
    have he := hq μ hμ
    rw [← he] at hμ ⊢
    exact hr.mp hμ
  obtain ⟨N₀, hN₀, W₀, hW₀, hprod⟩ := mem_nhds_prod_iff.mp hnear
  let N := interior N₀
  have hxN : x ∈ N := mem_interior_iff_mem_nhds.mpr hN₀
  have hKnear : ∀ᶠ p in 𝓝 p₀, IsShiftedParametricKKT F g (0, p) (z p) :=
    hj.continuous.continuousAt.tendsto.eventually hvK
  have hz₀ : z p₀ = (x, ell) := hv₀
  have hcont : ContinuousAt z p₀ :=
    ((hvPC.1.1 _ hS₀).continuousAt (hS.mem_nhds hS₀)).comp hj.continuous.continuousAt
  have hzN : ∀ᶠ p in 𝓝 p₀, (z p).1 ∈ N :=
    hcont.fst.tendsto.eventually (by rw [hz₀]; exact isOpen_interior.mem_nhds hxN)
  let W := interior {p | p ∈ W₀ ∧ j p ∈ S ∧ (z p).1 ∈ N ∧
    IsShiftedParametricKKT F g (0, p) (z p)}
  have hW₀' : ∀ᶠ p in 𝓝 p₀, p ∈ W₀ := hW₀
  have hpW : p₀ ∈ W := mem_interior_iff_mem_nhds.mpr
    (hW₀'.and ((hj.continuous.continuousAt.tendsto.eventually (hS.mem_nhds hS₀)).and
      (hzN.and hKnear)))
  have hW (p : P) (hp : p ∈ W) : p ∈ W₀ ∧ j p ∈ S ∧ (z p).1 ∈ N ∧
      IsShiftedParametricKKT F g (0, p) (z p) := interior_subset hp
  have hjW : MapsTo j W S := fun p hp => (hW p hp).2.1
  refine ⟨z, N, W, k, fun i p => C i (j p), isOpen_interior, hxN, isOpen_interior, hpW, hz₀,
    ?_, ?_⟩
  · exact ⟨⟨hvPC.1.1.comp hj.continuous.continuousOn hjW,
      fun p hp => hvPC.1.2 _ (hjW hp)⟩, fun i => (hvPC.2 i).comp hj.contDiffOn hjW⟩
  · intro p hp
    obtain ⟨hp₀, _, hz, hk⟩ := hW p hp
    refine ⟨hz, fun s hs => ⟨?_, fun he => he.symm ▸ hk⟩⟩
    have hh := hprod (show (s.1, p) ∈ N₀ ×ˢ W₀ from ⟨interior_subset hs, hp₀⟩)
    exact hh s.2

end FacchineiPang.Chapter05
