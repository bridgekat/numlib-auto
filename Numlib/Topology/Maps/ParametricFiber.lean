/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Hausdorff

/-!
# Local transport of compact fibers
-/

open Filter Set Topology

namespace ParametricFiber

variable {P X Y : Type*} {K : Set X} {F : P × X → Y} {q : P → Y} {a : P}

/-- The points of the fixed state set solving the equation at one parameter. -/
def fiber (K : Set X) (F : P × X → Y) (q : P → Y) (t : P) : Set X :=
  {x ∈ K | F (t, x) = q t}

variable [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]

/-- Locally unique continuous solution branches from a finite compact fiber
give a bijection with every sufficiently nearby fiber. Compactness excludes
solutions that are outside the local branch neighborhoods. -/
theorem exists_eventually_bijOn (hK : IsCompact K)
    (hF : ∀ x ∈ K, ContinuousAt F (a, x)) (hq : ContinuousAt q a)
    (hfin : (fiber K F q a).Finite)
    (hbranch : ∀ x ∈ fiber K F q a, ∃ b : P → X, Tendsto b (𝓝 a) (𝓝 x) ∧
      (∀ᶠ t in 𝓝 a, b t ∈ fiber K F q t) ∧
      ∀ᶠ z : P × X in 𝓝 (a, x), F z = q z.1 → b z.1 = z.2) :
    ∃ b : X → P → X, (∀ x ∈ fiber K F q a, Tendsto (b x) (𝓝 a) (𝓝 x)) ∧
      ∀ᶠ t in 𝓝 a, BijOn (fun x ↦ b x t) (fiber K F q a) (fiber K F q t) := by
  classical
  let A := fiber K F q a
  let : Finite A := hfin.to_subtype
  choose b hb hsol hloc using hbranch
  let φ (x : X) (t : P) := if hx : x ∈ A then b x hx t else x
  have hφ (x : X) (hx : x ∈ A) : Tendsto (φ x) (𝓝 a) (𝓝 x) := by
    simpa only [φ, dite_eq_left hx] using hb x hx
  have hφsol (x : X) (hx : x ∈ A) : ∀ᶠ t in 𝓝 a, φ x t ∈ fiber K F q t := by
    simpa only [φ, dite_eq_left hx] using hsol x hx
  have hφloc (x : X) (hx : x ∈ A) :
      ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
        ∀ᶠ t in 𝓝 a, ∀ y ∈ W, F (t, y) = q t → φ x t = y := by
    have h := hloc x hx
    rw [nhds_prod_eq] at h
    obtain ⟨S, hS, T, hT, hp⟩ := Filter.mem_prod_iff.mp h
    obtain ⟨W, hWT, hWo, hxW⟩ := mem_nhds_iff.mp hT
    have hS' : ∀ᶠ t in 𝓝 a, t ∈ S := hS
    refine ⟨W, hWo, hxW, hS'.mono fun t ht y hy he ↦ ?_⟩
    exact (dite_eq_left hx).trans (hp (show (t, y) ∈ S ×ˢ T from ⟨ht, hWT hy⟩) he)
  choose W hWo hWx hWloc using hφloc
  obtain ⟨D, hD, hd⟩ := hfin.t2_separation
  let V (x : X) (hx : x ∈ A) := W x hx ∩ D x
  have hV (x : X) (hx : x ∈ A) : V x hx ∈ 𝓝 x :=
    ((hWo x hx).inter (hD x).2).mem_nhds ⟨hWx x hx, (hD x).1⟩
  have hcover : ∀ᶠ t in 𝓝 a, ∀ y ∈ K, F (t, y) = q t → ∃ x, ∃ hx : x ∈ A, y ∈ V x hx := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    by_cases hya : y ∈ A
    · have hproj : ContinuousAt (Prod.snd : P × X → X) (a, y) :=
        continuous_snd.continuousAt
      have hnear : ∀ᶠ z : P × X in 𝓝 (a, y), z.2 ∈ V y hya :=
        hproj.preimage_mem_nhds (hV y hya)
      exact hnear.mono fun _ hz _ ↦ ⟨y, hya, hz⟩
    · have hn : F (a, y) ≠ q a := fun he ↦ hya ⟨hy, he⟩
      have hqc : ContinuousAt (fun z : P × X ↦ q z.1) (a, y) :=
        hq.comp continuous_fst.continuousAt
      exact ((hF y hy).ne_iff_eventually_ne hqc |>.mp hn).mono
        fun _ hz he ↦ (hz he).elim
  have hsol' : ∀ᶠ t in 𝓝 a, ∀ x ∈ A, φ x t ∈ fiber K F q t :=
    hfin.eventually_all.mpr hφsol
  have hnear : ∀ᶠ t in 𝓝 a, ∀ x, ∀ hx : x ∈ A, φ x t ∈ V x hx := by
    have h (x : X) (hx : x ∈ A) : ∀ᶠ t in 𝓝 a, φ x t ∈ V x hx := hφ x hx (hV x hx)
    exact (eventually_all.mpr fun x : A ↦ h x x.2).mono
      fun _ ht x hx ↦ ht ⟨x, hx⟩
  have huniq : ∀ᶠ t in 𝓝 a, ∀ x, ∀ hx : x ∈ A, ∀ y ∈ V x hx, F (t, y) = q t → φ x t = y := by
    have h (x : A) := hWloc x x.2
    exact (eventually_all.mpr h).mono fun _ ht x hx y hy he ↦ ht ⟨x, hx⟩ y hy.1 he
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hcover, hsol', hnear, huniq] with t hc hs hn hu
  refine ⟨hs, fun x hx y hy he ↦ ?_, ?_⟩
  · by_contra hxy
    have he' : φ x t = φ y t := he
    exact disjoint_left.mp (hd hx hy hxy) (hn x hx).2 (he'.symm ▸ (hn y hy).2)
  · rintro y ⟨hyK, hy⟩
    obtain ⟨x, hx, hxy⟩ := hc y hyK hy
    exact ⟨x, hx, hu x hx y hxy hy⟩

/-- A finite fiber sum is unchanged near a parameter if each branch is
locally unique and the weight is locally constant at every base root. -/
theorem eventually_finsum_eq {M : Type*} [AddCommMonoid M] (w : P × X → M) (hK : IsCompact K)
    (hF : ∀ x ∈ K, ContinuousAt F (a, x)) (hq : ContinuousAt q a)
    (hfin : (fiber K F q a).Finite)
    (hbranch : ∀ x ∈ fiber K F q a, ∃ b : P → X, Tendsto b (𝓝 a) (𝓝 x) ∧
      (∀ᶠ t in 𝓝 a, b t ∈ fiber K F q t) ∧
      ∀ᶠ z : P × X in 𝓝 (a, x), F z = q z.1 → b z.1 = z.2)
    (hw : ∀ x ∈ fiber K F q a, ∀ᶠ z : P × X in 𝓝 (a, x), w z = w (a, x)) :
    ∀ᶠ t in 𝓝 a, (∑ᶠ x ∈ fiber K F q t, w (t, x)) = ∑ᶠ x ∈ fiber K F q a, w (a, x) := by
  classical
  obtain ⟨b, hb, hbij⟩ := exists_eventually_bijOn hK hF hq hfin hbranch
  have hweight : ∀ᶠ t in 𝓝 a, ∀ x ∈ fiber K F q a, w (t, b x t) = w (a, x) :=
    hfin.eventually_all.mpr fun x hx ↦ (tendsto_id.prodMk_nhds (hb x hx)).eventually (hw x hx)
  filter_upwards [hbij, hweight] with t ht hwt
  have hft : (fiber K F q t).Finite := (hfin.image fun x ↦ b x t).subset ht.surjOn
  rw [finsum_mem_eq_finite_toFinset_sum _ hft, finsum_mem_eq_finite_toFinset_sum _ hfin]
  symm
  apply Finset.sum_bij (fun x _ ↦ b x t)
  · exact fun x hx ↦ hft.mem_toFinset.mpr (ht.mapsTo (hfin.mem_toFinset.mp hx))
  · exact fun _ hx _ hy he ↦ ht.injOn (hfin.mem_toFinset.mp hx) (hfin.mem_toFinset.mp hy) he
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := ht.surjOn (hft.mem_toFinset.mp hy)
    exact ⟨x, hfin.mem_toFinset.mpr hx, rfl⟩
  · exact fun x hx ↦ (hwt x (hfin.mem_toFinset.mp hx)).symm

end ParametricFiber
