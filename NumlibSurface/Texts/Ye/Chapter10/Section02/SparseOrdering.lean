/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max

/-!
# Ye, Section 10.2.1: Sparse elimination orderings

This module formalizes the minimum-degree and minimum local fill-in orderings of Section 10.2.1 of
[ye1997interior]. Eliminating a pivot makes its neighbors a clique and removes its incident edges.
The two greedy rules choose, among the remaining vertices, a pivot of least current degree or a
pivot whose elimination adds the fewest new edges; each ordering visits every vertex exactly once.
-/

namespace Ye

variable {V : Type*}

/-- **§10.2.1** of [ye1997interior]. Elimination connects the neighbors of the pivot
and removes all edges at the pivot. -/
def sparseEliminationGraph (G : SimpleGraph V) (p : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ≠ p ∧ v ≠ p ∧ (G.Adj u v ∨ G.Adj p u ∧ G.Adj p v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1,
    h.2.2.2.elim (fun hG ↦ Or.inl hG.symm) (fun hp ↦ Or.inr ⟨hp.2, hp.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The degree of a potential pivot in the graph on the remaining vertices. -/
noncomputable def activeEliminationDegree (G : SimpleGraph V) (S : Finset V) (p : V) : ℕ := by
  classical
  exact (S.filter (G.Adj p)).card

/-- The number of missing edges among the active neighbors of the pivot.
Each new edge occurs twice in the ordered-pair count. -/
noncomputable def activeEliminationFill (G : SimpleGraph V) (S : Finset V) (p : V) : ℕ := by
  classical
  exact (S.offDiag.filter (fun e ↦ G.Adj p e.1 ∧ G.Adj p e.2 ∧ ¬ G.Adj e.1 e.2)).card / 2

private noncomputable def greedyEliminationPivot (score : SimpleGraph V → Finset V → V → ℕ)
    (G : SimpleGraph V) (S : Finset V) (h : S.Nonempty) : V :=
  Classical.choose (Finset.exists_min_image S (score G S) h)

private theorem greedyEliminationPivot_spec (score : SimpleGraph V → Finset V → V → ℕ)
    (G : SimpleGraph V) (S : Finset V) (h : S.Nonempty) :
    greedyEliminationPivot score G S h ∈ S ∧ ∀ i ∈ S,
      score G S (greedyEliminationPivot score G S h) ≤ score G S i :=
  Classical.choose_spec (Finset.exists_min_image S (score G S) h)

private noncomputable def greedyEliminationOrdering [DecidableEq V]
    (score : SimpleGraph V → Finset V → V → ℕ) (G : SimpleGraph V) (S : Finset V) : List V :=
  if h : S.Nonempty then
    let v := greedyEliminationPivot score G S h
    v :: greedyEliminationOrdering score (sparseEliminationGraph G v) (S.erase v)
  else []
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem (greedyEliminationPivot_spec score G S h).1

private theorem greedyEliminationOrdering_spec [DecidableEq V]
    (score : SimpleGraph V → Finset V → V → ℕ) (G : SimpleGraph V) (S : Finset V) :
    (greedyEliminationOrdering score G S).toFinset = S ∧
      (greedyEliminationOrdering score G S).Nodup := by
  suffices h : ∀ k (H : SimpleGraph V) (T : Finset V), T.card = k →
    (greedyEliminationOrdering score H T).toFinset = T ∧
      (greedyEliminationOrdering score H T).Nodup from h S.card G S rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H T hcard
    by_cases hT : T.Nonempty
    · let v := greedyEliminationPivot score H T hT
      have hv : v ∈ T := (greedyEliminationPivot_spec score H T hT).1
      have hlt : (T.erase v).card < k := hcard ▸ Finset.card_erase_lt_of_mem hv
      let tail := greedyEliminationOrdering score (sparseEliminationGraph H v) (T.erase v)
      have ht : tail.toFinset = T.erase v ∧ tail.Nodup :=
        ih _ hlt (sparseEliminationGraph H v) (T.erase v) rfl
      have he : greedyEliminationOrdering score H T = v :: tail := by
        rw [greedyEliminationOrdering, dite_eq_left hT]
      rw [he]
      refine ⟨?_, List.nodup_cons.mpr ⟨?_, ht.2⟩⟩
      · rw [List.toFinset_cons, ht.1, Finset.insert_erase hv]
      · rw [← List.mem_toFinset, ht.1]
        exact Finset.notMem_erase _ _
    · have he : greedyEliminationOrdering score H T = [] := by
        rw [greedyEliminationOrdering, dite_eq_right hT]
      rw [he, Finset.not_nonempty_iff_eq_empty.mp hT]
      simp

/-- **§10.2.1** of [ye1997interior]. Repeatedly choose an active vertex of
least current degree and update the graph by eliminating it. Ties can use any minimizer. -/
noncomputable def minimumDegreeOrdering [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : List V :=
  greedyEliminationOrdering activeEliminationDegree G S

/-- **§10.2.1** of [ye1997interior]. Repeatedly choose an active vertex whose
elimination introduces the fewest new edges. Ties can use any minimizer. -/
noncomputable def minimumLocalFillOrdering [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : List V :=
  greedyEliminationOrdering activeEliminationFill G S

private theorem greedyEliminationOrdering_head_minimal [DecidableEq V]
    (score : SimpleGraph V → Finset V → V → ℕ) (G : SimpleGraph V) (S : Finset V)
    (hS : S.Nonempty) :
    ∃ p ∈ S, (greedyEliminationOrdering score G S).head? = some p ∧
      ∀ i ∈ S, score G S p ≤ score G S i := by
  let p := greedyEliminationPivot score G S hS
  have hp := greedyEliminationPivot_spec score G S hS
  refine ⟨p, hp.1, ?_, hp.2⟩
  rw [greedyEliminationOrdering, dite_eq_left hS]
  rfl

/-- The first pivot minimizes current degree among the active vertices. -/
theorem minimumDegreeOrdering_head_minimal [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (hS : S.Nonempty) :
    ∃ p ∈ S, (minimumDegreeOrdering G S).head? = some p ∧
      ∀ i ∈ S, activeEliminationDegree G S p ≤ activeEliminationDegree G S i :=
  greedyEliminationOrdering_head_minimal activeEliminationDegree G S hS

/-- The first pivot minimizes the number of new edges among the active vertices. -/
theorem minimumLocalFillOrdering_head_minimal [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (hS : S.Nonempty) :
    ∃ p ∈ S, (minimumLocalFillOrdering G S).head? = some p ∧
      ∀ i ∈ S, activeEliminationFill G S p ≤ activeEliminationFill G S i :=
  greedyEliminationOrdering_head_minimal activeEliminationFill G S hS

/-- The minimum-degree ordering visits each active vertex exactly once. -/
theorem minimumDegreeOrdering_spec [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    (minimumDegreeOrdering G S).toFinset = S ∧ (minimumDegreeOrdering G S).Nodup :=
  greedyEliminationOrdering_spec activeEliminationDegree G S

/-- The minimum-fill ordering visits each active vertex exactly once. -/
theorem minimumLocalFillOrdering_spec [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    (minimumLocalFillOrdering G S).toFinset = S ∧ (minimumLocalFillOrdering G S).Nodup :=
  greedyEliminationOrdering_spec activeEliminationFill G S

end Ye
