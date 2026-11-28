import Mathlib

/-!
# The prime-count case of Erdős 634

The declaration uses the tiling conventions of the LeftToSolve statement
registered by @adammcarter. Koa Okano contributed the translation with OpenAI Codex.
-/

namespace PrizeFormalizations.Erdos634

open scoped Congruent
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Triangle := Affine.Triangle ℝ Plane

def IsCuttable (n : ℕ) (target : Triangle) : Prop :=
  ∃ tiles : Fin n → Triangle,
    (∀ i j, (tiles i).points ≅ (tiles j).points) ∧
    Pairwise (fun i j => Disjoint (tiles i).interior (tiles j).interior) ∧
    ⋃ i, (tiles i).closedInterior = target.closedInterior

def HasCongruentTriangleCut (n : ℕ) : Prop := ∃ target, IsCuttable n target

def Statement : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → 3 < p → ¬ HasCongruentTriangleCut p

/-- Interior points of the convex hull have strictly positive barycentric
coordinates. Because the other coordinates are positive as well, each is less than one. -/
theorem topologicalInterior_subset (t : Triangle) :
    interior (convexHull ℝ (Set.range t.points)) ⊆ t.interior := by
  classical
  let b : AffineBasis (Fin 3) ℝ Plane :=
    ⟨t.points, t.independent, t.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  intro p hp
  change p ∈ interior (convexHull ℝ (Set.range b)) at hp
  rw [b.interior_convexHull] at hp
  change ∀ i, 0 < b.coord i p at hp
  let w := fun i => b.coord i p
  have sum : ∑ i, w i = 1 := b.sum_coord_apply_eq_one p
  have value : (Finset.univ.affineCombination ℝ t.points w) = p :=
    b.affineCombination_coord_eq_self p
  rw [← value]
  apply (Affine.Simplex.affineCombination_mem_interior_iff sum).2
  have total : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three,add_assoc] using sum
  have h0 : 0 < w 0 := hp 0
  have h1 : 0 < w 1 := hp 1
  have h2 : 0 < w 2 := hp 2
  intro i
  refine ⟨hp i,?_⟩
  fin_cases i
  · change w 0 < 1
    linarith
  · change w 1 < 1
    linarith
  · change w 2 < 1
    linarith

/-- The simplex interior is also contained in the ordinary interior of its
convex hull. Full dimension supplies an affine basis, whose coordinate
half-spaces describe that ordinary interior. -/
theorem simplexInterior_subset (t : Triangle) :
    t.interior ⊆ interior (convexHull ℝ (Set.range t.points)) := by
  classical
  let b : AffineBasis (Fin 3) ℝ Plane :=
    ⟨t.points,t.independent,t.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  intro p hp
  let w := fun i => b.coord i p
  have sum : ∑ i, w i = 1 := b.sum_coord_apply_eq_one p
  have value : Finset.univ.affineCombination ℝ t.points w = p := b.affineCombination_coord_eq_self p
  rw [← value] at hp
  have positive := (Affine.Simplex.affineCombination_mem_interior_iff sum).mp hp
  change p ∈ interior (convexHull ℝ (Set.range b))
  rw [b.interior_convexHull]
  exact fun i => (positive i).1

end PrizeFormalizations.Erdos634
