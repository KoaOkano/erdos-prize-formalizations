import Prize.Erdos634.Statement
import Erdos634.SssCongruent

/-! Convert a registered simplex tiling into Bonfioli's geometric dissection. -/

namespace PrizeFormalizations.Erdos634

open scoped Congruent
open _root_.Erdos634.Geometry

private def toTriangle (t : Triangle) : Tri := ⟨t.points,t.independent⟩

private theorem carrier_eq (t : Triangle) : (toTriangle t).carrier = t.closedInterior :=
  t.convexHull_eq_closedInterior

theorem hasDissection {n : ℕ} (hn : 0 < n) (h : HasCongruentTriangleCut n) :
    Nonempty (CongruentDissection n) := by
  obtain ⟨target,tiles,congruent,apart,cover⟩ := h
  let first : Fin n := ⟨0,hn⟩
  refine ⟨{
    target := toTriangle target
    tile := fun i => toTriangle (tiles i)
    covers := by simpa only [carrier_eq] using cover
    interiors_disjoint := ?_
    model := toTriangle (tiles first)
    tiles_congruent := ?_
  }⟩
  · intro i j ne
    exact (apart ne).mono (topologicalInterior_subset (tiles i)) (topologicalInterior_subset (tiles j))
  · intro i
    exact _root_.Erdos634.SssCongruent.congruent_of_dist (congruent_iff_dist_eq.mp (congruent i first))

private def labelledSimplex (T : Tri) (σ : Equiv.Perm (Fin 3)) : Triangle :=
  ⟨T.pts ∘ σ,T.indep.comp_embedding σ.toEmbedding⟩

private theorem labelledHull (T : Tri) (σ : Equiv.Perm (Fin 3)) :
    convexHull ℝ (Set.range (labelledSimplex T σ).points) = T.carrier := by
  apply congrArg (convexHull ℝ)
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨σ a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨σ.symm a,by simp [labelledSimplex]⟩

private theorem labelledClosed (T : Tri) (σ : Equiv.Perm (Fin 3)) :
    (labelledSimplex T σ).closedInterior = T.carrier :=
  (labelledSimplex T σ).convexHull_eq_closedInterior.symm.trans (labelledHull T σ)

/-- Relabel the vertices of each tile by its congruence to the common model.
This makes the pointwise congruence in the simplex definition hold with the
same ordering on every tile. -/
theorem hasCut {n : ℕ} (D : CongruentDissection n) : HasCongruentTriangleCut n := by
  classical
  choose order lengths using fun i => (D.tiles_congruent i).symm.dist_eq
  let tile (i : Fin n) := labelledSimplex (D.tile i) (order i)
  refine ⟨labelledSimplex D.target (Equiv.refl _),tile,?_,?_,?_⟩
  · intro i j
    exact congruent_iff_dist_eq.mpr fun a b => (lengths i a b).symm.trans (lengths j a b)
  · intro i j ne
    have included (v : Fin n) : (tile v).interior ⊆ interior (D.tile v).carrier := by
      rw [← labelledHull (D.tile v) (order v)]
      exact simplexInterior_subset _
    exact (D.interiors_disjoint ne).mono (included i) (included j)
  · simpa only [tile,labelledClosed] using D.covers

/-- The two geometric definitions describe the same tile counts, including zero. -/
theorem cut_iff_dissection (n : ℕ) : HasCongruentTriangleCut n ↔ Nonempty (CongruentDissection n) := by
  refine ⟨fun h => hasDissection ?_ h,fun ⟨D⟩ => hasCut D⟩
  by_contra! zero
  have eq : n=0 := by omega
  subst n
  obtain ⟨T,tiles,_,_,cover⟩ := h
  have vertex : T.points 0 ∈ T.closedInterior := by
    rw [← T.convexHull_eq_closedInterior]
    exact subset_convexHull ℝ _ ⟨0,rfl⟩
  rw [← cover] at vertex
  simp at vertex

end PrizeFormalizations.Erdos634
