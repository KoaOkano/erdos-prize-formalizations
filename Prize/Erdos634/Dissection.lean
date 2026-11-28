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

end PrizeFormalizations.Erdos634
