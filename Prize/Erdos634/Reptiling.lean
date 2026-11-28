import Prize.Erdos634.Dissection
import Erdos634.Draft.LaczFormalSWWExist
import Mathlib.NumberTheory.SumTwoSquares

/-! # Reptiling counts and square multiples for Erdős 634

Snover, Waiveris and Williams classified triangles tiled by smaller triangles
congruent to one another and similar to the target. We join Bonfioli's
necessity and construction theorems and transfer their witnesses to the
registered simplex tiling predicate.
-/

namespace PrizeFormalizations.Erdos634

open _root_.Erdos634.Geometry
open _root_.Erdos634.Draft.TheoremPConditional (SimilarTM)
open _root_.Erdos634.Draft.LaczFormal

/-- Any admissible count stays admissible after multiplication by a positive square. -/
theorem squareMultipleCut {n : ℕ} (cut : HasCongruentTriangleCut n) (m : ℕ) (hm : 0 < m) :
    HasCongruentTriangleCut (m ^ 2 * n) := by
  obtain ⟨D⟩ := (cut_iff_dissection n).mp cut
  obtain ⟨E, _, _⟩ := ladder_opp D m hm
  simpa [pow_two] using hasCut E

private theorem scaleReptiling {n : ℕ} (D : CongruentDissection n) (similar : SimilarTM D)
    (m : ℕ) (hm : 0 < m) : ∃ E : CongruentDissection (m * m * n), SimilarTM E := by
  obtain ⟨E, model, sides⟩ := ladder_opp D m hm
  obtain ⟨ratio, order, shape⟩ := similar
  have positive : (0 : ℝ) < m := by exact_mod_cast hm
  have angles (k : Fin 3) : E.target.angleAt k = D.target.angleAt k := by
    simpa using angle_of_opp E.target D.target m positive 1 (by simpa using sides) k
  refine ⟨E, (m : ℝ) * ratio, order, fun k => ⟨?_, ?_⟩⟩
  · rw [model, angles]
    exact (shape k).1
  · rw [model, sides, (shape k).2, mul_assoc]

private theorem squareReptiling (m : ℕ) (hm : 0 < m) :
    ∃ D : CongruentDissection (m ^ 2), SimilarTM D := by
  let T := _root_.Erdos634.Draft.HBCFalse3.D3.target
  let one : CongruentDissection 1 :=
    { toDissection := _root_.Erdos634.RouteOneCrossing.selfDissection T
      model := T
      tiles_congruent := fun _ => Tri.Congruent.refl T }
  have same : SimilarTM one := by
    refine ⟨1, 1, fun k => ?_⟩
    change T.angleAt k = T.angleAt k ∧ T.oppLen k = 1 * T.oppLen k
    simp
  have count : m * m * 1 = m ^ 2 := by ring
  exact count ▸ scaleReptiling one same m hm

/-- Squares are included as sums with one zero summand. -/
theorem reptilingCounts {n : ℕ} (positive : 0 < n) :
    (∃ D : CongruentDissection n, SimilarTM D) ↔
      (∃ a b : ℕ, n = a ^ 2 + b ^ 2) ∨ (∃ m : ℕ, n = 3 * m ^ 2) := by
  constructor
  · rintro ⟨D, similar⟩
    rcases reptile_SWW D similar with ⟨a, ha⟩ | ⟨a, b, hab, _⟩ | ⟨h, _⟩
    · exact Or.inl ⟨a, 0, by simpa [pow_two] using ha⟩
    · exact Or.inl ⟨a, b, hab⟩
    · exact Or.inr h
  · have square {m : ℕ} (eq : n = m ^ 2) : ∃ D : CongruentDissection n, SimilarTM D := by
      have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
      rw [eq]
      exact squareReptiling m hm
    rintro (⟨a, b, hab⟩ | ⟨m, eq⟩)
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact square (by simpa using hab : n = b ^ 2)
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact square (by simpa using hab : n = a ^ 2)
      obtain ⟨D, similar, _⟩ := sww_sumsq_exists a b ha hb
      rw [hab, pow_two, pow_two]
      exact ⟨D, similar⟩
    · have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
      obtain ⟨D, similar, _⟩ := sww_three_exists m hm
      rw [eq, show 3 * m ^ 2 = m * m * 3 by ring]
      exact ⟨D, similar⟩

/-- A prime-factor test for every positive tile count in the similar-target case. -/
theorem reptilingPrimeTest {n : ℕ} (positive : 0 < n) :
    (∃ D : CongruentDissection n, SimilarTM D) ↔
      (∀ p ∈ n.primeFactors, p % 4 = 3 → Even (padicValNat p n)) ∨
      (∃ m : ℕ, n = 3 * m ^ 2) :=
  (reptilingCounts positive).trans (or_congr Nat.eq_sq_add_sq_iff Iff.rfl)

/-- Each count admitted by the reptiling classification gives a registered simplex cut. -/
theorem cutOfReptilingCount {n : ℕ} (positive : 0 < n)
    (count : (∃ a b : ℕ, n = a ^ 2 + b ^ 2) ∨ (∃ m : ℕ, n = 3 * m ^ 2)) :
    HasCongruentTriangleCut n := by
  obtain ⟨D, _⟩ := (reptilingCounts positive).mpr count
  exact hasCut D

end PrizeFormalizations.Erdos634
