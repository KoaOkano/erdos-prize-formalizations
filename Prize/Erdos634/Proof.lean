import Prize.Erdos634.Dissection
import TriangleTiling.Laczkovich.PrimeMain

/-! Apply Theorem 42 of Beeson and Roșu to the prime-count question. -/

namespace PrizeFormalizations.Erdos634

theorem solution : Statement := by
  intro n prime residue large cut
  obtain ⟨D⟩ := hasDissection (by omega) cut
  have valid := (TriangleTiling.Prime.prime634 D prime large).1
  omega

/-- Beeson and Roșu’s full prime classification, with all positive tiling
witnesses expressed using the registered Euclidean simplex definition. -/
theorem primeClassification {p : ℕ} (hp : p.Prime) :
    HasCongruentTriangleCut p ↔ p = 2 ∨ p = 3 ∨ p % 4 = 1 :=
  (cut_iff_dissection p).trans (TriangleTiling.Prime.prime634cor hp)

end PrizeFormalizations.Erdos634
