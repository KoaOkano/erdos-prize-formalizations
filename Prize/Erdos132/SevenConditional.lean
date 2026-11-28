import Prize.Erdos132.EightPoints
import Prize.Erdos132.SevenEnumeration
import Prize.Erdos132.SevenRules

/-! # Reduction of both distance bounds to the explicit finite graph checks -/

open OMA.S_erdos_132

namespace PrizeFormalizations.Erdos132.Seven

private def feasible (P : Palette) (i : ℕ) : Prop :=
  i < 66 ∧ eval P.gapS P.gapT (typePoly i) = 0

private theorem rules (P : Palette) : allowedPairs (feasible P) :=
  fun _ _ hi hj => compatible_of_vanishing P.gaps_pos.1 P.gaps_pos.2 hi.1 hj.1 hi.2 hj.2

private theorem compatible {A : Finset Plane} {n : ℕ} {P : Palette} (G : Drawing A n P) :
    compatibleGraph G.code n (feasible P) := by
  intro a b i j ab bi ij jn
  obtain ⟨bound,zero⟩ := G.geometry a b i j ab bi ij jn
  exact ⟨type_bound bound,type_vanishes bound zero⟩

theorem threeDistanceFactsOfSeeds (checked : VerifiedSeeds) : ThreeDistanceFacts := {
  seven := fun _ P G => sevenDistribution checked (rules P) G.bound G.colors (compatible G) G.ordered
  eight := fun _ P G => eightImpossible checked (rules P) G.colors (compatible G) G.ordered
}

theorem rareDistancesOfSeeds (checked : VerifiedSeeds) (A : Finset Plane)
    (size : A.card = 7 ∨ A.card = 8) : 2 ≤ (rareDistances A).card := by
  rcases size with seven | eight
  · exact sevenPointsOfCounts (threeDistanceFactsOfSeeds checked) A seven
  · exact eightPointsOfCounts (threeDistanceFactsOfSeeds checked) A eight

end PrizeFormalizations.Erdos132.Seven

/-- info: 'PrizeFormalizations.Erdos132.Seven.rareDistancesOfSeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos132.Seven.rareDistancesOfSeeds
