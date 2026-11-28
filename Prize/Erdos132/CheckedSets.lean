import Prize.Erdos132.SevenConditional
import Prize.Erdos132.SevenCertificates

/-! # Unconditional checks for seven and eight planar points -/

open OMA.S_erdos_132

namespace PrizeFormalizations.Erdos132.Seven

theorem threeDistanceFacts : ThreeDistanceFacts := threeDistanceFactsOfSeeds allSeeds

/-- Seven planar points determine at least two lengths occurring on at most seven pairs. -/
theorem sevenPoints (A : Finset Plane) (size : A.card = 7) : 2 ≤ (rareDistances A).card :=
  sevenPointsOfCounts threeDistanceFacts A size

/-- Eight planar points determine at least two lengths occurring on at most eight pairs. -/
theorem eightPoints (A : Finset Plane) (size : A.card = 8) : 2 ≤ (rareDistances A).card :=
  eightPointsOfCounts threeDistanceFacts A size

/-- Eight planar points determine at least four different positive distances. -/
theorem fourDistancesOfEight (A : Finset Plane) (size : A.card = 8) : 4 ≤ (distances A).card :=
  fourDistancesOfEightOfCounts threeDistanceFacts A size

end PrizeFormalizations.Erdos132.Seven

/-- info: 'PrizeFormalizations.Erdos132.Seven.sevenPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos132.Seven.sevenPoints

/-- info: 'PrizeFormalizations.Erdos132.Seven.eightPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos132.Seven.eightPoints

/-- info: 'PrizeFormalizations.Erdos132.Seven.fourDistancesOfEight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos132.Seven.fourDistancesOfEight
