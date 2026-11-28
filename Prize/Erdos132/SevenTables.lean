import Prize.Erdos132.SevenData
import Prize.Erdos132.SevenFastGram

/-! # Why the computed pairs of Gram determinants cannot vanish together -/

namespace PrizeFormalizations.Erdos132.Seven

def typeId (code : ℕ) : ℕ := gramTypeIds[code]?.getD 0
def typePoly (i : ℕ) : Poly := gramTypes[i]?.getD []
def incompatible (i j : ℕ) : Bool := (incompatibilityMasks[i]?.getD 0).testBit j

def conflictPoly (r : Conflict) : Poly := normalize
  (mul r.leftScale (typePoly r.first) ++ mul r.rightScale (typePoly r.second))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem identities : ∀ k : Fin 729,
    compactGram k.val = typePoly (typeId k.val) ∧ typeId k.val < 66 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem positiveIdentities : conflicts.toList.all (fun r => positive (conflictPoly r)) = true := by
  decide +kernel

def pairMatches (r : Conflict) (i j : ℕ) : Bool :=
  decide ((r.first=i ∧ r.second=j) ∨ (r.first=j ∧ r.second=i))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem witnesses : ∀ i j : Fin 66, incompatible i.val j.val = true →
    conflicts.toList.any (fun r => pairMatches r i.val j.val) = true := by
  decide +kernel

end PrizeFormalizations.Erdos132.Seven
