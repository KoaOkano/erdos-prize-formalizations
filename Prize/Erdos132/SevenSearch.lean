import Prize.Erdos132.SevenGraph
import Prize.Erdos132.SevenMasks

/-! # The finite search through complete edge-coloured graphs -/

namespace PrizeFormalizations.Erdos132.Seven

def graphType (k : ℕ) : ℕ := gramTypeIds[k]?.getD 0

def newTypes (g : ℕ) (e : Edge) : List ℕ := (pairs e.1).map
  (fun z => graphType (quadCode g z.1 z.2 e.1 e.2))

def blockedBy (i : ℕ) := incompatibilityMasks[i]?.getD 0

def addTypes : List ℕ → ℕ → Option ℕ
  | [], mask => some mask
  | i::is, mask =>
    if mask.testBit i || (blockedBy i).testBit i then none
    else addTypes is (mask ||| blockedBy i)

/-- The remaining vertices may be sorted by their two colours to the first vertices. -/
def orderOK (g : ℕ) (e : Edge) : Bool :=
  decide (e.1 ≠ 1 ∨ e.2 < 3 ∨ anchorKey g (e.2-1) ≤ anchorKey g e.2)

def verify (goal : ℕ → Bool) : List Edge → ℕ → ℕ → ℕ → Bool
  | [], _, g, _ => goal g
  | e::es, k, g, mask => [0,1,2].all fun c =>
    let next := g+4^k*c
    if orderOK next e then
      match addTypes (newTypes next e) mask with
      | none => true
      | some out => verify goal es (k+1) next out
    else true

def planOK (n : ℕ) : List Edge → ℕ → Bool
  | [], k => k == edgeCount n
  | e::es, k => decide (e.1 < e.2 ∧ e.2 < n ∧ edgeIndex e.1 e.2 = k) && planOK n es (k+1)

end PrizeFormalizations.Erdos132.Seven
