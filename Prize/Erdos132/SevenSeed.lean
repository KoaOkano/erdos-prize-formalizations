import Prize.Erdos132.SevenSearch

/-! # Splitting the finite check after the first five edges -/

namespace PrizeFormalizations.Erdos132.Seven

def sevenGoal (g : ℕ) : Bool := decide (2 ≤ rareCount g 7 ∧
  ((∀ c : Fin 3, frequency g 7 c.val ≤ 9) →
    ∀ a : Fin 7, ∀ c : Fin 3, vertexDegree g 7 a.val c.val = 2))

def seedCode (a b c d e : Fin 3) : ℕ := a.val+4*(b.val+4*(c.val+4*(d.val+4*e.val)))

/-- No four-point pattern is complete among the first five edges. The
order test for vertex three is the only pruning condition at that depth. -/
def seedCheck (g : ℕ) : Bool :=
  if orderOK g (1,3) then
    verify sevenGoal ((pairs 7).drop 5) 5 g 0 &&
    verify (fun _ => false) ((pairs 8).drop 5) 5 g 0
  else true

end PrizeFormalizations.Erdos132.Seven
