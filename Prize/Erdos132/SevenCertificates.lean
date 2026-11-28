import Mathlib.Tactic.FinCases
import Prize.Erdos132.SevenSeed00
import Prize.Erdos132.SevenSeed01
import Prize.Erdos132.SevenSeed02
import Prize.Erdos132.SevenSeed10
import Prize.Erdos132.SevenSeed11
import Prize.Erdos132.SevenSeed12
import Prize.Erdos132.SevenSeed20
import Prize.Erdos132.SevenSeed21
import Prize.Erdos132.SevenSeed22

/-! # The nine groups cover every three-colour assignment of the first five edges. -/

namespace PrizeFormalizations.Erdos132.Seven

theorem allSeeds : ∀ a b c d e : Fin 3, seedCheck (seedCode a b c d e) = true := by
  intro a b
  fin_cases a <;> fin_cases b
  · exact seedGroup00
  · exact seedGroup01
  · exact seedGroup02
  · exact seedGroup10
  · exact seedGroup11
  · exact seedGroup12
  · exact seedGroup20
  · exact seedGroup21
  · exact seedGroup22

end PrizeFormalizations.Erdos132.Seven
