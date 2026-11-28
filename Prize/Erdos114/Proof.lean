import EHP.MainTheorem
import Prize.Erdos114.Statement

namespace PrizeFormalizations.Erdos114

/-- The inequality part of Teng Zhang's Erdős–Herzog–Piranian theorem. -/
theorem solution : Statement :=
  fromLevelSet (fun n p hn hp hd => (EHP.erdos_herzog_piranian n p hn hp hd).1)

end PrizeFormalizations.Erdos114
