import OAI.Combinatorics.Sunflower.FixedBase
import Prize.Erdos20.Threshold

namespace PrizeFormalizations.Erdos20

/-- OpenAI's fixed-petal theorem in the threshold convention of Erdős Problem 20. -/
theorem solution : Statement :=
  SunflowerThreshold.fromUniform (fun r hr => OAI.Combinatorics.Sunflower.erdosRadoSunflower r hr)

end PrizeFormalizations.Erdos20
