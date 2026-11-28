import OMAStatements.S_erdos_634
import Prize.Erdos634.Statement

/-! Compare the types of the two statements in the LeftToSolve registry toolchain. -/

namespace PrizeFormalizations.Erdos634

theorem matchesRegistry : (type_of% @OMA.S_erdos_634.main) = Statement := rfl

/-- info: 'PrizeFormalizations.Erdos634.matchesRegistry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchesRegistry

end PrizeFormalizations.Erdos634
