import Prize.Erdos20.Proof

/-! Check the axiom report for the registered statement after applying the published proof. -/

/-- info: 'PrizeFormalizations.Erdos20.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos20.solution
