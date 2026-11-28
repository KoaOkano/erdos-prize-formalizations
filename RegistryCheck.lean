import FormalConjectures.ErdosProblems.«20»
import FormalConjectures.ErdosProblems.«114»
import Prize.Erdos20.Threshold
import Prize.Erdos114.Statement

/-! Compare both prize statements with the pinned Formal Conjectures declarations. -/

open Lean Meta Elab Command

/- Compare with the types of the upstream declarations without using their proofs. -/
run_cmd liftTermElabM do
  for (localName, registryName) in [
    (``PrizeFormalizations.Erdos20.Statement, ``Erdos20.erdos_20),
    (``PrizeFormalizations.Erdos114.Statement, ``Erdos114.erdos_114)] do
    let registry ← getConstInfo registryName
    unless ← withTransparency .all (isDefEq (mkConst localName) registry.type) do
      throwError "{localName} differs from the registered type of {registryName}"
    logInfo m!"{localName} is definitionally equal to the type of {registryName}"

#print axioms SunflowerThreshold.fromUniform
#print axioms PrizeFormalizations.Erdos114.fromLevelSet
