import Prize.Erdos708.Catalog
import Prize.Erdos708.ExactSize

/-! The checker generates `Catalog` from the pinned LeftToSolve definitions. -/

open OMA.S_erdos_708

namespace PrizeFormalizations.Erdos708

theorem registeredExactSizeImpossible (n : ℕ) (hn : 6 ≤ n) (k : ℕ) : ¬ AdmissibleSize n k :=
  noUniformExactSize n hn k

/-- The natural infimum in the registered definition is zero from six on. -/
theorem registeredG_eq_zero (n : ℕ) (hn : 6 ≤ n) : g n = 0 := by
  have empty : {k : ℕ | AdmissibleSize n k} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun k => registeredExactSizeImpossible n hn k)
  simp [g,empty]

/-- The registry's displayed asymptotic inequality after qualifying its filter. -/
theorem registeredEventualBound :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (g n : ℝ) ≤ (2 + ε) * n := by
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop (6 : ℕ)] with n hn
  rw [registeredG_eq_zero n hn, Nat.cast_zero]
  positivity

end PrizeFormalizations.Erdos708

/-- info: 'PrizeFormalizations.Erdos708.registeredG_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.registeredG_eq_zero

/-- info: 'PrizeFormalizations.Erdos708.registeredEventualBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.registeredEventualBound
