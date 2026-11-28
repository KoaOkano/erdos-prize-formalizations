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

/-- The exact-cardinality infimum even satisfies a pointwise bound. -/
theorem registeredPointwiseBound (n : ℕ) : g n ≤ 2 * n := by
  classical
  by_cases positive : 0 < n
  · by_cases existsSize : {k : ℕ | AdmissibleSize n k}.Nonempty
    · have admissible : AdmissibleSize n (g n) := Nat.sInf_mem existsSize
      have cap := exactSizeCap positive admissible
      omega
    · have empty := Set.not_nonempty_iff_eq_empty.mp existsSize
      simp [g, empty]
  · have zero : n = 0 := by omega
    subst n
    have admissible : AdmissibleSize 0 0 := by
      intro A nonempty card
      exact (nonempty.card_pos.ne' card).elim
    exact Nat.sInf_le (s := {k : ℕ | AdmissibleSize 0 k}) admissible

/-- The original source auto-binds its filter. A pointwise inequality holds in every filter. -/
theorem registeredLiteralStatement : type_of% @OMA.S_erdos_708.main := by
  intro F ε hε
  apply Filter.Eventually.of_forall
  intro n
  have bound : (g n : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast registeredPointwiseBound n
  exact bound.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))

end PrizeFormalizations.Erdos708

/-- info: 'PrizeFormalizations.Erdos708.registeredG_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.registeredG_eq_zero

/-- info: 'PrizeFormalizations.Erdos708.registeredEventualBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.registeredEventualBound

/-- info: 'PrizeFormalizations.Erdos708.registeredLiteralStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.registeredLiteralStatement
