import Mathlib

/-!
# Bounds for the last prime in a multiplier equation

Separating one prime power in the excess-630 equation gives a geometric
sum with known integer coefficients. The following calculation bounds
the prime regardless of its exponent and recovers the power exactly.
-/

namespace PrizeFormalizations.Erdos470.OddExcess

/-- If the remaining multiplier is `q^(e+1)`, put `C = 32656*σ(m)` and
`D = 32865*m-C` for the preceding factors. The terminal prime satisfies
`C-105 ≤ D*q < C+D`. The identity determines its exponent. -/
theorem terminalPrimeWindow (C D q : ℤ) (e : ℕ) (hc : 0 < C) (hq : 1 < q)
    (eqn : C*(∑ i ∈ Finset.range (e+2), q^i) = (C+D)*q^(e+1)+105) :
    C-105 ≤ D*q ∧ D*q < C+D ∧
      (C+D-D*q)*q^(e+1) = C+105*(q-1) := by
  have geom := geom_sum_mul q (e+2)
  have top : q^(e+2) = q^(e+1)*q := pow_succ _ _
  have id : (C+D-D*q)*q^(e+1) = C+105*(q-1) := by
    linear_combination -C*geom + (q-1)*eqn - C*top
  have rhs : 0 < C+105*(q-1) := by omega
  have factor : 0 < C+D-D*q := by
    by_contra! h
    have h' := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (by omega : 0 ≤ q) (e+1))
    omega
  have lepow : q ≤ q^(e+1) := by
    have h := one_le_pow₀ (show 1 ≤ q by omega) (n := e)
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right h (show 0 ≤ q by omega)
  have bound := mul_le_mul_of_nonneg_left lepow factor.le
  have low : C-105 ≤ D*q := by
    by_contra! h
    have positive := mul_pos (show 0 < q-1 by omega) (show 0 < C-105-D*q by omega)
    rw [id] at bound
    nlinarith only [positive,bound]
  exact ⟨low,by omega,id⟩

end PrizeFormalizations.Erdos470.OddExcess

/-- info: 'PrizeFormalizations.Erdos470.OddExcess.terminalPrimeWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos470.OddExcess.terminalPrimeWindow
