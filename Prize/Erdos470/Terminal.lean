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

/-- The excess equation is an integral arithmetic progression in the multiplier
and its divisor sum. This includes the residue condition on every candidate. -/
theorem multiplierProgression (t s : ℕ) :
    32656*s = 32865*t+105 ↔ ∃ k : ℕ, t+313 = 32656*k ∧ s+315 = 32865*k := by
  constructor
  · intro eqn
    refine ⟨625*s-(629*t+2), ?_, ?_⟩ <;> omega
  · rintro ⟨k,ht,hs⟩
    omega

/-- No prime factor of a rough multiplier can divide its divisor sum. -/
theorem coprimeDivisorSum {t : ℕ} (rough : ∀ p ∈ t.primeFactors, 630 < p)
    (eqn : 32656*ArithmeticFunction.sigma 1 t = 32865*t+105) :
    t.Coprime (ArithmeticFunction.sigma 1 t) := by
  have nonzero : t ≠ 0 := by rintro rfl; norm_num at eqn
  apply Nat.coprime_of_dvd
  intro p pp pt ps
  have total : p ∣ 32656*ArithmeticFunction.sigma 1 t := dvd_mul_of_dvd_right ps _
  rw [eqn] at total
  have base : p ∣ 32865*t := dvd_mul_of_dvd_right pt _
  have small := Nat.le_of_dvd (by decide : 0 < 105) ((Nat.dvd_add_right base).mp total)
  have large := rough p (Nat.mem_primeFactors.mpr ⟨pp,pt,nonzero⟩)
  omega

/-- The last prime divides an explicit integer even if its exponent is unknown.
Once the deficit exceeds 105, only two consecutive integers can be the last prime. -/
theorem lastPrimeDivides (C D q : ℤ) (e : ℕ) (hc : 0 < C) (hq : 1 < q)
    (eqn : C*(∑ i ∈ Finset.range (e+2), q^i) = (C+D)*q^(e+1)+105) :
    q ∣ C-105 ∧ (105 < D → q = C/D ∨ q = C/D+1) := by
  obtain ⟨lower,upper,identity⟩ := terminalPrimeWindow C D q e hc hq eqn
  have rhs : q ∣ C+105*(q-1) := by
    refine ⟨(C+D-D*q)*q^e,?_⟩
    rw [← identity,pow_succ]
    ring
  have multiple : q ∣ 105*q := ⟨105,by ring⟩
  have div := dvd_sub rhs multiple
  have subtract : C+105*(q-1)-105*q = C-105 := by ring
  rw [subtract] at div
  refine ⟨div,?_⟩
  intro large
  have pos : 0 < D := by omega
  have rem := Int.emod_nonneg C pos.ne'
  have ltD := Int.emod_lt_of_pos C pos
  have split := Int.emod_add_mul_ediv C D
  have below : C/D ≤ q := by
    by_contra! h
    have bound := mul_le_mul_of_nonneg_left (by omega : q ≤ C/D-1) pos.le
    nlinarith only [split,rem,lower,bound,large]
  have above : q ≤ C/D+1 := by
    by_contra! h
    have bound := mul_le_mul_of_nonneg_left (by omega : C/D+2 ≤ q) pos.le
    nlinarith only [split,ltD,upper,bound]
  omega

end PrizeFormalizations.Erdos470.OddExcess

/-- info: 'PrizeFormalizations.Erdos470.OddExcess.terminalPrimeWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos470.OddExcess.terminalPrimeWindow

/-- info: 'PrizeFormalizations.Erdos470.OddExcess.multiplierProgression' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos470.OddExcess.multiplierProgression

/-- info: 'PrizeFormalizations.Erdos470.OddExcess.coprimeDivisorSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos470.OddExcess.coprimeDivisorSum

/-- info: 'PrizeFormalizations.Erdos470.OddExcess.lastPrimeDivides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos470.OddExcess.lastPrimeDivides
