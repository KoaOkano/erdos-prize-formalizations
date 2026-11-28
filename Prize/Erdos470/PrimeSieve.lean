import Mathlib

/-! # A small-prime sieve for candidate bases in the excess-630 equation -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

/-- Product of the primes through 83. Every composite through 7745 has a factor
at most 88. Soundness below needs only that the sieve retains each eligible prime. -/
private def smallFactors : ℕ := 267064515689275851355624017992790

def candidatePrime (p : ℕ) : Bool := p.gcd smallFactors == 1

theorem candidatePrime_of_prime {p : ℕ} (hp : p.Prime) (large : 89 < p) :
    candidatePrime p = true := by
  have divides : smallFactors ∣ Nat.factorial 89 := by decide +kernel
  exact beq_iff_eq.mpr ((hp.coprime_factorial_of_lt large).coprime_dvd_right divides)

end PrizeFormalizations.Erdos470.FiveCertificate
