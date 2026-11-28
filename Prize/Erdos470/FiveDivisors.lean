import Prize.Erdos470.FiveWindows

/-! # Interpreting the arithmetic certificate as a divisor-sum equation -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

private theorem geometricSum (p e : ℕ) :
    (∑ i ∈ Finset.range (e+1), p^i) = geometric p e := by
  induction e with
  | zero => simp [geometric]
  | succ e ih =>
    rw [geom_sum_succ (n := e+1),ih,geometric]

private theorem coprimeProduct {p : ℕ} (hp : p.Prime) (data : List (ℕ × ℕ))
    (good : ∀ z ∈ data, z.1.Prime ∧ p ≠ z.1) :
    p.Coprime (actualProduct data).2 := by
  induction data with
  | nil => exact Nat.coprime_one_right p
  | cons z zs ih =>
    have head := good z (by simp)
    have tail := ih (fun u hu => good u (by simp [hu]))
    exact ((Nat.coprime_primes hp head.1).mpr head.2).pow_right z.2 |>.mul_right tail

/-- The fraction used in the computation consists of the divisor sum and
the integer itself, for any sorted list of prime powers. -/
theorem actualSigma (data : List (ℕ × ℕ))
    (prime : ∀ z ∈ data, z.1.Prime) (sorted : data.Pairwise (fun u v => u.1 < v.1)) :
    ArithmeticFunction.sigma 1 (actualProduct data).2 = (actualProduct data).1 := by
  induction data with
  | nil => simp [actualProduct]
  | cons z zs ih =>
    obtain ⟨smaller,ordered⟩ := List.pairwise_cons.mp sorted
    have hp := prime z (by simp)
    have tail : ∀ u ∈ zs, u.1.Prime := fun u hu => prime u (by simp [hu])
    have cop := coprimeProduct hp zs (fun u hu => ⟨tail u hu,(smaller u hu).ne⟩)
    change ArithmeticFunction.sigma 1 (z.1^z.2*(actualProduct zs).2) =
      geometric z.1 z.2*(actualProduct zs).1
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left z.2),
      ArithmeticFunction.sigma_one_apply_prime_pow hp,geometricSum,ih tail ordered]

end PrizeFormalizations.Erdos470.FiveCertificate
