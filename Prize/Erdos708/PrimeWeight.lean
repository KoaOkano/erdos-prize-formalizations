import Mathlib

/-! # Prime factors in an interval centred at a squared prime product

This is the counting step of the Erdős–Surányi lower-bound construction.
-/

open Finset
open scoped BigOperators

namespace PrizeFormalizations.Erdos708

private def weight (P : Finset ℕ) (b : ℕ) := ∑ p ∈ P, b.factorization p

private lemma primeWeight {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) (prime : p.Prime) :
    weight P p = 1 := by
  simp [weight,prime.factorization,Finsupp.single_apply,hp]

private lemma productWeight (P A : Finset ℕ) (positive : ∀ a ∈ A, a ≠ 0) :
    weight P (∏ a ∈ A, a) = ∑ a ∈ A, weight P a := by
  unfold weight
  simp_rw [Nat.factorization_prod_apply positive]
  exact Finset.sum_comm

private lemma offCenterWeight {P : Finset ℕ} {L D b : ℕ}
    (primes : ∀ p ∈ P, p.Prime) (lower : ∀ p ∈ P, L ≤ p)
    (divides : ∀ p ∈ P, p ∣ D) (hb : b ≠ 0) (off : b ≠ D^2)
    (near : |(b : ℤ) - (D^2 : ℕ)| < (L^2 : ℕ)) : weight P b ≤ 1 := by
  classical
  have incompatible {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) : ¬ p*q ∣ b := by
    intro both
    have center : p*q ∣ D^2 := by simpa [pow_two] using mul_dvd_mul (divides p hp) (divides q hq)
    have bound : L^2 ≤ p*q := by simpa [pow_two] using Nat.mul_le_mul (lower p hp) (lower q hq)
    have zero := Int.eq_zero_of_abs_lt_dvd
      (dvd_sub (Int.natCast_dvd_natCast.mpr both) (Int.natCast_dvd_natCast.mpr center))
      (near.trans_le (by exact_mod_cast bound))
    exact off (by exact_mod_cast sub_eq_zero.mp zero)
  by_cases some : ∃ p ∈ P, p ∣ b
  · obtain ⟨p,hp,pb⟩ := some
    unfold weight
    rw [Finset.sum_eq_single_of_mem p hp]
    · by_contra! h
      exact incompatible hp hp (by simpa [pow_two] using
        ((primes p hp).pow_dvd_iff_le_factorization hb).mpr (show 2 ≤ b.factorization p by omega))
    · intro q hq different
      apply Nat.factorization_eq_zero_of_not_dvd
      intro qb
      exact incompatible hq hp
        (((Nat.coprime_primes (primes q hq) (primes p hp)).mpr different).mul_dvd_of_dvd_of_dvd qb pb)
  · have zero : ∀ p ∈ P, b.factorization p = 0 :=
      fun p hp => Nat.factorization_eq_zero_of_not_dvd (fun h => some ⟨p,hp,h⟩)
    simp [weight,Finset.sum_eq_zero zero]

/-- Inputs that are products of two primes in `P` need two prime factors per
input. In a positive interval of radius strictly less than `L^2` around
`(∏ p ∈ P, p)^2`, only the centre can supply more than one. -/
theorem primePairCoverLower (P A B : Finset ℕ) (L : ℕ)
    (primes : ∀ p ∈ P, p.Prime) (lower : ∀ p ∈ P, L ≤ p)
    (pairs : ∀ a ∈ A, ∃ p ∈ P, ∃ q ∈ P, a = p*q)
    (positive : ∀ b ∈ B, b ≠ 0)
    (near : ∀ b ∈ B, |(b : ℤ) - ((∏ p ∈ P, p)^2 : ℕ)| < (L^2 : ℕ))
    (cover : (∏ a ∈ A, a) ∣ ∏ b ∈ B, b) : 2*A.card ≤ B.card + 2*P.card := by
  classical
  let D := ∏ p ∈ P, p
  have nzP (p : ℕ) (hp : p ∈ P) := (primes p hp).ne_zero
  have nzD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr nzP
  have divides (p : ℕ) (hp : p ∈ P) : p ∣ D := Finset.dvd_prod_of_mem id hp
  have nzA (a : ℕ) (ha : a ∈ A) : a ≠ 0 := by
    obtain ⟨p,hp,q,hq,rfl⟩ := pairs a ha
    exact mul_ne_zero (nzP p hp) (nzP q hq)
  have pairWeight (a : ℕ) (ha : a ∈ A) : weight P a = 2 := by
    obtain ⟨p,hp,q,hq,rfl⟩ := pairs a ha
    have W : weight P (p*q) = weight P p + weight P q := by
      simp [weight,Nat.factorization_mul (nzP p hp) (nzP q hq),Finset.sum_add_distrib]
    rw [W,primeWeight hp (primes p hp),primeWeight hq (primes q hq)]
  have center : weight P (D^2) = 2*P.card := by
    have primeProduct : weight P D = P.card := by
      rw [show weight P D = ∑ p ∈ P, weight P p from productWeight P P nzP]
      simp [Finset.sum_congr rfl (fun p hp => primeWeight hp (primes p hp))]
    change (∑ p ∈ P, (D^2).factorization p) = _
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    rw [← Finset.mul_sum]
    exact congrArg (2*·) primeProduct
  have mono : weight P (∏ a ∈ A, a) ≤ weight P (∏ b ∈ B, b) :=
    Finset.sum_le_sum fun p _ => (Nat.factorization_le_iff_dvd
      (Finset.prod_ne_zero_iff.mpr nzA) (Finset.prod_ne_zero_iff.mpr positive)).mpr cover p
  rw [productWeight P A nzA,productWeight P B positive,
    Finset.sum_congr rfl pairWeight] at mono
  have point (b : ℕ) (hb : b ∈ B) : weight P b ≤ 1 + (if b = D^2 then 2*P.card else 0) := by
    split_ifs with h
    · rw [h,center]; omega
    · simpa using offCenterWeight primes lower divides (positive b hb) h (near b hb)
  have bound := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at bound mono
  by_cases member : D^2 ∈ B <;> simp [member] at bound <;> omega

end PrizeFormalizations.Erdos708
