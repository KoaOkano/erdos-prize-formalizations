import Prize.Erdos470.FiveDivisors

/-! # Bounds on the number of prime factors in the excess-630 equation -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

/-- The prime bases in increasing order, paired with their actual exponents. -/
noncomputable def primeData (t : ℕ) : List (ℕ × ℕ) :=
  t.primeFactors.sort.map (fun p => (p,t.factorization p))

theorem primeData_sorted (t : ℕ) :
    (primeData t).Pairwise (fun u v => u.1 < v.1) :=
  List.pairwise_map.mpr t.primeFactors.sortedLT_sort.pairwise

theorem primeData_entry {t : ℕ} {z : ℕ × ℕ} (hz : z ∈ primeData t) :
    z.1 ∈ t.primeFactors ∧ z.1.Prime ∧ 0 < z.2 := by
  obtain ⟨p,member,rfl⟩ := List.mem_map.mp hz
  have hp := (Finset.mem_sort (· ≤ ·)).mp member
  exact ⟨hp,Nat.prime_of_mem_primeFactors hp,
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)⟩

theorem primeData_value {t : ℕ} (ht : t ≠ 0) : (actualProduct (primeData t)).2 = t := by
  have den (ps : List ℕ) :
      (actualProduct (ps.map (fun p => (p,t.factorization p)))).2 =
      (ps.map (fun p => p^t.factorization p)).prod := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      change p^t.factorization p * _ = p^t.factorization p * _
      exact congrArg (p^t.factorization p * ·) ih
  rw [primeData,den]
  exact ((t.primeFactors.sort_perm_toList (· ≤ ·)).map _).prod_eq.trans
    ((t.primeFactors.prod_map_toList _).trans (Nat.prod_primeFactors_pow_factorization ht).symm)

theorem primeData_equation {t : ℕ}
    (eqn : 32656 * ArithmeticFunction.sigma 1 t = 32865*t+105) :
    Equation (actualProduct (primeData t)) := by
  have ht : t ≠ 0 := by rintro rfl; norm_num at eqn
  have sums := actualSigma (primeData t) (fun _ hz => (primeData_entry hz).2.1) (primeData_sorted t)
  change 32656*_ = 32865*_+105
  rw [← sums,primeData_value ht]
  exact eqn

/-- Four prime bases above 630 cannot make up the required divisor-sum ratio,
even when every exponent is allowed to increase without bound. -/
theorem atLeastFive {t : ℕ} (rough : ∀ p ∈ t.primeFactors, 630 < p)
    (eqn : 32656 * ArithmeticFunction.sigma 1 t = 32865*t+105) :
    5 ≤ t.primeFactors.card := by
  have coverage (zs : List (ℕ × ℕ)) (large : ∀ z ∈ zs, 631 ≤ z.1) :
      List.Forall₂ (fun low (z : ℕ × ℕ) => 2 ≤ low ∧ low ≤ z.1)
        (List.replicate zs.length 631) zs := by
    induction zs with
    | nil => exact .nil
    | cons z zs ih =>
      exact .cons ⟨by decide,large z (by simp)⟩ (ih (fun u hu => large u (by simp [hu])))
  have limit (k : ℕ) : limitingProduct (List.replicate k 631) = (631^k,630^k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (631,630)*limitingProduct (List.replicate k 631) = _
      rw [ih,pow_succ,pow_succ]
      exact Prod.ext (Nat.mul_comm ..) (Nat.mul_comm ..)
  by_contra! small
  have h := coverage (primeData t) (fun z hz => rough z.1 (primeData_entry hz).1)
  refine upperCut h ?_ (primeData_equation eqn)
  rw [limit]
  have len : (primeData t).length ≤ 4 := by
    simpa [primeData] using (show t.primeFactors.card ≤ 4 by omega)
  generalize (primeData t).length = k at len ⊢
  interval_cases k <;> decide

end PrizeFormalizations.Erdos470.FiveCertificate
