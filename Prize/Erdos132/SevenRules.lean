import Prize.Erdos132.SevenTables

/-! # Vanishing Gram polynomials satisfy every computed incompatibility rule -/

namespace PrizeFormalizations.Erdos132.Seven

theorem type_bound {k : ℕ} (hk : k < 729) : typeId k < 66 := (identities ⟨k,hk⟩).2

theorem type_vanishes {s t : ℝ} {k : ℕ} (hk : k < 729) (zero : eval s t (gramAt k) = 0) :
    eval s t (typePoly (typeId k)) = 0 := by
  have h := congrArg (eval s t) (identities ⟨k,hk⟩).1
  rw [eval_compactGram] at h
  exact h.symm.trans zero

theorem compatible_of_vanishing {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {i j : ℕ}
    (hi : i < 66) (hj : j < 66) (zi : eval s t (typePoly i) = 0)
    (zj : eval s t (typePoly j) = 0) : incompatible i j = false := by
  by_contra fail
  have bad : incompatible i j = true := by cases eq : incompatible i j <;> simp_all
  obtain ⟨r,hr,who⟩ := List.any_eq_true.mp (witnesses ⟨i,hi⟩ ⟨j,hj⟩ bad)
  have positiveCombination := eval_positive hs ht (List.all_eq_true.mp positiveIdentities r hr)
  have both : eval s t (typePoly r.first) = 0 ∧ eval s t (typePoly r.second) = 0 := by
    change decide ((r.first=i ∧ r.second=j) ∨ (r.first=j ∧ r.second=i)) = true at who
    rcases of_decide_eq_true who with h | h
    · rw [h.1,h.2]; exact ⟨zi,zj⟩
    · rw [h.1,h.2]; exact ⟨zj,zi⟩
  rw [conflictPoly,eval_normalize,eval_append,eval_mul,eval_mul,both.1,both.2] at positiveCombination
  linarith

end PrizeFormalizations.Erdos132.Seven
