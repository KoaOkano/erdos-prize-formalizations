import Mathlib

/-! # Arbitrarily many primes in an interval of fixed relative width -/

open Finset
open scoped BigOperators

namespace PrizeFormalizations.Erdos708

private lemma square_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith only [ih,Nat.mul_le_mul_right k hk,hk]

/-- The number of primes up to a square exceeds any fixed multiple of its
square root somewhere. Chebyshev's explicit lower bound suffices. -/
private theorem manyPrimesInSquare (c : ℕ) : ∃ L : ℕ, 1 ≤ L ∧ c*L < Nat.primeCounting (L^2) := by
  let k := 8*(c+1)
  let L := 2^k
  let X := L^2
  have hk : 4 ≤ k := by dsimp [k]; omega
  have twoL : 2 ≤ L := le_trans (by nlinarith : 2 ≤ k^2) (square_le_two_pow k hk)
  have big : 2*k*(c+1)+2 ≤ L := by
    have a := square_le_two_pow k hk
    change 2*k*(c+1)+2 ≤ 2^k
    have eq : k = 8*(c+1) := rfl
    nlinarith only [a,congrArg (k*·) eq,hk]
  have growth : 2*k*(c*L)+(2*k+1) < X := by
    have h := Nat.mul_le_mul_right L big
    have h' := Nat.mul_le_mul_left (2*k+1) (show 1 ≤ L by omega)
    dsimp [X]
    nlinarith only [h,h',twoL]
  refine ⟨L,by omega,?_⟩
  change c*L < Nat.primeCounting X
  by_contra! small
  have target : 2*k*Nat.primeCounting X+(2*k+1) < X :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ small) _) growth
  have xlarge : 1 < (X : ℝ) := by
    exact_mod_cast (show 1 < X by dsimp [X]; nlinarith)
  have logtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logX : Real.log (X : ℝ) = (2*(k : ℝ))*Real.log 2 := by
    simp [X,L,Real.log_pow]; ring
  have log1 : Real.log ((X : ℝ)+1) ≤ Real.log (2*(X : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith : (X : ℝ) ≠ 0),logX] at log1
  have cheb := (div_le_iff₀ (Real.log_pos xlarge)).mp (Chebyshev.pi_ge X)
  rw [logX] at cheb
  have strict : (2*(k : ℝ)*(Nat.primeCounting X : ℝ)+(2*(k : ℝ)+1))*Real.log 2 <
      (X : ℝ)*Real.log 2 := mul_lt_mul_of_pos_right (by exact_mod_cast target) logtwo
  linarith

/-- For any prescribed count there are that many distinct primes between
`H` and `5H/4`. Split the primes below a square into intervals of length
its square root and discard the first four intervals. -/
theorem closePrimeSet (n : ℕ) : ∃ H : ℕ, 0 < H ∧ ∃ P : Finset ℕ, P.card = n ∧
    ∀ p ∈ P, p.Prime ∧ H ≤ p ∧ 4*p ≤ 5*H := by
  classical
  obtain ⟨L,hL,many⟩ := manyPrimesInSquare (6+2*n)
  let S := Nat.primesLE (L^2)
  let small := S.filter fun p => p < 4*L
  let large := S.filter fun p => ¬ p < 4*L
  let bins := range (L+1)
  have smallBound : small.card ≤ 4*L := by
    have hs : small ⊆ range (4*L) := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card hs
  have counts : small.card + large.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun p => p < 4*L)
  have limit : (6+2*n)*L < S.card := by simpa [S,Nat.primesLE_card_eq_primeCounting] using many
  have quotient (p : ℕ) (hp : p ∈ large) : p/L ∈ bins := by
    have ple := Nat.le_of_mem_primesLE (show p ∈ S from (mem_filter.mp hp).1)
    apply Finset.mem_range.mpr
    have h : L^2/L = L := by simp [pow_two,Nat.ne_of_gt hL]
    have q : p/L ≤ L^2/L := Nat.div_le_div_right ple
    omega
  have fibers : large.card = ∑ j ∈ bins, (large.filter fun p => p/L=j).card :=
    Finset.card_eq_sum_card_fiberwise quotient
  have some : ∃ j ∈ bins, 4 ≤ j ∧ n ≤ (large.filter fun p => p/L=j).card := by
    by_contra! missing
    have bound (j : ℕ) (hj : j ∈ bins) : (large.filter fun p => p/L=j).card ≤ n := by
      by_cases h : 4 ≤ j
      · exact (missing j hj h).le
      · have empty : (large.filter fun p => p/L=j) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hl,eq⟩ := Finset.mem_filter.mp hp
          have above : 4*L ≤ p := Nat.le_of_not_gt (Finset.mem_filter.mp hl).2
          have q := (Nat.le_div_iff_mul_le hL).mpr above
          omega
        simp [empty]
    have hb := Finset.sum_le_sum bound
    rw [← fibers] at hb
    simp [bins] at hb
    nlinarith only [counts,smallBound,hb,limit,Nat.mul_le_mul_left n hL,hL]
  obtain ⟨j,hj,h4,hn⟩ := some
  obtain ⟨P,sub,card⟩ := Finset.exists_subset_card_eq hn
  refine ⟨j*L,Nat.mul_pos (by omega) hL,P,card,?_⟩
  intro p hp
  obtain ⟨hl,eq⟩ := mem_filter.mp (sub hp)
  have hlow := Nat.div_mul_le_self p L
  have hhigh := (Nat.div_lt_iff_lt_mul hL).mp (show p/L < j+1 by omega)
  rw [eq] at hlow
  have four := Nat.mul_le_mul_right L h4
  exact ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hl).1,hlow,by nlinarith only [hhigh,four]⟩

end PrizeFormalizations.Erdos708
