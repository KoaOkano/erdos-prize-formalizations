import Prize.Erdos708.PrimeFactors

/-! # The at-most product-cover bound in arbitrary integer intervals -/

open Finset
open scoped BigOperators

namespace PrizeFormalizations.Erdos708

/-- The number of distinct prime factors, summed over all moduli, is a
uniform upper bound even for intervals that start at negative integers. -/
theorem positiveIntegerIntervalCover (A : Finset ℕ) (hA : A.Nonempty) (positive : ∀ a ∈ A, 0 < a)
    (start : ℤ) : ∃ B ⊆ Icc start (start + (A.max' hA : ℤ) - 1),
      B.card ≤ ∑ a ∈ A, a.primeFactors.card ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  classical
  let M := A.max' hA
  let interval := Icc start (start + (M : ℤ) - 1)
  have bounded (a : ℕ) (ha : a ∈ A) : a ≤ M := A.le_max' a ha
  have lift (s : ℕ) (e : ℕ ↪ ℤ) (abs : ∀ n, (e n).natAbs = n)
      (mem : ∀ b ∈ Ioc s (s+M), e b ∈ interval) :
      ∃ B ⊆ interval, B.card ≤ ∑ a ∈ A, a.primeFactors.card ∧
        ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
    obtain ⟨T,sub,count,dvd⟩ := coverByPrimeFactors A positive bounded s
    refine ⟨T.map e,?_,by simpa using count,?_⟩
    · rintro b hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
      exact mem a (sub ha)
    · rw [Int.ofNat_dvd_left]
      have eq : (∏ b ∈ T.map e, b).natAbs = ∏ a ∈ T, a := by
        change Int.natAbsHom (∏ b ∈ T.map e, b) = _
        rw [map_prod]
        simp only [Finset.prod_map,show ∀ n, Int.natAbsHom (e n) = n from abs]
      rwa [eq]
  by_cases zero : 0 ∈ interval
  · by_cases hasFactor : ∃ a ∈ A, 2 ≤ a
    · obtain ⟨a,ha,large⟩ := hasFactor
      have one := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr large)
      have budget := Finset.single_le_sum (f := fun a : ℕ => a.primeFactors.card)
        (fun b _ => Nat.zero_le _) ha
      exact ⟨{0},Finset.singleton_subset_iff.mpr zero,by simp; omega,by simp⟩
    · have units (a : ℕ) (ha : a ∈ A) : a = 1 := by
        have := positive a ha
        have : ¬ 2 ≤ a := fun h => hasFactor ⟨a,ha,h⟩
        omega
      exact ⟨∅,Finset.empty_subset _,by simp,by simp [Finset.prod_eq_one units]⟩
  · by_cases pos : 0 < start
    · let s := (start-1).toNat
      let e : ℕ ↪ ℤ := ⟨fun t => t,fun _ _ h => Int.ofNat_inj.mp h⟩
      apply lift s e (by intro n; rfl)
      intro b hb
      obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hb
      apply Finset.mem_Icc.mpr
      change start ≤ (b : ℤ) ∧ (b : ℤ) ≤ start+(M:ℤ)-1
      have eq : (s : ℤ) = start-1 := Int.toNat_of_nonneg (by omega)
      omega
    · have upper : start+(M : ℤ)-1 < 0 := by
        by_contra! h
        exact zero (Finset.mem_Icc.mpr ⟨by omega,h⟩)
      let s := (-start-(M:ℤ)).toNat
      let e : ℕ ↪ ℤ := ⟨fun t => -(t:ℤ),fun a b h => by simpa using h⟩
      apply lift s e (by intro n; change (-(n:ℤ)).natAbs = n; simp)
      intro b hb
      obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hb
      apply Finset.mem_Icc.mpr
      change start ≤ -(b:ℤ) ∧ -(b:ℤ) ≤ start+(M:ℤ)-1
      have eq : (s:ℤ) = -start-(M:ℤ) := Int.toNat_of_nonneg (by omega)
      omega

/-- The prime-factor bound for the original inputs, all at least two. -/
theorem integerIntervalCover (A : Finset ℕ) (hA : A.Nonempty) (large : ∀ a ∈ A, 2 ≤ a)
    (start : ℤ) : ∃ B ⊆ Icc start (start + (A.max' hA : ℤ) - 1),
      B.card ≤ ∑ a ∈ A, a.primeFactors.card ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b :=
  positiveIntegerIntervalCover A hA (fun a ha => by have := large a ha; omega) start

/-- In particular, the conjectured 2n bound holds for every set whose inputs
have at most two distinct prime factors each, regardless of the exponents. -/
theorem twoPrimeFactors (A : Finset ℕ) (hA : A.Nonempty) (large : ∀ a ∈ A, 2 ≤ a)
    (few : ∀ a ∈ A, a.primeFactors.card ≤ 2) (start : ℤ) :
    ∃ B ⊆ Icc start (start + (A.max' hA : ℤ) - 1),
      B.card ≤ 2*A.card ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  obtain ⟨B,sub,count,dvd⟩ := integerIntervalCover A hA large start
  refine ⟨B,sub,count.trans ?_,dvd⟩
  calc ∑ a ∈ A, a.primeFactors.card ≤ ∑ _a ∈ A, 2 := Finset.sum_le_sum few
       _ = 2*A.card := by simp [Nat.mul_comm]

end PrizeFormalizations.Erdos708

/-- info: 'PrizeFormalizations.Erdos708.integerIntervalCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.integerIntervalCover

/-- info: 'PrizeFormalizations.Erdos708.twoPrimeFactors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.twoPrimeFactors
