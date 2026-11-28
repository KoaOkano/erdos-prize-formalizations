import Prize.Erdos708.IntegerIntervals

/-! # Common factors in the interval product problem -/

open Finset
open scoped BigOperators

namespace PrizeFormalizations.Erdos708

/-- An interval of length `g*M` contains `M` consecutive multiples of `g`.
If the original cover uses fewer than `n` positions, pad it before scaling
so that the product gains at least `n` factors of `g`. -/
theorem scaleIntervalCover {M n k : ℕ} {N : ℤ} (fits : n ≤ M) (budget : n ≤ k)
    (cover : ∀ start : ℤ, ∃ B ⊆ Icc start (start + (M : ℤ) - 1),
      B.card ≤ k ∧ N ∣ ∏ b ∈ B, b)
    (g : ℕ) (hg : 0 < g) (start : ℤ) :
    ∃ B ⊆ Icc start (start + (g*M : ℕ) - 1),
      B.card ≤ k ∧ (g : ℤ)^n * N ∣ ∏ b ∈ B, b := by
  classical
  let q := (start-1)/(g : ℤ)
  let I := Icc (q+1) (q+1+(M : ℤ)-1)
  have length : I.card = M := by simp [I,Int.card_Icc]
  obtain ⟨B,sub,count,dvd⟩ := cover (q+1)
  change B ⊆ I at sub
  obtain ⟨T,bt,ti,card⟩ := Finset.exists_subsuperset_card_eq sub
    (le_max_left B.card n) (max_le (Finset.card_le_card sub) (length ▸ fits))
  have pos : (0 : ℤ) < g := by exact_mod_cast hg
  let e : ℤ ↪ ℤ := ⟨fun t => (g : ℤ)*t, fun _ _ h => mul_left_cancel₀ pos.ne' h⟩
  refine ⟨T.map e, ?_, by simpa [card] using max_le count budget, ?_⟩
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (ti ht)
    have lower := mul_le_mul_of_nonneg_left lo pos.le
    have upper := mul_le_mul_of_nonneg_left hi pos.le
    have split : (start-1) % (g : ℤ) + (g : ℤ)*q = start-1 :=
      Int.emod_add_mul_ediv _ _
    have rem₀ := Int.emod_nonneg (start-1) pos.ne'
    have rem₁ := Int.emod_lt_of_pos (start-1) pos
    apply Finset.mem_Icc.mpr
    change start ≤ (g : ℤ)*t ∧ (g : ℤ)*t ≤ start + (↑(g*M) : ℤ) - 1
    push_cast
    exact ⟨by nlinarith only [lower,split,rem₁], by nlinarith only [upper,split,rem₀]⟩
  · have exponents : n ≤ T.card := card ▸ le_max_right _ _
    have product := dvd.trans (Finset.prod_dvd_prod_of_subset B T id bt)
    rw [Finset.prod_map]
    change (g : ℤ)^n * N ∣ ∏ t ∈ T, (g : ℤ)*t
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    exact mul_dvd_mul (pow_dvd_pow (g : ℤ) exponents) product

/-- A uniform bound after removing any common positive factor of the moduli.
It depends on the largest reduced modulus and the prime factors of the reduced
moduli. The reduced inputs may include one. -/
theorem scaledFactorBound (A : Finset ℕ) (hA : A.Nonempty) (positive : ∀ a ∈ A, 0 < a)
    (g : ℕ) (hg : 0 < g) (start : ℤ) :
    ∃ B ⊆ Icc start (start + (g*A.max' hA : ℕ) - 1),
      B.card ≤ max A.card (min (A.max' hA) (∑ a ∈ A, a.primeFactors.card)) ∧
      ((∏ a ∈ A, g*a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  classical
  let M := A.max' hA
  let w := ∑ a ∈ A, a.primeFactors.card
  have bounded : A ⊆ Icc 1 M := fun a ha =>
    Finset.mem_Icc.mpr ⟨positive a ha,A.le_max' a ha⟩
  have fits : A.card ≤ M := by simpa using Finset.card_le_card bounded
  have cover (s : ℤ) : ∃ B ⊆ Icc s (s + (M : ℤ) - 1),
      B.card ≤ max A.card (min M w) ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
    obtain ⟨B,sub,count,dvd⟩ := positiveIntegerIntervalCover A hA positive s
    have len : (Icc s (s + (M : ℤ) - 1)).card = M := by simp [Int.card_Icc]
    have short : B.card ≤ M := len ▸ Finset.card_le_card sub
    exact ⟨B,sub,(le_min short count).trans (le_max_right _ _),dvd⟩
  obtain ⟨B,sub,count,dvd⟩ := scaleIntervalCover fits (le_max_left A.card (min M w))
    cover g hg start
  refine ⟨B,sub,count,?_⟩
  rw [Finset.prod_mul_distrib,Finset.prod_const,Nat.cast_mul,Nat.cast_pow]
  exact dvd

/-- The full proposed cardinality bound holds for every positive dilation
of an input set with either small maximum or small average prime-factor count. -/
theorem scaledTwoPerInput (A : Finset ℕ) (hA : A.Nonempty) (positive : ∀ a ∈ A, 0 < a)
    (small : A.max' hA ≤ 2*A.card ∨ (∑ a ∈ A, a.primeFactors.card) ≤ 2*A.card)
    (g : ℕ) (hg : 0 < g) (start : ℤ) :
    ∃ B ⊆ Icc start (start + (g*A.max' hA : ℕ) - 1),
      B.card ≤ 2*A.card ∧ ((∏ a ∈ A, g*a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  obtain ⟨B,sub,count,dvd⟩ := scaledFactorBound A hA positive g hg start
  exact ⟨B,sub,count.trans (max_le (by omega) (min_le_iff.mpr small)),dvd⟩

end PrizeFormalizations.Erdos708

/-- info: 'PrizeFormalizations.Erdos708.scaleIntervalCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.scaleIntervalCover

/-- info: 'PrizeFormalizations.Erdos708.scaledTwoPerInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.scaledTwoPerInput
