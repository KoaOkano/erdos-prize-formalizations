import Mathlib

/-! # Covering prime-factor demand using one position per factor

This is a finite-set formulation of the selection argument in §3 of
Qingzhen Hu's 2026 manuscript on the interval product problem.
-/

open Finset
open scoped BigOperators

namespace PrizeFormalizations.Erdos708

private def multiples (I : Finset ℤ) (d : ℕ) := I.filter fun z => d ∣ z.natAbs

private theorem paidByMultiples (I B : Finset ℤ) {d : ℕ} (allUsed : multiples I d ⊆ B) :
    d ^ (multiples I d).card ∣ ∏ z ∈ B, z.natAbs := by
  have h := Finset.prod_dvd_prod_of_dvd (s := multiples I d) (fun _ : ℤ => d) Int.natAbs
    (fun z hz => (Finset.mem_filter.mp hz).2)
  exact (by simpa using h : d ^ (multiples I d).card ∣ ∏ z ∈ multiples I d, z.natAbs).trans
    (Finset.prod_dvd_prod_of_subset _ _ Int.natAbs allUsed)

/-- In a window without zero, each indexed factor may be replaced by a smaller
required factor when every multiple of the full factor has already been used.
Any missing exponent must then have its entire demand paid by those multiples. -/
private theorem selectFactors {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (part core : ι → ℕ) (I : Finset ℤ) (nonzero : ∀ z ∈ I, z ≠ 0)
    (parts : ∀ i ∈ S, part i ≠ 0) (cores : ∀ i ∈ S, core i ≠ 0)
    (enough : ∀ i ∈ S, S.card ≤ (multiples I (core i)).card)
    (saturated : ∀ i ∈ S, ∀ p, (core i).factorization p < (part i).factorization p →
      (∏ j ∈ S, part j).factorization p ≤ (multiples I (part i)).card * (part i).factorization p) :
    ∃ B ⊆ I, B.card ≤ S.card ∧ (∏ i ∈ S, part i) ∣ ∏ z ∈ B, z.natAbs := by
  classical
  have sourceNZ {U : Finset ι} (sub : U ⊆ S) : (∏ i ∈ U, part i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => parts i (sub hi)
  have blockNZ {B : Finset ℤ} (sub : B ⊆ I) : (∏ z ∈ B, z.natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun z hz => Int.natAbs_ne_zero.mpr (nonzero z (sub hz))
  have go (U : Finset ι) : U ⊆ S →
      ∃ B ⊆ I, B.card ≤ U.card ∧ (∏ i ∈ U, part i) ∣ ∏ z ∈ B, z.natAbs := by
    induction U using Finset.induction_on with
    | empty => intro _; exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    | @insert i U fresh ih =>
      intro sub
      have hi := sub (Finset.mem_insert_self i U)
      have subU := Finset.Subset.trans (Finset.subset_insert i U) sub
      obtain ⟨B, inside, size, covered⟩ := ih subU
      have addSize {z : ℤ} (hz : z ∉ B) : (insert z B).card ≤ (insert i U).card := by
        simpa [Finset.card_insert_of_notMem, hz, fresh] using size
      by_cases available : ∃ z ∈ multiples I (part i), z ∉ B
      · obtain ⟨z, hz, unused⟩ := available
        obtain ⟨within, full⟩ := Finset.mem_filter.mp hz
        refine ⟨insert z B, Finset.insert_subset within inside, addSize unused, ?_⟩
        simpa [Finset.prod_insert fresh, Finset.prod_insert unused] using mul_dvd_mul full covered
      · have used : multiples I (part i) ⊆ B := by
          intro z hz
          by_contra missing
          exact available ⟨z, hz, missing⟩
        have capacity := enough i hi
        have sizeU := Finset.card_le_card sub
        rw [Finset.card_insert_of_notMem fresh] at sizeU
        obtain ⟨z, hz, unused⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by omega : B.card < (multiples I (core i)).card)
        obtain ⟨within, coreDvd⟩ := Finset.mem_filter.mp hz
        have enlarged := Finset.insert_subset within inside
        refine ⟨insert z B, enlarged, addSize unused, ?_⟩
        apply (Nat.factorization_le_iff_dvd (sourceNZ sub) (blockNZ enlarged)).mp
        intro p
        by_cases missing : (core i).factorization p < (part i).factorization p
        · have total := (Nat.factorization_le_iff_dvd (sourceNZ sub) (sourceNZ (Finset.Subset.rfl))).mpr
            (Finset.prod_dvd_prod_of_subset _ _ part sub) p
          have paid := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (parts i hi)) (blockNZ enlarged)).mpr
            (paidByMultiples I (insert z B) (used.trans (Finset.subset_insert z B))) p
          rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] at paid
          exact total.trans ((saturated i hi p missing).trans paid)
        · have hc := (Nat.factorization_le_iff_dvd (cores i hi)
            (Int.natAbs_ne_zero.mpr (nonzero z within))).mpr coreDvd p
          have hold := (Nat.factorization_le_iff_dvd (sourceNZ subU) (blockNZ inside)).mpr covered p
          simp only [Finset.prod_insert fresh, Finset.prod_insert unused,
            Nat.factorization_mul (parts i hi) (sourceNZ subU),
            Nat.factorization_mul (Int.natAbs_ne_zero.mpr (nonzero z within)) (blockNZ inside),
            Finsupp.add_apply]
          omega
  exact go S Finset.Subset.rfl

/-- A block of length M contains at least floor(M/d) multiples of d, for any signed start. -/
private theorem windowMultiples (start : ℤ) (M d : ℕ) (hd : 0 < d) :
    M / d ≤ (multiples (Icc start (start + (M : ℤ) - 1)) d).card := by
  let q := (start - 1) / (d : ℤ)
  let f (i : ℕ) := (q + (i : ℤ)) * d
  have pos : (0 : ℤ) < d := by exact_mod_cast hd
  have split : (start - 1) % (d : ℤ) + (d : ℤ)*q = start - 1 := Int.emod_add_mul_ediv _ _
  have rem₀ := Int.emod_nonneg (start - 1) pos.ne'
  have rem₁ := Int.emod_lt_of_pos (start - 1) pos
  have last : ((M/d : ℕ) : ℤ) * d ≤ (M : ℤ) := by exact_mod_cast Nat.div_mul_le_self M d
  have count : (Icc 1 (M / d)).card = M / d := by simp
  rw [← count]
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hi
    have a : (1 : ℤ) * d ≤ (i : ℤ) * d := by exact_mod_cast Nat.mul_le_mul_right d lo
    have b : (i : ℤ) * d ≤ ((M/d : ℕ) : ℤ) * d := by exact_mod_cast Nat.mul_le_mul_right d hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, Int.ofNat_dvd_left.mp (dvd_mul_left _ _)⟩
    dsimp [f]
    constructor <;> nlinarith only [a,b,split,rem₀,rem₁,last]
  · intro i _ j _ eq
    dsimp [f] at eq
    exact_mod_cast add_left_cancel (mul_right_cancel₀ pos.ne' eq)

/-- A numerical one-position-per-factor criterion for every signed interval of length M.
The index set allows the same positive factor to occur repeatedly. -/
theorem intervalFactorDemand {ι : Type*} [DecidableEq ι] (S : Finset ι) (ne : S.Nonempty)
    (part core : ι → ℕ) (M : ℕ) (start : ℤ)
    (parts : ∀ i ∈ S, 0 < part i) (cores : ∀ i ∈ S, 0 < core i)
    (small : ∀ i ∈ S, S.card * core i ≤ M)
    (demand : ∀ i ∈ S, ∀ p, (core i).factorization p < (part i).factorization p →
      (∏ j ∈ S, part j).factorization p ≤ M / part i * (part i).factorization p) :
    ∃ B ⊆ Icc start (start + (M : ℤ) - 1), B.card ≤ S.card ∧
      ((∏ i ∈ S, part i : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  classical
  let I := Icc start (start + (M : ℤ) - 1)
  by_cases zero : 0 ∈ I
  · exact ⟨{0}, Finset.singleton_subset_iff.mpr zero, by simpa using ne.card_pos, by simp⟩
  · obtain ⟨B, inside, count, paid⟩ := selectFactors S part core I
      (fun z hz eq => zero (eq ▸ hz)) (fun i hi => (parts i hi).ne') (fun i hi => (cores i hi).ne')
      (fun i hi => ((Nat.le_div_iff_mul_le (cores i hi)).mpr (small i hi)).trans
        (windowMultiples start M _ (cores i hi)))
      (fun i hi p h => (demand i hi p h).trans
        (Nat.mul_le_mul_right _ (windowMultiples start M _ (parts i hi))))
    refine ⟨B, inside, count, Int.ofNat_dvd_left.mpr ?_⟩
    change (∏ i ∈ S, part i) ∣ Int.natAbsHom (∏ b ∈ B, b)
    rw [map_prod]
    simpa only [show ∀ z : ℤ, Int.natAbsHom z = z.natAbs from fun _ => rfl] using paid

/-- The part of a carrying every prime it shares with another input, with full exponents. -/
def sharedPart (A : Finset ℕ) (a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors.filter (fun p => ∃ b ∈ A.erase a, p ∣ b), p ^ a.factorization p

private theorem sharedPart_pos (A : Finset ℕ) (a : ℕ) : 0 < sharedPart A a :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

/-- One position per input suffices if the shared prime part of every input is at most M/n. -/
theorem sharedPartCover (A : Finset ℕ) (ne : A.Nonempty) (pos : ∀ a ∈ A, 0 < a)
    (fits : ∀ a ∈ A, A.card * sharedPart A a ≤ A.max' ne) (start : ℤ) :
    ∃ B ⊆ Icc start (start + (A.max' ne : ℤ) - 1), B.card ≤ A.card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  classical
  apply intervalFactorDemand A ne id (sharedPart A) _ start pos (fun a _ => sharedPart_pos A a) fits
  intro a ha p missing
  change (sharedPart A a).factorization p < a.factorization p at missing
  have pmem : p ∈ a.primeFactors := by
    by_contra absent
    have zero : a.factorization p = 0 := by simpa [← Nat.support_factorization] using absent
    omega
  have prime := Nat.prime_of_mem_primeFactors pmem
  have unique (b : ℕ) (hb : b ∈ A) (different : b ≠ a) : ¬ p ∣ b := by
    intro divides
    have index : p ∈ a.primeFactors.filter (fun q => ∃ v ∈ A.erase a, q ∣ v) :=
      Finset.mem_filter.mpr ⟨pmem, b, Finset.mem_erase.mpr ⟨different, hb⟩, divides⟩
    have full : p ^ a.factorization p ∣ sharedPart A a :=
      Finset.dvd_prod_of_mem (fun q => q ^ a.factorization q) index
    exact (not_le_of_gt missing) ((prime.pow_dvd_iff_le_factorization (sharedPart_pos A a).ne').mp full)
  change (∏ b ∈ A, b).factorization p ≤ A.max' ne / a * a.factorization p
  rw [Nat.factorization_prod_apply (fun b hb => (pos b hb).ne'), Finset.sum_eq_single a]
  · have enough : 1 ≤ A.max' ne / a := (Nat.le_div_iff_mul_le (pos a ha)).mpr (by simpa using A.le_max' a ha)
    simpa only [one_mul] using Nat.mul_le_mul_right (a.factorization p) enough
  · exact fun b hb diff => Nat.factorization_eq_zero_of_not_dvd (unique b hb diff)
  · exact fun absent => (absent ha).elim

end PrizeFormalizations.Erdos708

/-- info: 'PrizeFormalizations.Erdos708.intervalFactorDemand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.intervalFactorDemand

/-- info: 'PrizeFormalizations.Erdos708.sharedPartCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.sharedPartCover
