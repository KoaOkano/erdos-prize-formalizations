import Prize.Erdos708.HighDemand
import Prize.Erdos708.IntegerIntervals

/-! # A finite decision procedure for the uniform 2n bound at a fixed cardinality -/

open Finset
open scoped BigOperators

namespace PrizeFormalizations.Erdos708

/-- The unrestricted at-most assertion for n inputs, using all signed interval starts. -/
def UniformBudget (n k : ℕ) : Prop :=
  ∀ (A : Finset ℕ) (hA : A.Nonempty), A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ z : ℤ,
    ∃ B ⊆ Icc z (z + (A.max' hA : ℤ) - 1), B.card ≤ k ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b

attribute [-instance] Int.instConditionallyCompleteLinearOrder in
/-- Finite search over the remaining input sets, start residues and subsets of the interval. -/
def FiniteWindowCases (n k : ℕ) : Prop :=
  ∀ A ∈ (Icc 2 ((2*n)^3 - 1)).powersetCard n, k < A.sup id →
    ∀ s ∈ range (∏ a ∈ A, a), ∃ B ∈ (Icc (s : ℤ) ((s : ℤ) + ((A.sup id : ℕ) : ℤ) - 1)).powersetCard k,
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b

-- Select the computable integer order just for the decision procedure.
attribute [-instance] Int.instConditionallyCompleteLinearOrder in
instance (n k : ℕ) : Decidable (FiniteWindowCases n k) := by
  unfold FiniteWindowCases
  infer_instance

private theorem maximumAsSup (A : Finset ℕ) (hA : A.Nonempty) : A.sup id = A.max' hA :=
  le_antisymm (Finset.sup_le (fun a ha => A.le_max' a ha)) (Finset.le_sup (f := id) (A.max'_mem hA))

/-- Moving every position by the same multiple of the target preserves product divisibility. -/
private theorem shiftWindow {N : ℕ} {s t : ℤ} (congruent : s ≡ t [ZMOD (N : ℤ)])
    (M k : ℕ) (cover : ∃ B ⊆ Icc s (s + (M : ℤ) - 1), B.card ≤ k ∧ (N : ℤ) ∣ ∏ b ∈ B, b) :
    ∃ C ⊆ Icc t (t + (M : ℤ) - 1), C.card ≤ k ∧ (N : ℤ) ∣ ∏ c ∈ C, c := by
  classical
  obtain ⟨B, sub, count, paid⟩ := cover
  let shift : ℤ ↪ ℤ := ⟨fun b => b + (t-s), fun _ _ h => add_right_cancel h⟩
  have each (b : ℤ) : b ≡ shift b [ZMOD (N : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    change (N : ℤ) ∣ b + (t-s) - b
    simpa using congruent.dvd
  have product (T : Finset ℤ) :
      (∏ b ∈ T, b) ≡ (∏ b ∈ T, shift b) [ZMOD (N : ℤ)] := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert b T outside ih => simpa [Finset.prod_insert outside] using (each b).mul ih
  refine ⟨B.map shift, ?_, by simpa using count, ?_⟩
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp (sub hb)
    exact Finset.mem_Icc.mpr ⟨by change t ≤ b + (t-s); omega,
      by change b + (t-s) ≤ t+M-1; omega⟩
  · simpa [Finset.prod_map] using (product B).dvd_iff.mp paid

/-- For k ≥ 2n, the unrestricted budget at a fixed n is equivalent to finite computation.
Only the intermediate maxima k < M < (2n)³ need to be inspected. -/
theorem uniformBudget_iff_finiteWindowCases (n k : ℕ) (hn : 0 < n) (budget : 2*n ≤ k) :
    UniformBudget n k ↔ FiniteWindowCases n k := by
  classical
  constructor
  · intro universal A ha intermediate s _
    obtain ⟨bounds, size⟩ := Finset.mem_powersetCard.mp ha
    have ne : A.Nonempty := Finset.card_pos.mp (size ▸ hn)
    have large (a : ℕ) (inA : a ∈ A) := (Finset.mem_Icc.mp (bounds inA)).1
    have eq := maximumAsSup A ne
    obtain ⟨B, sub, card, paid⟩ := universal A ne size large (s : ℤ)
    rw [← eq] at sub
    have room : k ≤ (Icc (s : ℤ) ((s : ℤ) + ((A.sup id : ℕ) : ℤ) - 1)).card := by
      simpa [Int.card_Icc] using intermediate.le
    obtain ⟨C, enlarged, inside, sizeC⟩ := Finset.exists_subsuperset_card_eq sub card room
    exact ⟨C, Finset.mem_powersetCard.mpr ⟨inside, sizeC⟩, paid.trans
      (Finset.prod_dvd_prod_of_subset _ _ id enlarged)⟩
  · intro finite A ne size large z
    let M := A.max' ne
    let N := ∏ a ∈ A, a
    by_cases short : M ≤ k
    · obtain ⟨B, sub, _, paid⟩ := integerIntervalCover A ne large z
      have length : (Icc z (z + (M : ℤ) - 1)).card = M := by simp [Int.card_Icc]
      exact ⟨B, sub, (Finset.card_le_card sub).trans (length ▸ short), paid⟩
    by_cases long : (2*n)^3 ≤ M
    · obtain ⟨B, sub, card, paid⟩ := cubicMaximumCover A ne (fun a ha => by have := large a ha; omega)
        (size ▸ long) z
      exact ⟨B, sub, card.trans (size ▸ budget), paid⟩
    have test : A ∈ (Icc 2 ((2*n)^3-1)).powersetCard n :=
      Finset.mem_powersetCard.mpr ⟨fun a ha => Finset.mem_Icc.mpr ⟨large a ha, by
        have bounded : a ≤ M := A.le_max' a ha
        omega⟩, size⟩
    have nz : 0 < N := Finset.prod_pos (fun a ha => by have := large a ha; omega)
    have positive : (0 : ℤ) < N := by exact_mod_cast nz
    let s := (z % (N : ℤ)).toNat
    have residue : (s : ℤ) = z % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ positive.ne')
    have inRange : s ∈ range N := Finset.mem_range.mpr (by have := Int.emod_lt_of_pos z positive; omega)
    have maxEq : A.sup id = M := maximumAsSup A ne
    obtain ⟨B, inTest, paid⟩ := finite A test (by rw [maxEq]; omega) s inRange
    obtain ⟨inside, card⟩ := Finset.mem_powersetCard.mp inTest
    rw [maxEq] at inside
    apply shiftWindow (N := N) (s := (s : ℤ)) (by rw [residue]; exact Int.mod_modEq ..) M k
    exact ⟨B, inside, card.le, paid⟩

def checkUniformBudget (n k : ℕ) : Bool := decide (FiniteWindowCases n k)

#guard checkUniformBudget 1 2

theorem checkUniformBudget_correct (n k : ℕ) (hn : 0 < n) (hk : 2*n ≤ k) :
    checkUniformBudget n k = true ↔ UniformBudget n k := by
  simpa [checkUniformBudget] using (uniformBudget_iff_finiteWindowCases n k hn hk).symm

end PrizeFormalizations.Erdos708

/-- info: 'PrizeFormalizations.Erdos708.checkUniformBudget_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.checkUniformBudget_correct
