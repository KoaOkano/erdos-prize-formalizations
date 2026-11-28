import Prize.Erdos708.Scaling

/-! # Reduction of the interval product problem to inputs with gcd one -/

open Finset
open scoped BigOperators

namespace PrizeFormalizations.Erdos708

/-- For a fixed cardinality and a budget at least that cardinality, it
suffices to treat positive inputs with gcd one. The reduced set has the
same cardinality. Its elements can include one when the gcd is an input. -/
theorem reduceToGcdOne (A : Finset ℕ) (hA : A.Nonempty) (positive : ∀ a ∈ A, 0 < a)
    (k : ℕ) (budget : A.card ≤ k)
    (primitive : ∀ (R : Finset ℕ) (hR : R.Nonempty), R.card = A.card →
      (∀ r ∈ R, 0 < r) → R.gcd id = 1 → ∀ z : ℤ,
      ∃ B ⊆ Icc z (z + (R.max' hR : ℤ) - 1),
        B.card ≤ k ∧ ((∏ r ∈ R, r : ℕ) : ℤ) ∣ ∏ b ∈ B, b)
    (start : ℤ) : ∃ B ⊆ Icc start (start + (A.max' hA : ℤ) - 1),
      B.card ≤ k ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  classical
  let d := A.gcd id
  let R := A.image (fun a => a/d)
  have hR : R.Nonempty := hA.image _
  have divides {a : ℕ} (ha : a ∈ A) : d ∣ a := Finset.gcd_dvd ha
  have recover {a : ℕ} (ha : a ∈ A) : d*(a/d) = a := Nat.mul_div_cancel' (divides ha)
  let a₀ := hA.choose
  have ha₀ : a₀ ∈ A := hA.choose_spec
  have hd := Nat.pos_of_dvd_of_pos (divides ha₀) (positive a₀ ha₀)
  have injective : Set.InjOn (fun a : ℕ => a/d) (A : Set ℕ) := by
    intro x hx y hy eq
    simpa only [recover hx,recover hy] using congrArg (d*·) eq
  have card : R.card = A.card := Finset.card_image_of_injOn injective
  have positiveR (r : ℕ) (hr : r ∈ R) : 0 < r := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    exact Nat.div_pos (Nat.le_of_dvd (positive a ha) (divides ha)) hd
  have gcdR : R.gcd id = 1 := by
    change (A.image (fun a => a/d)).gcd id = 1
    rw [← Finset.gcd_eq_gcd_image]
    exact Finset.gcd_div_id_eq_one ha₀ (positive a₀ ha₀).ne'
  have maximum : d*R.max' hR = A.max' hA := by
    have mono : Monotone (fun a : ℕ => a/d) := fun _ _ h => Nat.div_le_div_right h
    rw [show R.max' hR = (A.max' hA)/d from Finset.max'_image mono A hR]
    exact recover (A.max'_mem hA)
  have range : R ⊆ Icc 1 (R.max' hR) :=
    fun r hr => Finset.mem_Icc.mpr ⟨positiveR r hr,R.le_max' _ hr⟩
  have fits : A.card ≤ R.max' hR := by simpa [card] using Finset.card_le_card range
  have product : ∏ a ∈ A, a = d^A.card * ∏ r ∈ R, r := by
    calc ∏ a ∈ A, a = ∏ a ∈ A, d*(a/d) := Finset.prod_congr rfl fun a ha => (recover ha).symm
         _ = d^A.card * ∏ a ∈ A, a/d := by rw [Finset.prod_mul_distrib,Finset.prod_const]
         _ = _ := by rw [show ∏ r ∈ R, r = ∏ a ∈ A, a/d from Finset.prod_image injective]
  obtain ⟨B,sub,count,dvd⟩ := scaleIntervalCover fits budget
    (primitive R hR card positiveR gcdR) d hd start
  rw [maximum] at sub
  exact ⟨B,sub,count,by rw [product,Nat.cast_mul,Nat.cast_pow]; exact dvd⟩

end PrizeFormalizations.Erdos708

/-- info: 'PrizeFormalizations.Erdos708.reduceToGcdOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.reduceToGcdOne
