import Prize.Erdos708.Sharpness
import Prize.Erdos708.SmallObstruction

/-! # Failure of a common exact cardinality in the interval product problem -/

open Finset
open scoped BigOperators

namespace PrizeFormalizations.Erdos708

/-- Exact cardinality for every input and interval, as in the pinned statement. -/
def UniformExactSize (n k : ℕ) : Prop :=
    ∀ (A : Finset ℕ) (hA : A.Nonempty), A.card = n → (∀ a ∈ A, 2 ≤ a) →
      ∀ I : Finset ℕ, (∃ start : ℕ, I = Icc start (start + A.max' hA - 1)) →
        ∃ B ⊆ I, B.card = k ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b

/-- The input {2,…,n+1} caps every common exact size, independently of divisibility. -/
theorem exactSizeCap {n k : ℕ} (positive : 0 < n) (uniform : UniformExactSize n k) :
    k ≤ n+1 := by
  classical
  let U := Icc 2 (n+1)
  have top : n+1 ∈ U := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have hU : U.Nonempty := ⟨n+1,top⟩
  have maximum : U.max' hU = n+1 :=
    le_antisymm (Finset.mem_Icc.mp (U.max'_mem hU)).2 (U.le_max' _ top)
  have size : U.card = n := by simp [U,Nat.card_Icc]
  obtain ⟨B,sub,card,_⟩ := uniform U hU size (fun _ ha => (Finset.mem_Icc.mp ha).1)
    (Icc 1 (1+U.max' hU-1)) ⟨1,rfl⟩
  simpa [card,maximum,Nat.card_Icc] using Finset.card_le_card sub

/-- The lower examples force k > n+1 for every n ≥ 6. -/
theorem noUniformExactSize (n : ℕ) (six : 6 ≤ n) (k : ℕ) : ¬ UniformExactSize n k := by
  classical
  intro uniform
  have short := exactSizeCap (by omega : 0 < n) uniform
  by_cases finiteRange : n ≤ 25
  · obtain ⟨A,hA,cardA,valid,s,lower⟩ := smallLowerExamples n six finiteRange
    obtain ⟨T,inside,sizeT,dvd⟩ := uniform A hA cardA valid
      (Icc s (s + A.max' hA - 1)) ⟨s,rfl⟩
    have := lower T inside dvd
    omega
  obtain ⟨A,hA,cardA,pairs,start,_,bound⟩ := semiprimeLowerExamples n (by omega)
  have valid (a : ℕ) (ha : a ∈ A) : 2 ≤ a := by
    obtain ⟨p,q,hp,hq,_,rfl⟩ := pairs a ha
    exact hp.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos)
  obtain ⟨T,subT,cardT,dvd⟩ := uniform A hA cardA valid
    (Icc start (start + A.max' hA - 1)) ⟨start,rfl⟩
  have long := bound T subT dvd
  rw [cardT] at long
  by_cases small : n.sqrt ≤ 5
  · omega
  · have six : 6 ≤ n.sqrt := by omega
    have h := Nat.mul_le_mul_right n.sqrt six
    nlinarith only [h,Nat.sqrt_le n,six,short,long]

end PrizeFormalizations.Erdos708

/-- info: 'PrizeFormalizations.Erdos708.noUniformExactSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.noUniformExactSize
