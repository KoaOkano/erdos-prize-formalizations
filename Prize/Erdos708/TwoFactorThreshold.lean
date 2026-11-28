import Prize.Erdos708.IntegerIntervals
import Prize.Erdos708.Sharpness

/-! # Exact asymptotic coefficient for inputs with at most two distinct prime factors -/

open Finset Filter
open scoped BigOperators Topology

namespace PrizeFormalizations.Erdos708

/-- Uniform at-most budget for n distinct moduli, each at least two and
each with at most two distinct prime factors. Starts are arbitrary integers. -/
def TwoFactorBudget (n k : ℕ) : Prop :=
  ∀ (A : Finset ℕ) (hA : A.Nonempty), A.card = n → (∀ a ∈ A, 2 ≤ a) →
    (∀ a ∈ A, a.primeFactors.card ≤ 2) → ∀ z : ℤ,
    ∃ B ⊆ Icc z (z + (A.max' hA : ℤ) - 1),
      B.card ≤ k ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b

private lemma twoFactorUpper (n : ℕ) : TwoFactorBudget n (2*n) := by
  rintro A hA rfl large few z
  exact twoPrimeFactors A hA large few z

/-- Least uniform at-most budget for `TwoFactorBudget`. -/
noncomputable def twoFactorThreshold (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ k, TwoFactorBudget n k from ⟨2*n,twoFactorUpper n⟩)

/-- Finite two-sided estimates. The lower examples are squarefree semiprimes.
The upper bound allows arbitrary positive prime exponents. -/
theorem twoFactorBounds (n : ℕ) (hn : 0 < n) : twoFactorThreshold n ≤ 2*n ∧
    2*n ≤ twoFactorThreshold n + 4*(n.sqrt+1) := by
  classical
  have valid : TwoFactorBudget n (twoFactorThreshold n) := Nat.find_spec _
  refine ⟨Nat.find_min' _ (twoFactorUpper n),?_⟩
  obtain ⟨A,hA,card,parts,start,positive,lower⟩ := semiprimeLowerExamples n hn
  have large (a : ℕ) (ha : a ∈ A) : 2 ≤ a := by
    obtain ⟨p,q,hp,hq,_,rfl⟩ := parts a ha
    exact hp.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos)
  have few (a : ℕ) (ha : a ∈ A) : a.primeFactors.card ≤ 2 := by
    obtain ⟨p,q,hp,hq,pq,rfl⟩ := parts a ha
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors]
    simpa using Finset.card_union_le ({p} : Finset ℕ) {q}
  obtain ⟨B,sub,count,divides⟩ := valid A hA card large few start
  have nonneg (b : ℤ) (hb : b ∈ B) : 0 ≤ b := by
    have lo := (Finset.mem_Icc.mp (sub hb)).1
    omega
  have inj : Set.InjOn Int.toNat (B : Set ℤ) := by
    intro x hx y hy h
    have := congrArg (fun n : ℕ => (n : ℤ)) h
    simpa only [Int.toNat_of_nonneg (nonneg x hx),Int.toNat_of_nonneg (nonneg y hy)] using this
  let T := B.image Int.toNat
  have inside : T ⊆ Icc start (start + A.max' hA - 1) := by
    intro t ht
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (sub hb)
    have := Int.toNat_of_nonneg (nonneg b hb)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have prodEq : ((∏ t ∈ T, t : ℕ) : ℤ) = ∏ b ∈ B, b := by
    rw [show ∏ t ∈ T, t = ∏ b ∈ B, b.toNat from Finset.prod_image inj,Nat.cast_prod]
    exact Finset.prod_congr rfl (fun b hb => Int.toNat_of_nonneg (nonneg b hb))
  have hprod : (∏ a ∈ A, a) ∣ ∏ t ∈ T, t :=
    Int.natCast_dvd_natCast.mp (prodEq ▸ divides)
  have small : T.card ≤ twoFactorThreshold n := Finset.card_image_le.trans count
  exact (lower T inside hprod).trans (Nat.add_le_add_right small _)

/-- The lower estimate also applies to every uniform budget for unrestricted
inputs in the original at-most problem. -/
theorem generalLowerBound (n k : ℕ) (hn : 0 < n)
    (cover : ∀ (A : Finset ℕ) (hA : A.Nonempty), A.card = n → (∀ a ∈ A, 2 ≤ a) →
      ∀ z : ℤ, ∃ B ⊆ Icc z (z + (A.max' hA : ℤ) - 1),
        B.card ≤ k ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b) :
    2*n ≤ k + 4*(n.sqrt+1) := by
  classical
  have budget : TwoFactorBudget n k := fun A hA card large _ => cover A hA card large
  have least : twoFactorThreshold n ≤ k := Nat.find_min' _ budget
  exact (twoFactorBounds n hn).2.trans (Nat.add_le_add_right least _)

/-- The optimal worst-case number of positions divided by n tends to two
on this input class. -/
theorem twoFactorThreshold_limit :
    Tendsto (fun n : ℕ => (twoFactorThreshold n : ℝ)/(n : ℝ)) atTop (𝓝 2) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨t,ht⟩ := exists_nat_gt (8/ε)
  have htpos : 0 < t := by
    have : (0 : ℝ) < t := lt_trans (by positivity : (0 : ℝ) < 8/ε) ht
    exact_mod_cast this
  refine ⟨t^2,?_⟩
  intro n hn
  have positive : 0 < n := lt_of_lt_of_le (pow_pos htpos 2) hn
  have htS := Nat.le_sqrt'.mpr hn
  have hs : (1 : ℝ) ≤ n.sqrt := by exact_mod_cast (show 1 ≤ n.sqrt by omega)
  have sPos : (0 : ℝ) < n.sqrt := by linarith
  have scale : 8 < ε*(n.sqrt : ℝ) := by
    have step := (div_lt_iff₀ hε).mp ht
    have mono := mul_le_mul_of_nonneg_left (by exact_mod_cast htS : (t : ℝ) ≤ n.sqrt) hε.le
    nlinarith only [step,mono]
  have negligible : 4*((n.sqrt : ℝ)+1) < ε*(n : ℝ) := calc
    4*((n.sqrt : ℝ)+1) ≤ 8*n.sqrt := by linarith
    _ < (ε*(n.sqrt : ℝ))*n.sqrt := mul_lt_mul_of_pos_right scale sPos
    _ ≤ ε*(n : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sqrt_le n) hε.le
  obtain ⟨upper,lower⟩ := twoFactorBounds n positive
  have pos : (0 : ℝ) < n := by exact_mod_cast positive
  have hi : (twoFactorThreshold n : ℝ)/n ≤ 2 := (div_le_iff₀ pos).mpr (by exact_mod_cast upper)
  have low : (2 : ℝ)*n ≤ twoFactorThreshold n + 4*((n.sqrt : ℝ)+1) := by exact_mod_cast lower
  have below : 2-ε < (twoFactorThreshold n : ℝ)/n := (lt_div_iff₀ pos).mpr (by linarith)
  change dist ((twoFactorThreshold n : ℝ)/n) 2 < ε
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hi)]
  linarith

end PrizeFormalizations.Erdos708

/-- info: 'PrizeFormalizations.Erdos708.generalLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.generalLowerBound

/-- info: 'PrizeFormalizations.Erdos708.twoFactorThreshold_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.twoFactorThreshold_limit
