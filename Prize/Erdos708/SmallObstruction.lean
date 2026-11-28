import Mathlib

/-! # A single interval requiring at least n+2 selections for 6 ≤ n ≤ 25

The six mandatory inputs are the edges of Haoyu Chen's complete bipartite
prime construction. Further multiples of 41 raise the demand one at a time.
-/

open Finset
open scoped BigOperators

namespace PrizeFormalizations.Erdos708

private abbrev center : ℕ := 671734004666293
private abbrev start : ℕ := center-795
private abbrev core : Finset ℕ := {1189,1247,1271,1333,1517,1591}
private def pool := core ∪ (Icc 1 19).image (41*·)
private def hit (p b : ℕ) := if p ∣ b then 1 else 0
private def away (p b : ℕ) := if b = center then 0 else hit p b

private def profile (b : ℕ) : Prop :=
  ¬ 41^2 ∣ b ∧ ¬ 43^2 ∣ b ∧
  away 29 b + away 31 b + away 37 b + hit 41 b + hit 43 b ≤
    1 + (if b = center then 1 else 0)

private instance (b : ℕ) : Decidable (profile b) := by unfold profile; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem intervalProfiles : ∀ i : Fin 1591, profile (start+i) := by decide +kernel

private lemma memberProfile {b : ℕ} (hb : b ∈ Icc start (start+1591-1)) : profile b := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hb
  let i : Fin 1591 := ⟨b-start,by omega⟩
  have eq : start + (i : ℕ) = b := by dsimp [i]; omega
  exact eq ▸ intervalProfiles i

private lemma oneValuation {p b : ℕ} (prime : p.Prime) (nz : b ≠ 0) (sq : ¬p^2 ∣ b) :
    b.factorization p ≤ hit p b := by
  by_cases h : p ∣ b
  · have bound : ¬ 2 ≤ b.factorization p := fun h => sq ((prime.pow_dvd_iff_le_factorization nz).mpr h)
    simp [hit,h]; omega
  · simp [hit,h,Nat.factorization_eq_zero_of_not_dvd h]

private lemma needsAway {p : ℕ} {B : Finset ℕ} (prime : p.Prime) (sq : ¬p^2 ∣ center)
    (positive : ∀ b ∈ B, b ≠ 0) (demand : p^2 ∣ ∏ b ∈ B, b) : 1 ≤ ∑ b ∈ B, away p b := by
  by_contra! small
  have nz := Finset.prod_ne_zero_iff.mpr positive
  have high := (prime.pow_dvd_iff_le_factorization nz).mp demand
  rw [Nat.factorization_prod_apply positive] at high
  have bound (b : ℕ) (hb : b ∈ B) : b.factorization p ≤ if b = center then 1 else 0 := by
    by_cases eq : b = center
    · subst b
      have h := oneValuation prime (positive _ hb) sq
      simp [hit] at h
      split_ifs at h <;> simp <;> omega
    · have h := Finset.single_le_sum (f := away p) (fun _ _ => Nat.zero_le _) hb
      have missing : ¬ p ∣ b := by
        intro d
        rw [show away p b = 1 by simp [away,hit,eq,d]] at h
        omega
      simp [eq,Nat.factorization_eq_zero_of_not_dvd missing]
  have total := Finset.sum_le_sum bound
  have cap : (∑ b ∈ B, if b = center then 1 else 0) ≤ 1 := by
    by_cases hc : center ∈ B <;> simp [hc]
  have := total.trans cap
  omega

/-- A fixed six-input obstruction extends through 25 inputs by adding
multiples of one high-demand prime. The maximum and interval stay fixed. -/
theorem smallLowerExamples (n : ℕ) (six : 6 ≤ n) (small : n ≤ 25) :
    ∃ (A : Finset ℕ) (hA : A.Nonempty), A.card = n ∧ (∀ a ∈ A, 2 ≤ a) ∧
      ∃ s : ℕ, ∀ B ⊆ Icc s (s + A.max' hA - 1),
        (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) → n+2 ≤ B.card := by
  classical
  have cc : core.card = 6 := by decide
  have cp : pool.card = 25 := by decide
  have inc : core ⊆ pool := Finset.subset_union_left
  obtain ⟨A,base,sub,card⟩ := Finset.exists_subsuperset_card_eq inc (cc ▸ six) (cp ▸ small)
  have top : 1591 ∈ A := base (by decide)
  have hA : A.Nonempty := ⟨_,top⟩
  have allowed : ∀ a ∈ pool, 2 ≤ a ∧ a ≤ 1591 ∧ (41 ∣ a ∨ 43 ∣ a) := by decide
  have maximum : A.max' hA = 1591 := le_antisymm
    (allowed _ (sub (A.max'_mem hA))).2.1 (A.le_max' _ top)
  refine ⟨A,hA,card,fun a ha => (allowed a (sub ha)).1,start,?_⟩
  rw [maximum]
  intro B inBlock cover
  have positiveB (b : ℕ) (hb : b ∈ B) : b ≠ 0 :=
    ((show 0 < start by decide).trans_le (Finset.mem_Icc.mp (inBlock hb)).1).ne'
  have positiveA (a : ℕ) (ha : a ∈ A) : a ≠ 0 := by have := (allowed a (sub ha)).1; omega
  have mono := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr positiveA)
    (Finset.prod_ne_zero_iff.mpr positiveB)).mpr cover
  have countHigh (a : ℕ) (ha : a ∈ A) : 1 ≤ a.factorization 41 + a.factorization 43 := by
    rcases (allowed a (sub ha)).2.2 with u|v
    · have := (by decide : Nat.Prime 41).factorization_pos_of_dvd (positiveA a ha) u; omega
    · have := (by decide : Nat.Prime 43).factorization_pos_of_dvd (positiveA a ha) v; omega
  have p41 := mono 41
  have p43 := mono 43
  simp only [Nat.factorization_prod_apply positiveB,Nat.factorization_prod_apply positiveA] at p41 p43
  have highA := Finset.sum_le_sum countHigh
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,card] at highA
  have highB41 := Finset.sum_le_sum fun b (hb : b ∈ B) =>
    oneValuation (p := 41) (by decide) (positiveB b hb) (memberProfile (inBlock hb)).1
  have highB43 := Finset.sum_le_sum fun b (hb : b ∈ B) =>
    oneValuation (p := 43) (by decide) (positiveB b hb) (memberProfile (inBlock hb)).2.1
  have supply : (∏ a ∈ core, a) ∣ ∏ b ∈ B, b :=
    (Finset.prod_dvd_prod_of_subset core A id base).trans cover
  have low29 := needsAway (p := 29) (by decide) (by decide) positiveB
    ((show 29^2 ∣ ∏ a ∈ core, a by decide).trans supply)
  have low31 := needsAway (p := 31) (by decide) (by decide) positiveB
    ((show 31^2 ∣ ∏ a ∈ core, a by decide).trans supply)
  have low37 := needsAway (p := 37) (by decide) (by decide) positiveB
    ((show 37^2 ∣ ∏ a ∈ core, a by decide).trans supply)
  have total := Finset.sum_le_sum fun b (hb : b ∈ B) => (memberProfile (inBlock hb)).2.2
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at total
  by_cases hc : center ∈ B <;> simp [hc] at total <;> omega

end PrizeFormalizations.Erdos708
