import Prize.Erdos708.ClosePrimes
import Prize.Erdos708.PrimeWeight

/-! # Semiprime examples attaining the leading constant two

The construction uses products of two disjoint sets of nearby primes, as in
the lower bound of Erdős and Surányi. Taking a subset gives every input size.
-/

open Finset
open scoped BigOperators

namespace PrizeFormalizations.Erdos708

/-- For each positive n there are n distinct products of two different primes
and a positive interval of the required length on which every cover needs at
least `2*n - 4*(sqrt n + 1)` elements. -/
theorem semiprimeLowerExamples (n : ℕ) (hn : 0 < n) :
    ∃ (A : Finset ℕ) (hA : A.Nonempty), A.card = n ∧
      (∀ a ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ a = p*q) ∧
      ∃ start : ℕ, 0 < start ∧ ∀ B ⊆ Icc start (start + A.max' hA - 1),
        (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) → 2*n ≤ B.card + 4*(n.sqrt+1) := by
  classical
  let m := n.sqrt+1
  obtain ⟨H,hH,S,cardS,close⟩ := closePrimeSet (2*m)
  obtain ⟨P,ps,cardP⟩ := Finset.exists_subset_card_eq (show m ≤ S.card by omega)
  let Q := S \ P
  have cardQ : Q.card = m := by simp [Q,Finset.card_sdiff_of_subset ps,cardP,cardS]; omega
  let multiply (v : ℕ × ℕ) := v.1*v.2
  let pool := (P ×ˢ Q).image multiply
  have injective : Set.InjOn multiply ((P ×ˢ Q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨p,q⟩ h₁ ⟨u,v⟩ h₂ eq
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp h₁
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp h₂
    change p*q = u*v at eq
    have prime := (close p (ps hp)).1
    have divides : p ∣ u*v := eq ▸ dvd_mul_right _ _
    rcases prime.dvd_mul.mp divides with left | right
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (close u (ps hu)).1).mp left
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left prime.pos eq)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (close v (Finset.mem_sdiff.mp hv).1).1).mp right
      exact ((Finset.mem_sdiff.mp hv).2 hp).elim
  have capacity : pool.card = m*m := by
    rw [show pool.card = (P ×ˢ Q).card from Finset.card_image_of_injOn injective,
      Finset.card_product,cardP,cardQ]
  obtain ⟨A,sub,cardA⟩ := Finset.exists_subset_card_eq
    (show n ≤ pool.card by rw [capacity]; exact (Nat.lt_succ_sqrt n).le)
  have hA : A.Nonempty := Finset.card_pos.mp (cardA ▸ hn)
  have parts (a : ℕ) (ha : a ∈ A) : ∃ p ∈ P, ∃ q ∈ Q, a = p*q := by
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp (sub ha)
    exact ⟨p,(Finset.mem_product.mp hpq).1,q,(Finset.mem_product.mp hpq).2,rfl⟩
  have pairs (a : ℕ) (ha : a ∈ A) : ∃ p ∈ S, ∃ q ∈ S, a = p*q := by
    obtain ⟨p,hp,q,hq,eq⟩ := parts a ha
    exact ⟨p,ps hp,q,(Finset.mem_sdiff.mp hq).1,eq⟩
  refine ⟨A,hA,cardA,?_,?_⟩
  · intro a ha
    obtain ⟨p,hp,q,hq,eq⟩ := parts a ha
    obtain ⟨qs,notP⟩ := Finset.mem_sdiff.mp hq
    exact ⟨p,q,(close p (ps hp)).1,(close q qs).1,fun e => notP (e ▸ hp),eq⟩
  · let M := A.max' hA
    let D := ∏ p ∈ S, p
    obtain ⟨p,hp,q,hq,factor⟩ := pairs M (A.max'_mem hA)
    have radius : M < 2*H^2 := by
      have bp := Nat.mul_le_mul (close p hp).2.2 (close q hq).2.2
      have := pow_pos hH 2
      rw [factor]; nlinarith
    have dpos : 0 < D := Finset.prod_pos (fun p hp => (close p hp).1.pos)
    have hd : H ≤ D := (close p hp).2.1.trans (Nat.le_of_dvd dpos (Finset.dvd_prod_of_mem id hp))
    have enough := Nat.pow_le_pow_left hd 2
    let start := D^2-H^2+1
    have origin : start + H^2 = D^2+1 := by dsimp [start]; omega
    have pos : 0 < start := by dsimp [start]; omega
    refine ⟨start,pos,?_⟩
    intro B subB cover
    have positive (b : ℕ) (hb : b ∈ B) : b ≠ 0 :=
      (pos.trans_le (Finset.mem_Icc.mp (subB hb)).1).ne'
    have near (b : ℕ) (hb : b ∈ B) : |(b : ℤ)-(D^2 : ℕ)| < (H^2 : ℕ) := by
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (subB hb)
      change b ≤ start+M-1 at hi
      apply abs_lt.mpr
      constructor <;> omega
    have bound := primePairCoverLower S A B H (fun p hp => (close p hp).1)
      (fun p hp => (close p hp).2.1) pairs positive near cover
    rw [cardA,cardS] at bound
    dsimp [m] at bound
    omega

end PrizeFormalizations.Erdos708

/-- info: 'PrizeFormalizations.Erdos708.semiprimeLowerExamples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.semiprimeLowerExamples
