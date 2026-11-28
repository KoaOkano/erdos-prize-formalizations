import Mathlib

/-!
# An odd weird number from abundance 630

The excess-630 construction described by ProofAtlas uses the deficient core
`98595 = 315 * 313`. This file checks the reduction to its multiplier equation.
The existence of a suitable multiplier is open.

Formalized by Koa Okano with OpenAI Codex.
-/

namespace PrizeFormalizations.Erdos470.OddExcess

open Finset

/-- All positive divisors of 98595 which are at most 630. -/
private def smallDivisors : Finset ℕ := {1,3,5,7,9,15,21,35,45,63,105,313,315}

private lemma smallDivisorTable : ∀ i : Fin 631, i.val ∣ 98595 → i.val ∈ smallDivisors := by
  decide +kernel

private lemma noSum630 (s : Finset ℕ) (hs : s ⊆ smallDivisors) : (∑ d ∈ s, d) ≠ 630 := by
  intro h
  let rest : Finset ℕ := {1,3,5,7,9,15,21,35,45,63,105}
  have hr : (∑ d ∈ rest, d) = 309 := by decide
  have h313 : 313 ∈ s := by
    by_contra hn
    have sub : s ⊆ insert 315 rest := by
      intro d hd
      have hm := hs hd
      simp [smallDivisors,rest] at hm ⊢
      grind
    have w := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) sub
    rw [Finset.sum_insert (by decide),hr] at w
    omega
  have h315 : 315 ∈ s := by
    by_contra hn
    have sub : s ⊆ insert 313 rest := by
      intro d hd
      have hm := hs hd
      simp [smallDivisors,rest] at hm ⊢
      grind
    have w := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) sub
    rw [Finset.sum_insert (by decide),hr] at w
    omega
  let u := (s.erase 313).erase 315
  have hu : (∑ d ∈ u, d) = 2 := by
    have h₁ := Finset.sum_erase_add s (fun d : ℕ => d) h313
    have h₂ := Finset.sum_erase_add (s.erase 313) (fun d : ℕ => d)
      (show 315 ∈ s.erase 313 by simpa using h315)
    dsimp [u]
    omega
  have usub : u ⊆ {1} := by
    intro d hd
    have bound := Finset.single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hd
    have memS : d ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)
    have hm := hs memS
    simp [smallDivisors] at hm
    simp only [Finset.mem_singleton]
    omega
  have hsmall := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) usub
  simp [hu] at hsmall

private lemma sigmaMul {m n : ℕ} (h : m.Coprime n) :
    (∑ d ∈ (m*n).divisors, d) = (∑ d ∈ m.divisors, d)*(∑ d ∈ n.divisors, d) := by
  simp only [← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigmaCore : (∑ d ∈ (98595 : ℕ).divisors, d) = 195936 := by
  rw [show (98595 : ℕ) = 315*313 by decide, sigmaMul (by decide)]
  decide +kernel

/-- A solution of the published multiplier equation with all prime factors
above 630 yields exactly the witness requested by Erdős 470(i). -/
theorem oddWeirdOfMultiplier (t : ℕ)
    (large : ∀ p : ℕ, p.Prime → p ∣ t → 630 < p)
    (eqn : 32656*(∑ d ∈ t.divisors, d) = 32865*t+105) :
    (98595*t).Weird ∧ Odd (98595*t) := by
  have cop {d : ℕ} (hd : 0 < d) (bound : d ≤ 630) : d.Coprime t := by
    by_contra h
    obtain ⟨p,hp,hpd,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (not_lt_of_ge ((Nat.le_of_dvd hd hpd).trans bound)) (large p hp hpt)
  have copCore : Nat.Coprime 98595 t := by
    rw [show (98595 : ℕ) = 315*313 by decide, Nat.coprime_mul_iff_left]
    exact ⟨cop (by decide) (by decide), cop (by decide) (by decide)⟩
  set n := 98595*t
  have sig : (∑ d ∈ n.divisors, d) = 2*n+630 := by
    dsimp [n]
    rw [sigmaMul copCore, sigmaCore]
    omega
  have oddT : Odd t := by
    rw [Nat.odd_iff]
    have h : ¬2 ∣ t := fun h => (by decide : ¬630 < 2) (large 2 Nat.prime_two h)
    omega
  refine ⟨⟨?_, ?_⟩, (by decide : Odd 98595).mul oddT⟩
  · rw [Nat.abundant_iff_sum_divisors, sig]
    omega
  · rintro ⟨_,s,hs,hsum⟩
    let u := n.properDivisors \ s
    have balance := Finset.sum_sdiff (f := fun d : ℕ => d) hs
    have whole : (∑ d ∈ n.divisors, d) = (∑ d ∈ n.properDivisors, d)+n :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    have excess : (∑ d ∈ u, d) = 630 := by
      dsimp [u]
      omega
    apply noSum630 u _ excess
    intro d hd
    have bound : d ≤ 630 := by
      rw [← excess]
      exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hd
    have hd' := Nat.mem_properDivisors.mp (Finset.sdiff_subset hd)
    have dne : d ≠ 0 := by
      rintro rfl
      have hn : n = 0 := by simpa using hd'.1
      omega
    have hcore : d ∣ 98595 := (cop (Nat.pos_of_ne_zero dne) bound).dvd_of_dvd_mul_right hd'.1
    exact smallDivisorTable ⟨d,by omega⟩ hcore

end PrizeFormalizations.Erdos470.OddExcess

/-- info: 'PrizeFormalizations.Erdos470.OddExcess.oddWeirdOfMultiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos470.OddExcess.oddWeirdOfMultiplier
