import Mathlib

/-! # Product covers by matching prime powers

For any finite set of positive integers bounded by M, an interval of length M
has a product cover using at most the sum of the numbers of distinct prime
factors. The proof constructs distinct representatives separately for each prime.
-/

open Finset
open scoped BigOperators

namespace PrizeFormalizations.Erdos708

/-- For a fixed prime, match every input to a different interval member with
at least the same exponent of that prime. -/
theorem primeRepresentatives (A : Finset ℕ) {M : ℕ}
    (positive : ∀ a ∈ A, 0 < a) (bounded : ∀ a ∈ A, a ≤ M) (start p : ℕ) (pp : p.Prime) :
    ∃ f : A → ℕ, Function.Injective f ∧
      ∀ a, f a ∈ Ioc start (start+M) ∧ p^a.val.factorization p ∣ f a := by
  classical
  let options (a : A) := (Ioc start (start+M)).filter fun b => p^a.val.factorization p ∣ b
  have hall (S : Finset A) : S.card ≤ (S.biUnion options).card := by
    rcases S.eq_empty_or_nonempty with rfl | nonempty
    · simp
    obtain ⟨a₀,h₀,least⟩ := S.exists_min_image (fun a => a.val.factorization p) nonempty
    let d := p^a₀.val.factorization p
    have dp : 0 < d := pow_pos pp.pos _
    let shift := (start / d)*d
    have split : start%d + shift = start := Nat.mod_add_div' start d
    have rem := Nat.mod_lt start dp
    apply Finset.card_le_card_of_injOn (fun a : A => shift + a.val)
    · intro a ha
      have dvdA : d ∣ a.val :=
        (pow_dvd_pow p (least a ha)).trans (Nat.ordProj_dvd a.val p)
      have enough := Nat.le_of_dvd (positive a.val a.property) dvdA
      have range := bounded a.val a.property
      change shift + a.val ∈ S.biUnion options
      apply Finset.mem_biUnion.mpr
      refine ⟨a₀,h₀,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
      · exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
      · exact dvd_add (dvd_mul_left d _) dvdA
    · intro a ha b hb eq
      exact Subtype.ext (Nat.add_left_cancel eq)
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective options).mp hall
  exact ⟨f,inj,fun a => Finset.mem_filter.mp (mem a)⟩

/-- The product of A divides the product of a subset of every positive
length-M interval, with one selected position per input prime factor at most. -/
theorem coverByPrimeFactors (A : Finset ℕ) {M : ℕ}
    (positive : ∀ a ∈ A, 0 < a) (bounded : ∀ a ∈ A, a ≤ M) (start : ℕ) :
    ∃ B ⊆ Ioc start (start+M), B.card ≤ ∑ a ∈ A, a.primeFactors.card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  choose f injective eligible using fun p : {p : ℕ // p.Prime} =>
    primeRepresentatives A positive bounded start p.val p.property
  let select (a : A) (p : ℕ) : ℕ :=
    if hp : p.Prime then f ⟨p,hp⟩ a else 0
  let B := A.attach.biUnion fun a => a.val.primeFactors.image (select a)
  have selected (a : A) {p : ℕ} (hp : p ∈ a.val.primeFactors) :
      select a p ∈ B := Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_attach _ _,Finset.mem_image_of_mem _ hp⟩
  have sub : B ⊆ Ioc start (start+M) := by
    intro b hb
    obtain ⟨a,_,ps⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ps
    have prime := Nat.prime_of_mem_primeFactors hp
    simpa only [select,dif_pos prime] using (eligible ⟨p,prime⟩ a).1
  refine ⟨B,sub,?_,?_⟩
  · calc B.card ≤ ∑ a ∈ A.attach, (a.val.primeFactors.image (select a)).card := Finset.card_biUnion_le
         _ ≤ ∑ a ∈ A.attach, a.val.primeFactors.card :=
           Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
         _ = _ := A.sum_attach (fun a => a.primeFactors.card)
  · have nzA : ∀ a ∈ A, a ≠ 0 := fun a ha => (positive a ha).ne'
    have nzB : ∀ b ∈ B, b ≠ 0 := fun b hb => (Finset.mem_Ioc.mp (sub hb)).1.ne_zero
    apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr nzA)
      (Finset.prod_ne_zero_iff.mpr nzB)).mp
    intro p
    simp only [Nat.factorization_prod_apply nzA,Nat.factorization_prod_apply nzB]
    let S := A.attach.filter fun a => p ∈ a.val.primeFactors
    have restrict : ∑ a ∈ S, a.val.factorization p = ∑ a ∈ A, a.factorization p := by
      rw [← A.sum_attach (fun a => a.factorization p)]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha missing
      have hp : p ∉ a.val.primeFactors := fun mem => missing (Finset.mem_filter.mpr ⟨ha,mem⟩)
      exact Finsupp.notMem_support_iff.mp hp
    rw [← restrict]
    by_cases prime : p.Prime
    · let q : {p : ℕ // p.Prime} := ⟨p,prime⟩
      have incl : S.image (f q) ⊆ B := by
        intro b hb
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
        simpa only [select,dif_pos prime,q] using selected a (Finset.mem_filter.mp ha).2
      calc ∑ a ∈ S, a.val.factorization p ≤ ∑ a ∈ S, (f q a).factorization p := by
             apply Finset.sum_le_sum
             intro a ha
             apply (prime.pow_dvd_iff_le_factorization ?_).mp (eligible q a).2
             exact nzB _ (incl (Finset.mem_image_of_mem _ ha))
           _ = ∑ b ∈ S.image (f q), b.factorization p := by
             rw [Finset.sum_image (injective q).injOn]
           _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; positivity)
    · have empty : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ha).2)
      simp [empty]

/-- The proposed bound 2|A| holds whenever the mean number of distinct prime
factors of the inputs is at most two. -/
theorem coverOfFactorBudget (A : Finset ℕ) {M : ℕ} (positive : ∀ a ∈ A, 0 < a)
    (bounded : ∀ a ∈ A, a ≤ M) (budget : ∑ a ∈ A, a.primeFactors.card ≤ 2*A.card)
    (start : ℕ) :
    ∃ B ⊆ Ioc start (start+M), B.card ≤ 2*A.card ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  obtain ⟨B,sub,size,dvd⟩ := coverByPrimeFactors A positive bounded start
  exact ⟨B,sub,size.trans budget,dvd⟩

end PrizeFormalizations.Erdos708
