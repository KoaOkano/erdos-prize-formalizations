import Prize.Erdos708.FactorDemand

/-! # The high-demand prime criterion of Qingzhen Hu, Theorem 3

Use an arbitrary positive threshold t with t³ ≤ M. The integer cube root
recovers the threshold in the manuscript.
-/

open Finset
open scoped BigOperators

namespace PrizeFormalizations.Erdos708

/-- Retain the full exponents of primes whose demand in the input product exceeds t. -/
def highDemandPart (A : Finset ℕ) (t a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors.filter (fun p => t < (∏ v ∈ A, v).factorization p), p ^ a.factorization p

private theorem highPartPos (A : Finset ℕ) (t a : ℕ) : 0 < highDemandPart A t a :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

/-- A least divisor at least t is either prime or at most t². -/
private theorem splitAt {M t a : ℕ} (ht : 0 < t) (cube : t ^ 3 ≤ M) (ha : 0 < a) (bound : a ≤ M) :
    ∃ b c : ℕ, b * c = a ∧ 0 < b ∧ 0 < c ∧ (b ≤ M/t ∨ b.Prime) ∧ c ≤ M/t := by
  classical
  have smallSquare : t * t ≤ M/t := (Nat.le_div_iff_mul_le ht).mpr (by simpa [pow_succ] using cube)
  have smallT : t ≤ M/t := (Nat.le_mul_of_pos_right t ht).trans smallSquare
  by_cases large : t ≤ a
  · have existsD : ∃ d : ℕ, d ∣ a ∧ t ≤ d := ⟨a, dvd_rfl, large⟩
    let d := Nat.find existsD
    obtain ⟨divides, threshold⟩ := Nat.find_spec existsD
    change d ∣ a at divides
    change t ≤ d at threshold
    obtain ⟨c, product⟩ := divides
    have dp : 0 < d := ht.trans_le threshold
    have cp : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
    have smallC : c ≤ M/t := (Nat.le_div_iff_mul_le ht).mpr (by
      calc c * t ≤ c * d := Nat.mul_le_mul_left _ threshold
           _ = a := by simpa [mul_comm] using product.symm
           _ ≤ M := bound)
    refine ⟨d, c, product.symm, dp, cp, ?_, smallC⟩
    by_cases short : d ≤ M/t
    · exact Or.inl short
    · right
      by_contra composite
      obtain ⟨u, v, ud, vd, uv⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ d)).mp composite
      have mini {x : ℕ} (less : x < d) (div : x ∣ d) : x < t := by
        by_contra! big
        exact Nat.find_min existsD less ⟨div.trans ⟨c, product⟩, big⟩
      have uSmall := mini ud (uv ▸ dvd_mul_right u v)
      have vSmall := mini vd (uv ▸ dvd_mul_left v u)
      have upper := Nat.mul_le_mul uSmall.le vSmall.le
      omega
  · exact ⟨a, 1, by simp, ha, by decide, Or.inl (by omega), by omega⟩

/-- A prime with p² > M occurs only to the first power in each input. -/
private theorem largePrimeDemand (A : Finset ℕ) {p M : ℕ} (prime : p.Prime) (sq : M < p^2)
    (pos : ∀ a ∈ A, 0 < a) (bound : ∀ a ∈ A, a ≤ M) :
    (∏ a ∈ A, a).factorization p ≤ M / p := by
  classical
  have each (a : ℕ) (ha : a ∈ A) : a.factorization p ≤ if p ∣ a then 1 else 0 := by
    split_ifs with div
    · by_contra! bigger
      have two : 2 ≤ a.factorization p := by omega
      have large := Nat.le_of_dvd (pos a ha) ((prime.pow_dvd_iff_le_factorization (pos a ha).ne').mpr two)
      have := bound a ha
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd div]
  have count : (A.filter fun a => p ∣ a).card ≤ M/p := by
    rw [← Nat.card_multiples M p]
    apply Finset.card_le_card_of_injOn (fun a : ℕ => a-1)
    · intro a ha
      obtain ⟨mem, div⟩ := Finset.mem_filter.mp ha
      have lower := pos a mem
      have upper := bound a mem
      change a-1 ∈ (Finset.range M).filter (fun i => p ∣ i+1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [show a-1+1=a by omega] using div⟩
    · intro a ha b hb eq
      have := pos a (Finset.mem_filter.mp ha).1
      have := pos b (Finset.mem_filter.mp hb).1
      change a-1 = b-1 at eq
      omega
  rw [Nat.factorization_prod_apply (fun a ha => (pos a ha).ne')]
  exact (Finset.sum_le_sum each).trans (by simpa using count)

/-- Factor each input into two indexed parts, each small or prime. -/
private theorem splitProduct (A : Finset ℕ) (ne : A.Nonempty) (pos : ∀ a ∈ A, 0 < a)
    (t : ℕ) (ht : 0 < t) (cube : t^3 ≤ A.max' ne) :
    ∃ part : A × Bool → ℕ,
      (∏ i ∈ A.attach ×ˢ (Finset.univ : Finset Bool), part i) = (∏ a ∈ A, a) ∧
      ∀ i, 0 < part i ∧ part i ∣ (i.1 : ℕ) ∧ (part i ≤ A.max' ne / t ∨ (part i).Prime) := by
  classical
  let M := A.max' ne
  have bound (a : ℕ) (ha : a ∈ A) : a ≤ M := A.le_max' a ha
  choose b c product bp cp possibility cs using
    fun a : A => splitAt ht cube (pos a a.property) (bound a a.property)
  let S := A.attach ×ˢ (Finset.univ : Finset Bool)
  let part (i : A × Bool) := if i.2 then b i.1 else c i.1
  have total : (∏ i ∈ S, part i) = ∏ a ∈ A, a := by
    change (∏ i ∈ A.attach ×ˢ (Finset.univ : Finset Bool), part i) = _
    rw [Finset.prod_product]
    simpa only [Fintype.prod_bool, part, if_true, if_false, Bool.false_eq_true, product] using
      (A.prod_attach (fun a : ℕ => a))
  have good (i : A × Bool) : 0 < part i ∧ part i ∣ (i.1 : ℕ) ∧ (part i ≤ M/t ∨ (part i).Prime) := by
    rcases i with ⟨a, flag⟩
    cases flag
    · exact ⟨cp a, product a ▸ dvd_mul_left (c a) (b a), Or.inl (cs a)⟩
    · exact ⟨bp a, product a ▸ dvd_mul_right (b a) (c a), possibility a⟩
  exact ⟨part, total, good⟩

/-- Hu's uniform 2n bound for sets whose high-demand parts are at most M/(2n). -/
theorem highDemandCover (A : Finset ℕ) (ne : A.Nonempty) (pos : ∀ a ∈ A, 0 < a)
    (t : ℕ) (ht : 0 < t) (cube : t^3 ≤ A.max' ne)
    (small : ∀ a ∈ A, 2*A.card*highDemandPart A t a ≤ A.max' ne) (start : ℤ) :
    ∃ B ⊆ Icc start (start + (A.max' ne : ℤ) - 1), B.card ≤ 2*A.card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  classical
  let M := A.max' ne
  have bound (a : ℕ) (ha : a ∈ A) : a ≤ M := A.le_max' a ha
  obtain ⟨part, total, good⟩ := splitProduct A ne pos t ht cube
  let S := A.attach ×ˢ (Finset.univ : Finset Bool)
  let core (i : A × Bool) := highDemandPart A t i.1
  have size : S.card = 2*A.card := by simp [S, Nat.mul_comm]
  change (∏ i ∈ S, part i) = _ at total
  have sNonempty : S.Nonempty := Finset.card_pos.mp (by rw [size]; have := ne.card_pos; omega)
  obtain ⟨B, inside, card, paid⟩ := intervalFactorDemand S sNonempty part core M start
    (fun i _ => (good i).1) (fun i _ => highPartPos A t i.1)
    (fun i _ => size ▸ small i.1 i.1.property) (by
      intro i _ p missing
      obtain ⟨partPos, divides, choice⟩ := good i
      have nonzero : 0 < (part i).factorization p := by omega
      have pf : p ∈ (part i).primeFactors := by
        simpa [← Nat.support_factorization] using nonzero.ne'
      have pa := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pf,
        (Nat.dvd_of_mem_primeFactors pf).trans divides, (pos i.1 i.1.property).ne'⟩
      have prime := Nat.prime_of_mem_primeFactors pf
      have ordinary : (∏ v ∈ A, v).factorization p ≤ t := by
        by_contra! high
        have index : p ∈ (i.1 : ℕ).primeFactors.filter (fun q => t < (∏ v ∈ A, v).factorization q) :=
          Finset.mem_filter.mpr ⟨pa, high⟩
        have keep : p ^ (i.1 : ℕ).factorization p ∣ core i :=
          Finset.dvd_prod_of_mem (fun q => q ^ (i.1 : ℕ).factorization q) index
        have retained := (prime.pow_dvd_iff_le_factorization (highPartPos A t i.1).ne').mp keep
        change (i.1 : ℕ).factorization p ≤ (core i).factorization p at retained
        have component := (Nat.factorization_le_iff_dvd partPos.ne' (pos i.1 i.1.property).ne').mpr divides p
        omega
      rw [total]
      by_cases short : part i ≤ M/t
      · have capacity : t ≤ M/part i := (Nat.le_div_iff_mul_le partPos).mpr
          (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ht).mp short)
        exact ordinary.trans (capacity.trans (Nat.le_mul_of_pos_right _ nonzero))
      · have primePart := choice.resolve_left short
        have same : p = part i := (Nat.dvd_prime primePart).mp (Nat.dvd_of_mem_primeFactors pf)
          |>.resolve_left prime.ne_one
        have stair : t*t ≤ M/t := (Nat.le_div_iff_mul_le ht).mpr (by simpa [M,pow_succ] using cube)
        have smallT := (Nat.le_mul_of_pos_right t ht).trans stair
        have big : M < part i * t := (Nat.div_lt_iff_lt_mul ht).mp (by omega : M/t < part i)
        have sq : M < p^2 := by
          rw [same, pow_two]
          exact big.trans_le (Nat.mul_le_mul_left _ (by omega))
        have demand := largePrimeDemand A prime sq pos bound
        rw [same] at demand ⊢
        rw [same] at nonzero
        exact demand.trans (Nat.le_mul_of_pos_right _ nonzero))
  exact ⟨B, inside, size ▸ card, total ▸ paid⟩

/-- Chen's large-maximum bound. For M ≥ 8n³ the 2n conclusion holds for all inputs. -/
theorem cubicMaximumCover (A : Finset ℕ) (ne : A.Nonempty) (pos : ∀ a ∈ A, 0 < a)
    (large : (2*A.card)^3 ≤ A.max' ne) (start : ℤ) :
    ∃ B ⊆ Icc start (start + (A.max' ne : ℤ) - 1), B.card ≤ 2*A.card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  classical
  let M := A.max' ne
  let t := 2*A.card
  have ht : 0 < t := Nat.mul_pos (by decide) ne.card_pos
  obtain ⟨part, total, good⟩ := splitProduct A ne pos t ht large
  let S := A.attach ×ˢ (Finset.univ : Finset Bool)
  let core (i : A × Bool) := if part i ≤ M/t then part i else 1
  have size : S.card = t := by simp [S, t, Nat.mul_comm]
  have sNonempty : S.Nonempty := Finset.card_pos.mp (size ▸ ht)
  have stair : t*t ≤ M/t := (Nat.le_div_iff_mul_le ht).mpr (by simpa [M,t,pow_succ] using large)
  have low := (Nat.le_mul_of_pos_right t ht).trans stair
  have room : t ≤ M := low.trans (Nat.div_le_self M t)
  change (∏ i ∈ S, part i) = _ at total
  obtain ⟨B, inside, card, paid⟩ := intervalFactorDemand S sNonempty part core M start
    (fun i _ => (good i).1) (fun i _ => by dsimp [core]; split <;> first | exact (good i).1 | decide)
    (fun i _ => by
      rw [size]
      dsimp [core]
      split_ifs with short
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ht).mp short
      · simpa using room)
    (by
      intro i _ p deficit
      by_cases short : part i ≤ M/t
      · simp [core, short] at deficit
      · have prime := (good i).2.2.resolve_left short
        have same : p = part i := by
          by_contra diff
          simp [prime.factorization, Ne.symm diff] at deficit
        subst p
        have big : M < part i * t := (Nat.div_lt_iff_lt_mul ht).mp (by omega)
        have sq : M < (part i)^2 := by
          rw [pow_two]
          exact big.trans_le (Nat.mul_le_mul_left _ (by omega))
        have demand := largePrimeDemand A prime sq pos (fun a ha => A.le_max' a ha)
        simpa [total, prime.factorization_self] using demand)
  exact ⟨B, inside, card.trans size.le, total ▸ paid⟩

end PrizeFormalizations.Erdos708

/-- info: 'PrizeFormalizations.Erdos708.highDemandCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.highDemandCover

/-- info: 'PrizeFormalizations.Erdos708.cubicMaximumCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos708.cubicMaximumCover
