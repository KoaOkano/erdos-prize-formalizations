import Prize.Erdos20.Statement
import Mathlib

/-!
# From the finite-family sunflower theorem to Erdős's threshold

The source inequality is OpenAI's fixed-petal theorem (November 24, 2026).
The comparison below handles arbitrary ground sets, the small petal numbers,
and the strict threshold convention of Formal Conjectures.
-/

open scoped Classical

namespace SunflowerThreshold

/-- The finite-family assertion stated in OpenAI's November 2026 fixed-base
sunflower theorem, specialized to the universe of the registered problem. -/
def UniformBound (r D : ℕ) : Prop :=
  ∀ (n : ℕ) (α : Type) (F : Finset (Finset α)), (∀ a ∈ F, a.card = n) →
    D^n < F.card → ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
      ∀ a ∈ G, ∀ b ∈ G, a ≠ b → a ∩ b = K

/-- Convert finite families to the set-of-sets definition of the extremal
threshold. Passing to any subfamily preserves the sunflower kernel. -/
theorem threshold {r D k n : ℕ} (bound : UniformBound r D) (kr : k ≤ r) (hn : 0 < n) :
    PrizeFormalizations.Erdos20.f n k ≤ D^n+1 := by
  classical
  unfold PrizeFormalizations.Erdos20.f
  apply Nat.sInf_le
  intro α F hypotheses
  obtain ⟨uniform,big⟩ := hypotheses
  have finiteF : F.Finite := Set.finite_of_ncard_pos (by omega)
  let lift := fun t : Finset α => (t : Set α)
  have inject : Function.Injective lift := Finset.coe_injective
  let FF := finiteF.toFinset.preimage lift inject.injOn
  have mem (t : Finset α) : t ∈ FF ↔ lift t ∈ F := by simp [FF]
  have onto : FF.image lift = finiteF.toFinset := by
    ext a
    constructor
    · intro hit
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hit
      exact finiteF.mem_toFinset.mpr ((mem t).mp ht)
    · intro hit
      have ha := finiteF.mem_toFinset.mp hit
      have fa : a.Finite := Set.finite_of_ncard_pos (by rw [uniform a ha]; exact hn)
      have ea : lift fa.toFinset = a := fa.coe_toFinset
      exact Finset.mem_image.mpr ⟨fa.toFinset,(mem _).mpr (by simpa only [ea] using ha),ea⟩
  have cardFF : FF.card = F.ncard := by
    rw [← Finset.card_image_of_injective FF inject,onto,Set.ncard_eq_toFinset_card F finiteF]
  have hu (a : Finset α) (ha : a ∈ FF) : a.card = n := by
    simpa only [lift,Set.ncard_coe_finset] using uniform (lift a) ((mem a).mp ha)
  obtain ⟨G,hG,size,K,inter⟩ := bound n α FF hu (by omega)
  obtain ⟨J,hJ,cardJ⟩ := Finset.exists_subset_card_eq (s := G) (kr.trans_eq size.symm)
  refine ⟨(↑(J.image lift) : Set (Set α)),?_,?_,(K : Set α),?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact (mem b).mp (hG (hJ hb))
  · rw [Set.ncard_coe_finset,Finset.card_image_of_injective _ inject,cardJ]
  · intro a ha b hb diff
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    have eq := inter u (hJ hu) v (hJ hv) (fun h => diff (congrArg lift h))
    simpa only [lift,Finset.coe_inter] using congrArg lift eq

/-- The strict inequality convention in the registry needs room for two
successive integer thresholds. Enlarging the exponential base by two works
in every positive uniformity, including n = 1. -/
theorem fromUniform (source : ∀ r : ℕ, 3 ≤ r → ∃ D : ℕ, 1 ≤ D ∧ UniformBound r D) :
    ∃ c : ℕ → ℕ, ∀ n k, 0 < n → PrizeFormalizations.Erdos20.f n k < (c k)^n := by
  classical
  have existence (k : ℕ) := source (max 3 k) (le_max_left _ _)
  let base := fun k => (existence k).choose
  refine ⟨fun k => base k + 2, ?_⟩
  intro n k hn
  have seed : UniformBound (max 3 k) (base k) := (existence k).choose_spec.2
  have bound := threshold seed (le_max_right 3 k) hn
  have h1 : (base k)^n < (base k+1)^n := Nat.pow_lt_pow_left (by omega) (by omega)
  have h2 : (base k+1)^n < (base k+2)^n := Nat.pow_lt_pow_left (by omega) (by omega)
  change PrizeFormalizations.Erdos20.f n k < (base k + 2)^n
  omega

end SunflowerThreshold
