/-
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.formal-conjectures.
The namespace is local so that RegistryCheck.lean can compare both statements.
-/
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat

namespace PrizeFormalizations.Erdos20

def IsSunflowerWithKernel {α : Type*} (F : Set (Set α)) (S : Set α) : Prop :=
  F.Pairwise (fun A B => A ∩ B = S)

def IsSunflower {α : Type*} (F : Set (Set α)) : Prop := ∃ S, IsSunflowerWithKernel F S

noncomputable def f (n k : ℕ) : ℕ :=
  sInf {m | ∀ {α : Type}, ∀ (F : Set (Set α)),
    ((∀ f ∈ F, f.ncard = n) ∧ m ≤ F.ncard) → ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S}

def Statement : Prop := ∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k) ^ n

end PrizeFormalizations.Erdos20
