/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.formal-conjectures.
The namespace is local so that RegistryCheck.lean can compare both statements.
-/
import Mathlib

open Polynomial MeasureTheory

namespace PrizeFormalizations.Erdos114

def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

noncomputable def lemniscateLength (p : ℂ[X]) : ENNReal := μH[1] (lemniscate p)

def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
    lemniscateLength p ≤ lemniscateLength (X ^ n - 1)

/-- Convert the level-set inequality in Zhang's theorem to polynomial evaluation. -/
theorem fromLevelSet (bound : ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    μH[1] {z : ℂ | ‖p.eval z‖ = 1} ≤ μH[1] {z : ℂ | ‖z ^ n - 1‖ = 1}) : Statement := by
  intro n hn p hp hd
  simpa only [lemniscateLength, lemniscate, eval_sub, eval_pow, eval_X, eval_one] using
    bound n p hn hp hd

end PrizeFormalizations.Erdos114
