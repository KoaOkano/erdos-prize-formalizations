import Mathlib
import Prize.Erdos132.SevenTraversal
import Prize.Erdos132.SevenSeed

/-! # Passing the seven- and eight-vertex certificates to geometrically possible graphs -/

namespace PrizeFormalizations.Erdos132.Seven

def VerifiedSeeds : Prop := ∀ a b c d e : Fin 3, seedCheck (seedCode a b c d e) = true

private theorem fiveDigits : ∀ z : Fin 1024, z.val =
    edgeDigit z.val 0+4*(edgeDigit z.val 1+4*(edgeDigit z.val 2+4*(edgeDigit z.val 3+4*edgeDigit z.val 4))) := by
  decide +kernel

private theorem checkedPrefix (certificates : VerifiedSeeds) {g n : ℕ} (enough : 4 ≤ n) (cap : n ≤ 8)
    (colors : boundedColors g n) (ord : sortedAnchors g n) :
    verify sevenGoal ((pairs 7).drop 5) 5 (g%4^5) 0 = true ∧
    verify (fun _ => false) ((pairs 8).drop 5) 5 (g%4^5) 0 = true := by
  let z := g%4^5
  have len : z < 1024 := Nat.mod_lt _ (by decide : 0 < 4^5)
  have before (i : ℕ) (hi : i < 5) : edgeDigit z i = edgeDigit g i := prefixDigit hi
  have c0 : edgeDigit z 0 < 3 := (before 0 (by decide)) ▸ colors 0 1 (by decide) (by omega)
  have c1 : edgeDigit z 1 < 3 := (before 1 (by decide)) ▸ colors 0 2 (by decide) (by omega)
  have c2 : edgeDigit z 2 < 3 := (before 2 (by decide)) ▸ colors 1 2 (by decide) (by omega)
  have c3 : edgeDigit z 3 < 3 := (before 3 (by decide)) ▸ colors 0 3 (by decide) (by omega)
  have c4 : edgeDigit z 4 < 3 := (before 4 (by decide)) ▸ colors 1 3 (by decide) (by omega)
  have digits : z = seedCode ⟨_,c0⟩ ⟨_,c1⟩ ⟨_,c2⟩ ⟨_,c3⟩ ⟨_,c4⟩ := fiveDigits ⟨z,len⟩
  have all : seedCheck z = true := by
    rw [digits]
    exact certificates ⟨_,c0⟩ ⟨_,c1⟩ ⟨_,c2⟩ ⟨_,c3⟩ ⟨_,c4⟩
  have ordered := initialOrder enough cap ord
  simpa only [seedCheck,show orderOK z (1,3) = true from ordered,if_true,Bool.and_eq_true] using all

theorem sevenDistribution (certificates : VerifiedSeeds) {g : ℕ} {feasible : ℕ → Prop} (rules : allowedPairs feasible)
    (bound : g < 4^(edgeCount 7)) (colors : boundedColors g 7)
    (geo : compatibleGraph g 7 feasible) (ord : sortedAnchors g 7) :
    2 ≤ rareCount g 7 ∧ ((∀ c : Fin 3, frequency g 7 c.val ≤ 9) →
      ∀ a : Fin 7, ∀ c : Fin 3, vertexDegree g 7 a.val c.val = 2) := by
  have checked := (checkedPrefix certificates (by decide) (by decide) colors ord).1
  have result := verify_sound sevenGoal rules (by decide) colors geo ord ((pairs 7).drop 5)
    (k := 5) (mask := 0) (by decide) (by intro i hi; simp) checked
  rw [Nat.mod_eq_of_lt bound] at result
  exact of_decide_eq_true result

theorem eightImpossible (certificates : VerifiedSeeds) {g : ℕ} {feasible : ℕ → Prop} (rules : allowedPairs feasible)
    (colors : boundedColors g 8) (geo : compatibleGraph g 8 feasible) (ord : sortedAnchors g 8) : False := by
  have checked := (checkedPrefix certificates (by decide) (by decide) colors ord).2
  have result := verify_sound (fun _ => false) rules (by decide) colors geo ord ((pairs 8).drop 5)
    (k := 5) (mask := 0) (by decide) (by intro i hi; simp) checked
  contradiction

end PrizeFormalizations.Erdos132.Seven
