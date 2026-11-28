import Mathlib
import Prize.Erdos132.SevenSearch

/-! # Enumerating possible graphs with three positive distances -/

namespace PrizeFormalizations.Erdos132.Seven

/-- Two geometrically feasible types cannot be a forbidden pair. -/
def allowedPairs (feasible : ℕ → Prop) : Prop :=
  ∀ i j, feasible i → feasible j → (blockedBy i).testBit j = false

def maskOK (feasible : ℕ → Prop) (mask : ℕ) : Prop :=
  ∀ i, feasible i → mask.testBit i = false

theorem addTypes_sound {feasible : ℕ → Prop} (rules : allowedPairs feasible)
    (is : List ℕ) {mask : ℕ} (good : ∀ i ∈ is, feasible i) (ok : maskOK feasible mask) :
    ∃ out, addTypes is mask = some out ∧ maskOK feasible out := by
  induction is generalizing mask with
  | nil => exact ⟨mask,rfl,ok⟩
  | cons i is ih =>
    have hi := good i (by simp)
    have self := rules i i hi hi
    have next : maskOK feasible (mask ||| blockedBy i) := by
      intro j hj
      simp [Nat.testBit_or,ok j hj,rules i j hi hj]
    have ans := ih (fun j hj => good j (by simp [hj])) next
    simpa [addTypes,ok i hi,self] using ans

def compatibleGraph (g n : ℕ) (feasible : ℕ → Prop) : Prop :=
  ∀ a b i j : ℕ, a < b → b < i → i < j → j < n → feasible (graphType (quadCode g a b i j))

theorem prefixDigit {g k i : ℕ} (hi : i < k) :
    edgeDigit (g % 4^k) i = edgeDigit g i := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k by omega)
  have decomp : k = i+(1+d) := by omega
  have power : 4^k = 4^i*(4*4^d) := by rw [decomp,pow_add,pow_add,pow_one]
  change g%4^k/4^i%4 = g/4^i%4
  rw [power,Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ ⟨4^d,rfl⟩

private theorem indexTable : ∀ a b i j : Fin 8, a.val < b.val → i.val < j.val →
    (b.val < j.val ∨ b.val = j.val ∧ a.val ≤ i.val) →
    edgeIndex a.val b.val ≤ edgeIndex i.val j.val := by decide +kernel

private theorem prefixVisible {g n k i j : ℕ} (cap : n ≤ 8) (ij : i < j) (jn : j < n)
    (index : edgeIndex i j = k) {a b : ℕ} (ab : a < b)
    (early : b < j ∨ b = j ∧ a ≤ i) :
    edgeColor (g % 4^(k+1)) a b = edgeColor g a b := by
  have rel := indexTable ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ ab ij early
  change edgeIndex a b ≤ edgeIndex i j at rel
  rw [index] at rel
  exact prefixDigit (Nat.lt_succ_of_le rel)

private theorem visibleTypes {g n k i j : ℕ} {feasible : ℕ → Prop} (cap : n ≤ 8)
    (ij : i < j) (jn : j < n) (index : edgeIndex i j = k) (geo : compatibleGraph g n feasible) :
    ∀ typ ∈ newTypes (g % 4^(k+1)) (i,j), feasible typ := by
  intro typ member
  obtain ⟨⟨a,b⟩,pair,rfl⟩ := List.mem_map.mp member
  obtain ⟨ab,bi⟩ := mem_pairs.mp pair
  have same : quadCode (g % 4^(k+1)) a b i j = quadCode g a b i j := by
    unfold quadCode
    repeat' first | rw [prefixVisible cap ij jn index (by omega) (by omega)]
  change feasible (graphType (quadCode (g % 4^(k+1)) a b i j))
  rw [same]
  exact geo a b i j ab bi ij jn

private theorem visibleOrder {g n k i j : ℕ} (cap : n ≤ 8)
    (ij : i < j) (jn : j < n) (index : edgeIndex i j = k) (ord : sortedAnchors g n) :
    orderOK (g%4^(k+1)) (i,j) = true := by
  apply decide_eq_true
  by_cases h : i = 1
  · subst i
    by_cases small : j < 3
    · exact Or.inr (Or.inl small)
    · right; right
      change anchorKey (g % 4^(k+1)) (j-1) ≤ anchorKey (g % 4^(k+1)) j
      unfold anchorKey
      repeat' first | rw [prefixVisible cap ij jn index (by omega) (by omega)]
      exact ord j (by omega) jn
  · exact Or.inl h

theorem initialOrder {g n : ℕ} (enough : 4 ≤ n) (cap : n ≤ 8) (ord : sortedAnchors g n) :
    orderOK (g%4^5) (1,3) = true :=
  visibleOrder (k := 4) cap (show 1 < 3 by decide) (by omega) (by decide) ord

/-- Any three-colour graph satisfying the geometric equations follows a surviving
branch. The result at the leaf is therefore certified by a successful traversal. -/
theorem verify_sound (goal : ℕ → Bool) {g n : ℕ} {feasible : ℕ → Prop} (rules : allowedPairs feasible)
    (cap : n ≤ 8) (colors : boundedColors g n) (geo : compatibleGraph g n feasible)
    (ord : sortedAnchors g n) (es : List Edge) {k mask : ℕ}
    (plan : planOK n es k = true) (ok : maskOK feasible mask)
    (checked : verify goal es k (g%4^k) mask = true) : goal (g%4^(edgeCount n)) = true := by
  induction es generalizing k mask with
  | nil =>
    have eq : k = edgeCount n := by simpa [planOK] using plan
    simpa [verify,eq] using checked
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    simp only [planOK,Bool.and_eq_true,decide_eq_true_eq] at plan
    obtain ⟨⟨ij,jn,index⟩,rest⟩ := plan
    let c := edgeDigit g k
    have hc : c < 3 := by simpa [edgeColor,index,c] using colors i j ij jn
    have choice : c ∈ [0,1,2] := by simp; omega
    have selected := List.all_eq_true.mp checked c choice
    have next : g%4^k+4^k*c = g%4^(k+1) := by rw [pow_succ,Nat.mod_mul]; rfl
    have ordered := visibleOrder cap ij jn index ord
    obtain ⟨out,found,valid⟩ := addTypes_sound rules _ (visibleTypes cap ij jn index geo) ok
    change (if orderOK (g%4^k+4^k*c) (i,j) then
      match addTypes (newTypes (g%4^k+4^k*c) (i,j)) mask with
      | none => true
      | some out => verify goal es (k+1) (g%4^k+4^k*c) out
      else true) = true at selected
    rw [next,ordered,if_pos rfl,found] at selected
    exact ih rest valid selected

end PrizeFormalizations.Erdos132.Seven
