import Mathlib

/-!
# Certified exclusion tests for the excess-630 multiplier equation

The two components of a pair are a divisor sum and its integer. Bounds use
cross multiplication throughout, so the executable checks need no rationals.
-/

namespace PrizeFormalizations.Erdos470.FiveCertificate

abbrev Fraction := ℕ × ℕ

def Equation (a : Fraction) : Prop := 32656*a.1 = 32865*a.2 + 105
instance (a : Fraction) : Decidable (Equation a) :=
  inferInstanceAs (Decidable (32656*a.1 = 32865*a.2 + 105))

def Below (a b : Fraction) : Prop := a.1*b.2 ≤ b.1*a.2

theorem belowMul {a b c d : Fraction}
    (h₁ : Below a b) (h₂ : Below c d) : Below (a*c) (b*d) := by
  change (a.1*c.1)*(b.2*d.2) ≤ (b.1*d.1)*(a.2*c.2)
  calc
    _ = (a.1*b.2)*(c.1*d.2) := by ring
    _ ≤ (b.1*a.2)*(d.1*c.2) := Nat.mul_le_mul h₁ h₂
    _ = _ := by ring

structure Bounds where
  lower : Fraction
  upper : Fraction

def Fits (b : Bounds) (a : Fraction) : Prop :=
  Below b.lower a ∧ Below a b.upper ∧ b.lower.2 ≤ a.2 ∧ 0 < a.2 ∧ 0 < b.upper.2

def combine (b c : Bounds) : Bounds := ⟨b.lower*c.lower, b.upper*c.upper⟩

theorem fitsMul {b c a d} (h₁ : Fits b a) (h₂ : Fits c d) :
    Fits (combine b c) (a*d) :=
  ⟨belowMul h₁.1 h₂.1, belowMul h₁.2.1 h₂.2.1,
    Nat.mul_le_mul h₁.2.2.1 h₂.2.2.1,
    Nat.mul_pos h₁.2.2.2.1 h₂.2.2.2.1, Nat.mul_pos h₁.2.2.2.2 h₂.2.2.2.2⟩

private def point (a : Fraction) : Bounds := ⟨a,a⟩

private theorem fitsPoint (a : Fraction) (ha : 0 < a.2) : Fits (point a) a :=
  ⟨le_rfl,le_rfl,le_rfl,ha,ha⟩

def rejects (b : Bounds) : Bool := decide
  (32865*b.lower.2+105 < 32656*b.lower.1 ∨ 32656*b.upper.1 ≤ 32865*b.upper.2)

theorem rejects_sound {b a} (cover : Fits b a) (reject : rejects b = true) : ¬ Equation a := by
  intro eqn
  change 32656*a.1 = 32865*a.2+105 at eqn
  obtain ⟨lower,upper,den,apos,upos⟩ := cover
  simp only [rejects, decide_eq_true_eq] at reject
  rcases reject with lo | hi
  · have lowerCross := Nat.mul_le_mul_left 32656 lower
    change 32656*(b.lower.1*a.2) ≤ 32656*(a.1*b.lower.2) at lowerCross
    have impossible := Nat.mul_lt_mul_of_pos_right lo apos
    have target := congrArg (fun v => v*b.lower.2) eqn
    have shift := Nat.mul_le_mul_left 105 den
    nlinarith only [lowerCross,impossible,target,shift]
  · have upperCross := Nat.mul_le_mul_left 32656 upper
    change 32656*(a.1*b.upper.2) ≤ 32656*(b.upper.1*a.2) at upperCross
    have cap := Nat.mul_le_mul_right a.2 hi
    have target := congrArg (fun v => v*b.upper.2) eqn
    nlinarith only [upperCross,cap,target,upos]

def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => p * geometric p e + 1

def factor (p e : ℕ) : Fraction := ⟨geometric p e, p^e⟩

theorem geometric_identity {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    geometric p e*(p-1)+1 = p*p^e := by
  induction e with
  | zero => simp [geometric]; omega
  | succ e ih =>
    have hp' : p-1+1=p := by omega
    simp only [geometric,pow_succ]
    calc
      _ = p*(geometric p e*(p-1)+1) := by nlinarith only [hp']
      _ = _ := by rw [ih]; ring

private theorem factorMonotone (p : ℕ) (a e : ℕ) (h : a ≤ e) :
    Below (factor p a) (factor p e) := by
  induction e, h using Nat.le_induction with
  | base => exact le_rfl
  | succ e _ ih =>
    change geometric p a * p^(e+1) ≤ geometric p (e+1)*p^a
    change geometric p a * p^e ≤ geometric p e*p^a at ih
    rw [pow_succ,geometric]
    have bound := Nat.mul_le_mul_right p ih
    nlinarith only [bound, Nat.zero_le (p^a)]

structure Slot where
  prime : ℕ
  exponent : ℕ
deriving Repr

def Slot.bounds (s : Slot) : Bounds :=
  ⟨factor s.prime s.exponent, (s.prime,s.prime-1)⟩

def Slot.bump (s : Slot) : Slot := ⟨s.prime,s.exponent+1⟩

def Matches (s : Slot) (a : Fraction) : Prop :=
  2 ≤ s.prime ∧ ∃ e ≥ s.exponent, a = factor s.prime e

theorem slotFits {s a} (h : Matches s a) : Fits s.bounds a := by
  obtain ⟨hp,e,he,rfl⟩ := h
  have ident := geometric_identity (p := s.prime) (by omega) e
  refine ⟨factorMonotone _ _ _ he, ?_, Nat.pow_le_pow_right (by omega) he,
    pow_pos (by omega) _, by change 0 < s.prime-1; omega⟩
  change geometric s.prime e*(s.prime-1) ≤ s.prime*s.prime^e
  omega

def boundsOf : List Slot → Bounds
  | [] => point 1
  | s::ss => combine s.bounds (boundsOf ss)

theorem listFits {ss as} (h : List.Forall₂ Matches ss as) : Fits (boundsOf ss) as.prod := by
  induction h with
  | nil => exact fitsPoint _ (by decide)
  | cons first _ tail => exact fitsMul (slotFits first) tail

def checkExponents : ℕ → Fraction → List Slot → Bool
  | _, fixed, [] => decide (¬Equation fixed)
  | 0, _, _::_ => false
  | fuel+1, fixed, s::ss =>
    rejects (combine (point fixed) (boundsOf (s::ss))) ||
      (checkExponents fuel (fixed*factor s.prime s.exponent) ss &&
       checkExponents fuel fixed (ss++[s.bump]))

theorem checkExponents_sound (fuel : ℕ) {fixed : Fraction} (hf : 0 < fixed.2)
    {ss as} (coverage : List.Forall₂ Matches ss as)
    (checked : checkExponents fuel fixed ss = true) : ¬ Equation (fixed*as.prod) := by
  induction fuel generalizing fixed ss as with
  | zero =>
    cases coverage with
    | nil => simpa [checkExponents] using checked
    | cons => simp [checkExponents] at checked
  | succ fuel ih =>
    cases coverage with
    | nil => simpa [checkExponents] using checked
    | @cons s a ss as h hs =>
      simp only [checkExponents,Bool.or_eq_true,Bool.and_eq_true] at checked
      rcases checked with closed | ⟨left,right⟩
      · exact rejects_sound (fitsMul (fitsPoint _ hf) (listFits (.cons h hs))) closed
      · obtain ⟨hp,e,he,rfl⟩ := h
        by_cases same : e = s.exponent
        · subst e
          have hd : 0 < (fixed*factor s.prime s.exponent).2 :=
            Nat.mul_pos hf (pow_pos (by omega) _)
          simpa [List.prod_cons,mul_assoc] using ih hd hs left
        · have next : Matches s.bump (factor s.prime e) :=
            ⟨hp,e,by change s.exponent+1 ≤ e; omega,rfl⟩
          have rotated := List.rel_append hs (List.Forall₂.cons next .nil)
          simpa [List.prod_cons,List.prod_append,mul_comm,mul_left_comm,mul_assoc] using
            ih hf rotated right

end PrizeFormalizations.Erdos470.FiveCertificate
