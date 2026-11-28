import Prize.Erdos470.FiveCertificate

/-! # Finite prime bounds in the five-factor excess-630 equation -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

def actualProduct (ps : List (ℕ × ℕ)) : Fraction := (ps.map (fun z => factor z.1 z.2)).prod

def limitingProduct (lower : List ℕ) : Fraction :=
  (lower.map (fun p => (p,p-1))).prod

private theorem belowTrans {a b c : Fraction} (hb : 0 < b.2)
    (ab : Below a b) (bc : Below b c) : Below a c := by
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    _ = (a.1*b.2)*c.2 := by ring
    _ ≤ (b.1*a.2)*c.2 := Nat.mul_le_mul_right _ ab
    _ = (b.1*c.2)*a.2 := by ring
    _ ≤ (c.1*b.2)*a.2 := Nat.mul_le_mul_right _ bc
    _ = _ := by ring

private theorem belowLimit {low p e : ℕ} (h : 2 ≤ low) (hle : low ≤ p) :
    Below (factor p e) (low,low-1) := by
  have self := geometric_identity (p := p) (by omega) e
  apply belowTrans (b := (p,p-1)) (by change 0 < p-1; omega)
  · change geometric p e*(p-1) ≤ p*p^e
    omega
  · change p*(low-1) ≤ low*(p-1)
    have pl := congrArg (fun z => low*z) (show p-1+1=p by omega)
    have lp := congrArg (fun z => p*z) (show low-1+1=low by omega)
    nlinarith only [pl,lp,hle]

private theorem productBelowLimit {lower data}
    (h : List.Forall₂ (fun l (z : ℕ × ℕ) => 2 ≤ l ∧ l ≤ z.1) lower data) :
    Below (actualProduct data) (limitingProduct lower) ∧
    0 < (actualProduct data).2 ∧ 0 < (limitingProduct lower).2 := by
  induction h with
  | nil => exact ⟨le_rfl,by decide,by decide⟩
  | @cons l z ls zs cond _ ih =>
    obtain ⟨hlo,hp⟩ := cond
    exact ⟨belowMul (belowLimit hlo hp) ih.1,
      Nat.mul_pos (pow_pos (by omega : 0 < z.1) z.2) ih.2.1,
      Nat.mul_pos (by omega : 0 < l-1) ih.2.2⟩

theorem upperCut {lower data} (h : List.Forall₂
    (fun l (z : ℕ × ℕ) => 2 ≤ l ∧ l ≤ z.1) lower data)
    (cut : 32656*(limitingProduct lower).1 ≤ 32865*(limitingProduct lower).2) :
    ¬Equation (actualProduct data) := by
  obtain ⟨le,an,un⟩ := productBelowLimit h
  apply rejects_sound (b := ⟨actualProduct data,limitingProduct lower⟩)
  · exact ⟨le_rfl,le,le_rfl,an,un⟩
  · simpa only [rejects,decide_eq_true_eq] using Or.inr cut

private theorem initialPrimes : ∀ i : Fin 647, 631 ≤ i.val → i.val.Prime →
    i.val = 631 ∨ i.val = 641 ∨ i.val = 643 := by decide +kernel

/-- Bounds for the sorted prime factors, valid for arbitrary exponents. -/
theorem fiveBounds {a b c d q i j k l m : ℕ} (start : 630 < a)
    (ab : a < b) (bc : b < c) (cd : c < d) (dq : d < q)
    (bp : b.Prime) (cp : c.Prime) (dp : d.Prime)
    (eqn : Equation (actualProduct [(a,i),(b,j),(c,k),(d,l),(q,m)])) :
    a ≤ 784 ∧ b ≤ 834 ∧ c ≤ 928 ∧ d ≤ 1193 ∧ q ≤ 7745 := by
  have blo : 641 ≤ b := by
    by_contra! low
    have := initialPrimes ⟨b,by omega⟩ (by change 631 ≤ b; omega) bp
    dsimp at this
    omega
  have clo : 643 ≤ c := by
    by_contra! low
    have := initialPrimes ⟨c,by omega⟩ (by change 631 ≤ c; omega) cp
    dsimp at this
    omega
  have dlo : 647 ≤ d := by
    by_contra! low
    have := initialPrimes ⟨d,by omega⟩ (by change 631 ≤ d; omega) dp
    dsimp at this
    omega
  have exclude (x₁ x₂ x₃ x₄ x₅ : ℕ)
      (h₁ : 2 ≤ x₁ ∧ x₁ ≤ a) (h₂ : 2 ≤ x₂ ∧ x₂ ≤ b) (h₃ : 2 ≤ x₃ ∧ x₃ ≤ c)
      (h₄ : 2 ≤ x₄ ∧ x₄ ≤ d) (h₅ : 2 ≤ x₅ ∧ x₅ ≤ q)
      (cut : 32656*(limitingProduct [x₁,x₂,x₃,x₄,x₅]).1 ≤
        32865*(limitingProduct [x₁,x₂,x₃,x₄,x₅]).2) : False :=
    upperCut (.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ .nil))))) cut eqn
  refine ⟨?_,?_,?_,?_,?_⟩ <;> by_contra! large
  · apply exclude 785 785 785 785 785 <;> first | exact ⟨by omega,by omega⟩ | decide
  · apply exclude 631 835 835 835 835 <;> first | exact ⟨by omega,by omega⟩ | decide
  · apply exclude 631 641 929 929 929 <;> first | exact ⟨by omega,by omega⟩ | decide
  · apply exclude 631 641 643 1194 1194 <;> first | exact ⟨by omega,by omega⟩ | decide
  · apply exclude 631 641 643 647 7746 <;> first | exact ⟨by omega,by omega⟩ | decide

def lowerEndpoint (b : Bounds) : ℕ :=
  (32656*b.lower.1-105)/(32865*b.lower.2-32656*b.lower.1)

def upperEndpoint (b : Bounds) : ℕ :=
  if 32656*b.upper.1 < 32865*b.upper.2 then
    min 7745 (32865*b.upper.2/(32865*b.upper.2-32656*b.upper.1))
  else 7745

/-- The interval for the last prime may be computed from the first four
prime bases even when their exponents are unknown. -/
theorem lastWindow {b : Bounds} {a : Fraction} {q e : ℕ} (cov : Fits b a)
    (qp : 2 ≤ q) (qe : 1 ≤ e) (bounded : q ≤ 7745) (eqn : Equation (a*factor q e)) :
    lowerEndpoint b ≤ q ∧ q ≤ upperEndpoint b := by
  let s : Slot := ⟨q,1⟩
  have hf : Matches s (factor q e) := ⟨qp,e,qe,rfl⟩
  have both := fitsMul cov (slotFits hf)
  let box := combine b s.bounds
  have allowed : ¬ (32865*box.lower.2+105 < 32656*box.lower.1 ∨
      32656*box.upper.1 ≤ 32865*box.upper.2) := by
    intro h
    have checked : rejects box = true := decide_eq_true h
    exact rejects_sound both checked eqn
  push Not at allowed
  obtain ⟨lo,hi⟩ := allowed
  change 32656*(b.lower.1*(q*1+1)) ≤ 32865*(b.lower.2*(q^1))+105 at lo
  change 32865*(b.upper.2*(q-1)) < 32656*(b.upper.1*q) at hi
  simp only [mul_one,pow_one] at lo
  constructor
  · unfold lowerEndpoint
    apply Nat.div_le_of_le_mul
    by_cases h : 32656*b.lower.1 ≤ 32865*b.lower.2
    · have hx : 32865*b.lower.2-32656*b.lower.1+32656*b.lower.1=32865*b.lower.2 := by omega
      have eq := congrArg (fun z => z*q) hx
      have aux : 32656*b.lower.1 ≤ (32865*b.lower.2-32656*b.lower.1)*q+105 := by
        nlinarith only [lo,eq]
      omega
    · have large : 32865*b.lower.2+1 ≤ 32656*b.lower.1 := by omega
      have mul := Nat.mul_le_mul_right q large
      have aux : 32656*b.lower.1 ≤ 105 := by nlinarith only [lo,mul,qp]
      omega
  · unfold upperEndpoint
    split_ifs with h
    · refine le_min bounded ((Nat.le_div_iff_mul_le (by omega)).mpr ?_)
      have hx : 32865*b.upper.2-32656*b.upper.1+32656*b.upper.1=32865*b.upper.2 := by omega
      have qx := congrArg (fun z => (32865*b.upper.2)*z) (show q-1+1=q by omega)
      have dx := congrArg (fun z => z*q) hx
      nlinarith only [hi,qx,dx]
    · exact bounded

end PrizeFormalizations.Erdos470.FiveCertificate
