import Prize.Erdos470.FiveWindows
import Prize.Erdos470.PrimeSieve

/-! # A finite certificate for five distinct prime factors -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

def primesPass (low high : ℕ) (test : ℕ → Bool) : Bool :=
  (List.range' low (high+1-low)).all (fun p => if candidatePrime p then test p else true)

private theorem tested {low high p : ℕ} {test : ℕ → Bool}
    (checked : primesPass low high test = true) (pp : p.Prime)
    (lo : low ≤ p) (hi : p ≤ high) (large : 89 < p) : test p = true := by
  have mem : p ∈ List.range' low (high+1-low) := by
    apply List.mem_range'.2
    exact ⟨p-low,by omega,by simp; omega⟩
  simpa only [candidatePrime_of_prime pp large,if_true] using List.all_eq_true.mp checked p mem

def startSlot (p : ℕ) : Slot := ⟨p,1⟩

def cutAt (a b c d q : ℕ) : Bool :=
  let limit := limitingProduct [a,b,c,d,q]
  decide (32656*limit.1 ≤ 32865*limit.2)

def checkLast (a b c d : ℕ) : Bool :=
  let first := [startSlot a,startSlot b,startSlot c,startSlot d]
  let box := boundsOf first
  primesPass (max (d+1) (lowerEndpoint box)) (upperEndpoint box)
    (fun q => checkExponents 25 1 (first++[startSlot q]))

def checkPair (a b : ℕ) : Bool :=
  cutAt a b b b b || primesPass (b+1) 928 fun c =>
    cutAt a b c c c || primesPass (c+1) 1193 fun d =>
      cutAt a b c d d || checkLast a b c d

/-- Fix the smallest prime and check an inclusive interval for the second. -/
def checkRange (a low high : ℕ) : Bool := primesPass low high (checkPair a)

theorem checkRange_sound {a b c d q i j k l m low high : ℕ}
    (check : checkRange a low high = true) (inLow : low ≤ b) (inHigh : b ≤ high)
    (start : 630 < a) (ab : a < b) (bc : b < c) (cd : c < d) (dq : d < q)
    (bp : b.Prime) (cp : c.Prime) (dp : d.Prime) (qp : q.Prime)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ¬Equation (actualProduct [(a,i),(b,j),(c,k),(d,l),(q,m)]) := by
  intro eqn
  obtain ⟨_,_,ccap,dcap,qcap⟩ := fiveBounds start ab bc cd dq bp cp dp eqn
  have noCut (u v w x y : ℕ) (hu : 2 ≤ u ∧ u ≤ a) (hv : 2 ≤ v ∧ v ≤ b)
      (hw : 2 ≤ w ∧ w ≤ c) (hx : 2 ≤ x ∧ x ≤ d) (hy : 2 ≤ y ∧ y ≤ q) :
      cutAt u v w x y = false := by
    apply decide_eq_false
    intro cut
    exact upperCut (.cons hu (.cons hv (.cons hw (.cons hx (.cons hy .nil))))) cut eqn
  have no₂ := noCut a b b b b (by constructor <;> omega) (by constructor <;> omega)
    (by constructor <;> omega) (by constructor <;> omega) (by constructor <;> omega)
  have no₃ := noCut a b c c c (by constructor <;> omega) (by constructor <;> omega)
    (by constructor <;> omega) (by constructor <;> omega) (by constructor <;> omega)
  have no₄ := noCut a b c d d (by constructor <;> omega) (by constructor <;> omega)
    (by constructor <;> omega) (by constructor <;> omega) (by constructor <;> omega)
  have cb := tested (test := checkPair a) check bp inLow inHigh (by omega)
  simp only [checkPair,no₂,Bool.false_or] at cb
  have cc := tested cb cp bc ccap (by omega)
  simp only [no₃,Bool.false_or] at cc
  have c₄ := tested cc dp cd dcap (by omega)
  simp only [no₄,Bool.false_or] at c₄
  let first := [startSlot a,startSlot b,startSlot c,startSlot d]
  let selected := [factor a i,factor b j,factor c k,factor d l]
  have mk (p e : ℕ) (hp : 2 ≤ p) (he : 1 ≤ e) : Matches (startSlot p) (factor p e) :=
    ⟨hp,e,he,rfl⟩
  have cov : List.Forall₂ Matches first selected :=
    .cons (mk a i (by omega) hi) (.cons (mk b j (by omega) hj)
    (.cons (mk c k (by omega) hk) (.cons (mk d l (by omega) hl) .nil)))
  have whole : Equation (selected.prod*factor q m) := by
    simpa [selected,actualProduct,mul_assoc] using eqn
  obtain ⟨lower,upper⟩ := lastWindow (listFits cov) qp.two_le hm qcap whole
  have cq := tested (test := fun q => checkExponents 25 1 (first++[startSlot q]))
    c₄ qp (max_le (by omega) lower) upper (by omega)
  have full := List.rel_append cov (List.Forall₂.cons (mk q m qp.two_le hm) .nil)
  have blocked := checkExponents_sound 25 (fixed := 1) (by decide) full cq
  apply blocked
  simpa [List.prod_append] using whole

end PrizeFormalizations.Erdos470.FiveCertificate
