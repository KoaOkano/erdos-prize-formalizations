import Mathlib

/-!
# Exact polynomial certificates for planar three-distance sets

The variables are the positive differences between the three normalized
squared distances. A vanishing Gram determinant gives a cubic polynomial.
An integer linear combination with positive coefficients can exclude two
determinant types from the same configuration.

The seven-point case follows from Erdős and Fishburn's classification of
three-distance sets (1996). This development checks the polynomial
obstructions directly. Formalization by Koa Okano with OpenAI Codex.
-/

namespace PrizeFormalizations.Erdos132.Seven

abbrev Term := (ℕ × ℕ) × ℤ
abbrev Poly := List Term

def termValue (s t : ℝ) (a : Term) : ℝ := a.2 * s^a.1.1 * t^a.1.2

def eval (s t : ℝ) : Poly → ℝ
  | [] => 0
  | a::ps => termValue s t a + eval s t ps

private def earlier (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

private def insertTerm (a : Term) : Poly → Poly
  | [] => [a]
  | b::ps =>
    if a.1 = b.1 then (a.1,a.2+b.2)::ps
    else if earlier a.1 b.1 then a::b::ps else b::insertTerm a ps

def normalize (p : Poly) : Poly := (p.foldr insertTerm []).filter (fun a => a.2 != 0)

private theorem eval_insert (s t : ℝ) (a : Term) (p : Poly) :
    eval s t (insertTerm a p) = termValue s t a + eval s t p := by
  induction p with
  | nil => rfl
  | cons b ps ih =>
    simp only [insertTerm]
    split_ifs with h h'
    · simp only [eval,termValue,h,Int.cast_add]
      ring
    · rfl
    · simp only [eval,ih]
      ring

theorem eval_normalize (s t : ℝ) (p : Poly) : eval s t (normalize p) = eval s t p := by
  have filterZero (l : Poly) :
      eval s t (l.filter (fun a => a.2 != 0)) = eval s t l := by
    induction l with
    | nil => rfl
    | cons a as ih =>
      by_cases h : a.2 = 0 <;> simp [h,eval,termValue,ih]
  rw [normalize,filterZero]
  induction p with
  | nil => rfl
  | cons a as ih => simpa [eval,eval_insert] using congrArg (termValue s t a + ·) ih

theorem eval_append (s t : ℝ) (p q : Poly) :
    eval s t (p++q) = eval s t p + eval s t q := by
  induction p with
  | nil => simp [eval]
  | cons a ps ih => simp [eval,ih,add_assoc]

def scale (k : ℤ) (p : Poly) : Poly := p.map (fun a => (a.1,k*a.2))

theorem eval_scale (s t : ℝ) (k : ℤ) (p : Poly) :
    eval s t (scale k p) = (k : ℝ)*eval s t p := by
  induction p with
  | nil => simp [scale,eval]
  | cons a as ih =>
    change termValue s t (a.1,k*a.2) + eval s t (scale k as) = _
    simp only [eval,termValue,Int.cast_mul,ih]
    ring

private def termMul (a b : Term) : Term :=
  ((a.1.1+b.1.1,a.1.2+b.1.2),a.2*b.2)

def mul (p q : Poly) : Poly := p.flatMap (fun a => q.map (termMul a))

theorem eval_mul (s t : ℝ) (p q : Poly) : eval s t (mul p q) = eval s t p * eval s t q := by
  have perTerm (a : Term) (l : Poly) : eval s t (l.map (termMul a)) = termValue s t a * eval s t l := by
    induction l with
    | nil => simp [eval]
    | cons b bs ih =>
      simp only [List.map_cons,eval,ih,termMul,termValue,Int.cast_mul,pow_add]
      ring
  induction p with
  | nil => simp [mul,eval]
  | cons a as ih =>
    change eval s t (q.map (termMul a) ++ mul as q) = _
    rw [eval_append,perTerm,ih,eval,add_mul]

def linear (a b c : ℤ) : Poly := [((0,0),a),((1,0),b),((0,1),c)]

def lengthPoly (c : ℕ) : Poly :=
  if c = 0 then linear 1 0 0 else if c = 1 then linear 1 1 0 else linear 1 1 1

def squaredLength (s t : ℝ) (c : ℕ) : ℝ := if c=0 then 1 else if c=1 then 1+s else 1+s+t

theorem eval_length (s t : ℝ) (c : ℕ) : eval s t (lengthPoly c) = squaredLength s t c := by
  simp only [lengthPoly,squaredLength]
  split_ifs <;> simp [linear,eval,termValue,add_assoc]

def gramValue (a b c d e f : ℝ) : ℝ :=
  let u := a+b-c
  let v := a+d-e
  let w := b+d-f
  4*a*b*d + u*v*w - a*w*w - b*v*v - d*u*u

private def triple (p q r : Poly) := mul p (mul q r)

private def gramPoly (a b c d e f : Poly) : Poly :=
  let u := a++b++scale (-1) c
  let v := a++d++scale (-1) e
  let w := b++d++scale (-1) f
  scale 4 (triple a b d) ++ triple u v w ++ scale (-1) (triple a w w) ++
    scale (-1) (triple b v v) ++ scale (-1) (triple d u u)

def digit (k i : ℕ) : ℕ := k / 3^i % 3

def gramAt (k : ℕ) : Poly :=
  let d i := lengthPoly (digit k i)
  gramPoly (d 0) (d 1) (d 2) (d 3) (d 4) (d 5)

theorem eval_gramAt (s t : ℝ) (k : ℕ) :
    eval s t (gramAt k) =
    let d i := squaredLength s t (digit k i)
    gramValue (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) := by
  simp only [gramAt,gramPoly,triple,eval_append,eval_mul,eval_scale,eval_length,gramValue]
  push_cast
  ring

def positive (p : Poly) : Bool :=
  p.all (fun a => decide (0 ≤ a.2)) && p.any (fun a => decide (0 < a.2))

theorem eval_positive {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {p : Poly}
    (checked : positive p = true) : 0 < eval s t p := by
  have nn (q : Poly) (good : q.all (fun a => decide (0 ≤ a.2)) = true) : 0 ≤ eval s t q := by
    induction q with
    | nil => exact le_rfl
    | cons a as ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at good
      apply add_nonneg _ (ih good.2)
      exact mul_nonneg (mul_nonneg (by exact_mod_cast good.1) (pow_nonneg hs.le _)) (pow_nonneg ht.le _)
  induction p with
  | nil => simp [positive] at checked
  | cons a as ih =>
    simp only [positive,List.all_cons,List.any_cons,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq] at checked
    obtain ⟨⟨head,rest⟩,found⟩ := checked
    rcases found with pos | tail
    · apply add_pos_of_pos_of_nonneg _ (nn as rest)
      exact mul_pos (mul_pos (by exact_mod_cast pos) (pow_pos hs _)) (pow_pos ht _)
    · have next : positive as = true := by
        simp only [positive,Bool.and_eq_true]
        exact ⟨rest,tail⟩
      apply add_pos_of_nonneg_of_pos _ (ih next)
      exact mul_nonneg (mul_nonneg (by exact_mod_cast head) (pow_nonneg hs.le _)) (pow_nonneg ht.le _)

end PrizeFormalizations.Erdos132.Seven
