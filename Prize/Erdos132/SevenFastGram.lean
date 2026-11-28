import Prize.Erdos132.SevenPolynomials

/-! # Computing Gram coefficients with normalized intermediate polynomials -/

namespace PrizeFormalizations.Erdos132.Seven

private def difference (a b c : Poly) := normalize (a ++ b ++ scale (-1) c)

private def tripleProduct (a b c : Poly) := normalize (mul a (normalize (mul b c)))

/-- A Gram polynomial has degree at most three. Collecting terms after each
product keeps the kernel calculation small. -/
def compactGram (code : ℕ) : Poly :=
  let d (i : ℕ) := normalize (lengthPoly (digit code i))
  let u := difference (d 0) (d 1) (d 2)
  let v := difference (d 0) (d 3) (d 4)
  let w := difference (d 1) (d 3) (d 5)
  normalize (scale 4 (tripleProduct (d 0) (d 1) (d 3)) ++ tripleProduct u v w ++
    scale (-1) (tripleProduct (d 0) w w) ++ scale (-1) (tripleProduct (d 1) v v) ++
    scale (-1) (tripleProduct (d 3) u u))

theorem eval_compactGram (s t : ℝ) (code : ℕ) :
    eval s t (compactGram code) = eval s t (gramAt code) := by
  simp only [compactGram,difference,tripleProduct,eval_normalize,eval_append,eval_scale,
    eval_mul,eval_length,eval_gramAt,gramValue]
  push_cast
  ring

end PrizeFormalizations.Erdos132.Seven
