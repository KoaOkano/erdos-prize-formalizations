import Prize.Erdos132.SevenGraph
import Prize.Erdos132.SevenShape

/-! # Encoding the distances of a labelled planar configuration -/

namespace PrizeFormalizations.Erdos132.Seven

private def pack : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + 4 * pack cs

private theorem pack_lt (cs : List ℕ) (bounded : ∀ c ∈ cs, c < 4) : pack cs < 4^cs.length := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have hc := bounded c (by simp)
    have hcs := ih (fun d hd => bounded d (by simp [hd]))
    simp only [pack,List.length_cons,pow_succ]
    omega

private theorem pack_read (cs : List ℕ) (bounded : ∀ c ∈ cs, c < 4) (i : ℕ)
    (hi : i < cs.length) : edgeDigit (pack cs) i = cs[i] := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    have hc := bounded c (by simp)
    have hh (d) (hd : d ∈ cs) := bounded d (by simp [hd])
    cases i with
    | zero =>
      simp only [edgeDigit,pack,pow_zero,Nat.div_one,List.getElem_cons_zero]
      omega
    | succ i =>
      have step : (c+4*pack cs)/4 = pack cs := by omega
      have index : i < cs.length := by simpa using hi
      change (c+4*pack cs)/4^(i+1)%4 = cs[i]'index
      rw [pow_succ',← Nat.div_div_eq_div_mul,step]
      exact ih hh i (by simpa using hi)

private theorem plans : ∀ n : Fin 9, (pairs n.val).length = edgeCount n.val := by
  decide +kernel

private theorem lookup : ∀ (n : Fin 9) (i j : Fin 8), i.val < j.val → j.val < n.val →
    (pairs n.val)[edgeIndex i.val j.val]? = some (i.val,j.val) := by decide +kernel

def encode (n : ℕ) (paint : ℕ → ℕ → ℕ) : ℕ :=
  pack ((pairs n).map (fun e => paint e.1 e.2))

private theorem digits_lt {n : ℕ} {paint : ℕ → ℕ → ℕ}
    (hc : ∀ i j, i < j → j < n → paint i j < 3) :
    ∀ c ∈ (pairs n).map (fun e => paint e.1 e.2), c < 4 := by
  intro c h
  obtain ⟨⟨i,j⟩,early,rfl⟩ := List.mem_map.mp h
  obtain ⟨ij,jn⟩ := mem_pairs.mp early
  exact (hc i j ij jn).trans (by decide)

theorem encode_bound {n : ℕ} {paint : ℕ → ℕ → ℕ} (cap : n ≤ 8)
    (hc : ∀ i j, i < j → j < n → paint i j < 3) : encode n paint < 4^(edgeCount n) := by
  simpa [encode,plans ⟨n,by omega⟩] using pack_lt _ (digits_lt hc)

theorem encode_edge {n : ℕ} {paint : ℕ → ℕ → ℕ} (cap : n ≤ 8)
    (hc : ∀ i j, i < j → j < n → paint i j < 3) {i j : ℕ} (ij : i < j) (jn : j < n) :
    edgeColor (encode n paint) i j = paint i j := by
  have found := lookup ⟨n,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ ij jn
  have entry : ((pairs n).map (fun e => paint e.1 e.2))[edgeIndex i j]? = some (paint i j) := by
    rw [List.getElem?_map,found]
    rfl
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp entry
  exact (pack_read _ (digits_lt hc) _ hi).trans eq

private def ternary (a b c d e f : ℕ) := a+3*(b+3*(c+3*(d+3*(e+3*f))))

private theorem ternary_digits : ∀ a b c d e f : Fin 3,
    let k := ternary a b c d e f
    k < 729 ∧ digit k 0 = a ∧ digit k 1 = b ∧ digit k 2 = c ∧
      digit k 3 = d ∧ digit k 4 = e ∧ digit k 5 = f := by
  decide +kernel

set_option maxHeartbeats 3000000 in
/-- Six distances of four planar points satisfy the normalized Gram equation
recorded by their ternary code. -/
theorem gram_of_quad (P : Palette) (o a b c : Plane)
    (oa : P.contains (dist o a)) (ob : P.contains (dist o b)) (ab : P.contains (dist a b))
    (oc : P.contains (dist o c)) (ac : P.contains (dist a c)) (bc : P.contains (dist b c)) :
    let k := ternary (P.color (dist o a)) (P.color (dist o b)) (P.color (dist a b))
               (P.color (dist o c)) (P.color (dist a c)) (P.color (dist b c))
    k < 729 ∧ eval P.gapS P.gapT (gramAt k) = 0 := by
  let col (p q : Plane) : Fin 3 := ⟨P.color (dist p q),P.color_lt _⟩
  obtain ⟨bound,h0,h1,h2,h3,h4,h5⟩ := ternary_digits (col o a) (col o b) (col a b)
    (col o c) (col a c) (col b c)
  refine ⟨bound,?_⟩
  rw [eval_gramAt]
  dsimp only
  rw [h0,h1,h2,h3,h4,h5]
  change gramValue (squaredLength _ _ (P.color (dist o a))) (squaredLength _ _ (P.color (dist o b)))
    (squaredLength _ _ (P.color (dist a b))) (squaredLength _ _ (P.color (dist o c)))
    (squaredLength _ _ (P.color (dist a c))) (squaredLength _ _ (P.color (dist b c))) = 0
  rw [← P.normalized oa,← P.normalized ob,← P.normalized ab,← P.normalized oc,
    ← P.normalized ac,← P.normalized bc]
  exact planarGram o a b c (P.low^2)

end PrizeFormalizations.Erdos132.Seven
