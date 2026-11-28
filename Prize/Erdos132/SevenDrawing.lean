import Prize.Erdos132.SevenEncoding
import Prize.Erdos132.SevenLabels

/-! # Realizing the graph encoding for an actual finite set of planar points -/

open Finset
open scoped Classical

namespace PrizeFormalizations.Erdos132.Seven

theorem threeRadii (D : Finset ℝ) (size : D.card = 3) (pos : ∀ d ∈ D, 0 < d) :
    ∃ P : Palette, ∀ d, P.contains d ↔ d ∈ D := by
  classical
  let f := D.orderIsoOfFin size
  let P : Palette := ⟨f 0, f 1, f 2, pos _ (f 0).property,
    f.strictMono (show (0 : Fin 3) < 1 by decide),
    f.strictMono (show (1 : Fin 3) < 2 by decide)⟩
  refine ⟨P,fun d => ⟨?_,?_⟩⟩
  · rintro (rfl|rfl|rfl)
    · exact (f 0).property
    · exact (f 1).property
    · exact (f 2).property
  · intro hd
    obtain ⟨i,eq⟩ := f.surjective ⟨d,hd⟩
    have value := congrArg Subtype.val eq
    fin_cases i
    · exact Or.inl value.symm
    · exact Or.inr (Or.inl value.symm)
    · exact Or.inr (Or.inr value.symm)

structure Drawing (A : Finset Plane) (n : ℕ) (P : Palette) where
  lab : Fin n ≃ A
  code : ℕ
  bound : code < 4^(edgeCount n)
  colors : boundedColors code n
  ordered : sortedAnchors code n
  geometry : ∀ a b i j : ℕ, a < b → b < i → i < j → j < n →
    let k := quadCode code a b i j
    k < 729 ∧ eval P.gapS P.gapT (gramAt k) = 0
  distance : ∀ a b : Fin n, a ≠ b → ∀ c : Fin 3,
    unorderedColor code a.val b.val = c.val ↔ dist (lab a).val (lab b).val = P.radius c

/-- The verifier examines a labelling of every actual configuration, including
ones for which several non-anchor vertices have the same sorting key. -/
theorem existsDrawing (A : Finset Plane) {n : ℕ} (size : A.card = n) (enough : 2 ≤ n)
    (cap : n ≤ 8) (P : Palette)
    (inside : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → P.contains (dist a b)) :
    Nonempty (Drawing A n P) := by
  classical
  let col (p q : A) := P.color (dist p.val q.val)
  obtain ⟨lab,sorted⟩ := orderedLabels (V := A) (by simpa using size) enough col
  let pt (i : ℕ) : Plane := if h : i < n then (lab ⟨i,h⟩).val else 0
  have get (k : Fin n) : pt k.val = (lab k).val := by simp [pt,k.isLt]
  let paint (i j : ℕ) := P.color (dist (pt i) (pt j))
  let g := encode n paint
  have limit (i j : ℕ) (_ : i < j) (_ : j < n) : paint i j < 3 := P.color_lt _
  have edge {i j : ℕ} (ij : i < j) (jn : j < n) : edgeColor g i j = paint i j :=
    encode_edge cap limit ij jn
  have valid {i j : ℕ} (ij : i < j) (jn : j < n) : P.contains (dist (pt i) (pt j)) := by
    have hi : i < n := ij.trans jn
    rw [get ⟨i,hi⟩,get ⟨j,jn⟩]
    apply inside _ (lab ⟨i,hi⟩).property _ (lab ⟨j,jn⟩).property
    intro eq
    have same := lab.injective (Subtype.ext eq)
    exact ij.ne (congrArg Fin.val same)
  refine ⟨⟨lab,g,encode_bound cap limit,fun i j ij jn => (edge ij jn) ▸ limit i j ij jn,?_,?_,?_⟩⟩
  · intro j hj jn
    have hprev : j-1 < n := by omega
    have result := sorted ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨j-1,hprev⟩ ⟨j,jn⟩ rfl rfl
      (by change 2 ≤ j-1; omega) (by change j-1 < j; omega)
    unfold anchorKey
    rw [edge (i := 0) (by omega) hprev,edge (i := 1) (by omega) hprev,
      edge (i := 0) (by omega) jn,edge (i := 1) (by omega) jn]
    simpa [paint,pt,col,hprev,jn,show 0<n by omega,show 1<n by omega] using result
  · intro a b i j ab bi ij jn
    dsimp only
    unfold quadCode
    have bn := bi.trans (ij.trans jn)
    have inn := ij.trans jn
    rw [edge ab bn,edge (ab.trans bi) inn,edge bi inn,edge (ab.trans (bi.trans ij)) jn,
      edge (bi.trans ij) jn,edge ij jn]
    exact gram_of_quad P _ _ _ _ (valid ab bn) (valid (ab.trans bi) inn) (valid bi inn)
      (valid (ab.trans (bi.trans ij)) jn) (valid (bi.trans ij) jn) (valid ij jn)
  · intro a b ne c
    have unequal : a.val ≠ b.val := fun h => ne (Fin.ext h)
    rcases lt_or_gt_of_ne unequal with h | h
    · rw [unorderedColor,min_eq_left h.le,max_eq_right h.le,edge h b.isLt]
      simpa [paint,get] using (P.color_eq (valid h b.isLt) c)
    · rw [unorderedColor,min_eq_right h.le,max_eq_left h.le,edge h a.isLt]
      simpa only [paint,get,dist_comm (lab b).val (lab a).val] using
        (P.color_eq (valid h a.isLt) c)

end PrizeFormalizations.Erdos132.Seven
