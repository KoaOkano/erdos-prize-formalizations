import Mathlib

/-! # Labelling the vertices of a complete edge-coloured graph -/

namespace PrizeFormalizations.Erdos132.Seven

/-- Fix two anchors and sort the remaining vertices by their two colours to
the anchors. Choosing this order cuts down the finite graph search. -/
theorem orderedLabels {V : Type*} [Fintype V] {n : ℕ} (card : Fintype.card V = n)
    (enough : 2 ≤ n) (paint : V → V → ℕ) :
    ∃ lab : Fin n ≃ V, ∀ a b u v : Fin n, a.val = 0 → b.val = 1 →
      2 ≤ u.val → u.val < v.val →
      paint (lab a) (lab u) + 3 * paint (lab b) (lab u) ≤
      paint (lab a) (lab v) + 3 * paint (lab b) (lab v) := by
  classical
  have large : 1 < (Finset.univ : Finset V).card := by simpa [card] using (show 1 < n by omega)
  obtain ⟨x,_,y,_,xy⟩ := Finset.one_lt_card.mp large
  let rest := ((Finset.univ : Finset V).erase x).erase y
  let rank (z : V) := paint x z + 3 * paint y z
  let before (a b : V) := decide (rank a ≤ rank b)
  let tail := rest.toList.mergeSort before
  have perm : tail.Perm rest.toList := List.mergeSort_perm _ _
  have tailMem (z : V) : z ∈ tail ↔ z ≠ y ∧ z ≠ x := by
    rw [perm.mem_iff]
    simp [rest]
  have ordered : tail.Pairwise (fun a b => rank a ≤ rank b) := by
    have trans : ∀ a b c, before a b → before b c → before a c := by
      simp only [before, decide_eq_true_eq]
      exact fun _ _ _ => Nat.le_trans
    have total : ∀ a b, before a b || before b a := by
      simpa [before] using fun (a b : V) => Nat.le_total (rank a) (rank b)
    simpa only [before, decide_eq_true_eq] using List.pairwise_mergeSort trans total rest.toList
  let xs := x :: y :: tail
  have xsNodup : xs.Nodup := by
    have nt : tail.Nodup := perm.nodup_iff.mpr rest.nodup_toList
    simp [xs,List.nodup_cons,tailMem,xy,nt]
  have all (z : V) : z ∈ xs := by
    by_cases hx : z=x
    · simp [xs,hx]
    by_cases hy : z=y
    · simp [xs,hy]
    simp [xs,tailMem,hx,hy]
  let e := List.Nodup.getEquivOfForallMemList xs xsNodup all
  have size : xs.length = n := by simpa [card] using Fintype.card_congr e
  let lab := (finCongr size.symm).trans e
  have tailSize : tail.length + 2 = n := by simpa [xs] using size
  have readTail (i : Fin n) (hi : 2 ≤ i.val) :
      lab i = tail[i.val-2]'(by have := i.isLt; omega) := by
    have reduce : i = ⟨(i.val-2)+2, by have := i.isLt; omega⟩ := Fin.ext (by change i.val = i.val-2+2; omega)
    calc
      lab i = lab ⟨(i.val-2)+2, _⟩ := congrArg lab reduce
      _ = _ := rfl
  refine ⟨lab, ?_⟩
  intro a b u v ha hb hu huv
  have first : lab a = x := by
    have eq : a = ⟨0,by omega⟩ := Fin.ext ha
    exact congrArg lab eq
  have second : lab b = y := by
    have eq : b = ⟨1,by omega⟩ := Fin.ext hb
    exact congrArg lab eq
  rw [first,second,readTail u hu,readTail v (by omega)]
  exact List.pairwise_iff_getElem.mp ordered _ _ _ _ (by omega)

end PrizeFormalizations.Erdos132.Seven
