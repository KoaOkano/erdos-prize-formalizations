import Prize.Erdos470.FiveEnumeration
import Prize.Erdos470.FiveSupport

/-! # Joining certified second-prime intervals into a support bound -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

abbrev Row := ℕ × List (ℕ × ℕ)

/-- Check that the intervals cover every integer between the endpoints. -/
def coversFrom (high : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | low, [] => decide (high < low)
  | low, i :: tail => decide (i.1 ≤ low ∧ low ≤ i.2) && coversFrom high (i.2+1) tail

private theorem covered {intervals : List (ℕ × ℕ)} {low high b : ℕ}
    (cov : coversFrom high low intervals = true) (lo : low ≤ b) (hi : b ≤ high) :
    ∃ i ∈ intervals, i.1 ≤ b ∧ b ≤ i.2 := by
  induction intervals generalizing low with
  | nil => simp [coversFrom] at cov; omega
  | cons i tail ih =>
    simp only [coversFrom,Bool.and_eq_true,decide_eq_true_eq] at cov
    by_cases now : b ≤ i.2
    · exact ⟨i,by simp,le_trans cov.1.1 lo,now⟩
    · obtain ⟨j,hj,bounds⟩ := ih cov.2 (by omega)
      exact ⟨j,by simp [hj],bounds⟩

def rowCovered (r : Row) : Bool := coversFrom 834 (r.1+1) r.2

def rowChecked (r : Row) : Bool := r.2.all (fun i => checkRange r.1 i.1 i.2)

private theorem fiveEntries {α : Type*} {data : List α} (h : data.length = 5) :
    ∃ a b c d q, data = [a,b,c,d,q] := by
  obtain ⟨a,as,ea,ha⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b,bs,eb,hb⟩ := List.length_eq_succ_iff.mp ha
  obtain ⟨c,cs,ec,hc⟩ := List.length_eq_succ_iff.mp hb
  obtain ⟨d,ds,ed,hd⟩ := List.length_eq_succ_iff.mp hc
  obtain ⟨q,qs,eq,hq⟩ := List.length_eq_succ_iff.mp hd
  exact ⟨a,b,c,d,q,by rw [← ea,← eb,← ec,← ed,← eq,List.length_eq_zero_iff.mp hq]⟩

/-- Verifying the finite list of intervals excludes all five-base multipliers,
including exponents larger than all the interval endpoints. -/
theorem supportBoundOfChecks (rows : List Row)
    (smallest : ∀ a : ℕ, 630 < a → a ≤ 784 → a.Prime → a ∈ rows.map Prod.fst)
    (coverage : rows.all rowCovered = true) (checks : rows.all rowChecked = true)
    {t : ℕ} (rough : ∀ p ∈ t.primeFactors, 630 < p)
    (eqn : 32656 * ArithmeticFunction.sigma 1 t = 32865*t+105) :
    6 ≤ t.primeFactors.card := by
  have lower := atLeastFive rough eqn
  by_contra! small
  have len : (primeData t).length = 5 := by
    simpa [primeData] using (show t.primeFactors.card = 5 by omega)
  obtain ⟨a,b,c,d,q,shape⟩ := fiveEntries len
  have entry (z) (hz : z ∈ [a,b,c,d,q]) := primeData_entry (shape ▸ hz : z ∈ primeData t)
  have ha := entry a (by simp)
  have hb := entry b (by simp)
  have hc := entry c (by simp)
  have hd := entry d (by simp)
  have hq := entry q (by simp)
  have start := rough a.1 ha.1
  have ordered := primeData_sorted t
  rw [shape] at ordered
  have oa := List.pairwise_cons.mp ordered
  have ob := List.pairwise_cons.mp oa.2
  have oc := List.pairwise_cons.mp ob.2
  have od := List.pairwise_cons.mp oc.2
  have ab := oa.1 b (by simp)
  have bc := ob.1 c (by simp)
  have cd := oc.1 d (by simp)
  have dq := od.1 q (by simp)
  have actual := primeData_equation eqn
  rw [shape] at actual
  obtain ⟨acap,bcap,_,_,_⟩ := fiveBounds start ab bc cd dq hb.2.1 hc.2.1 hd.2.1 actual
  obtain ⟨r,hr,base⟩ := List.mem_map.mp (smallest a.1 start acap ha.2.1)
  have cov := List.all_eq_true.mp coverage r hr
  obtain ⟨i,hi,lo,up⟩ := covered (show coversFrom 834 (r.1+1) r.2 = true from cov)
    (show r.1+1 ≤ b.1 by omega) bcap
  have row := List.all_eq_true.mp checks r hr
  have interval := List.all_eq_true.mp (show r.2.all _ = true from row) i hi
  change checkRange r.1 i.1 i.2 = true at interval
  rw [base] at interval
  exact checkRange_sound interval lo up start ab bc cd dq hb.2.1 hc.2.1 hd.2.1 hq.2.1
    ha.2.2 hb.2.2 hc.2.2 hd.2.2 hq.2.2 actual

end PrizeFormalizations.Erdos470.FiveCertificate
