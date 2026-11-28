import Prize.Erdos470.FiveCases

/-! # Coverage of the second-prime intervals used in the numerical proof -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

def ranges : List Row :=
  [
    (631,[(632,642),(643,646),(647,652),(653,658),(659,660),(661,672),(673,676),(677,682),(683,690),(691,700),(701,718),(719,738),(739,834)]),
    (641,[(642,646),(647,652),(653,658),(659,660),(661,672),(673,676),(677,682),(683,690),(691,700),(701,718),(719,742),(743,834)]),
    (643,[(644,652),(653,658),(659,660),(661,672),(673,676),(677,682),(683,690),(691,700),(701,718),(719,742),(743,834)]),
    (647,[(648,658),(659,660),(661,672),(673,676),(677,682),(683,690),(691,708),(709,732),(733,834)]),
    (653,[(654,660),(661,672),(673,676),(677,682),(683,690),(691,708),(709,732),(733,834)]),
    (659,[(660,672),(673,676),(677,682),(683,690),(691,708),(709,738),(739,834)]),
    (661,[(662,676),(677,682),(683,690),(691,708),(709,738),(739,834)]),
    (673,[(674,682),(683,700),(701,726),(727,834)]),
    (677,[(678,700),(701,732),(733,834)]),
    (683,[(684,718),(719,834)]),
    (691,[(692,738),(739,834)]),
    (701,[(702,834)]),
    (709,[(710,834)]),
    (719,[(720,834)]),
    (727,[(728,834)]),
    (733,[(734,834)]),
    (739,[(740,834)]),
    (743,[(744,834)]),
    (751,[(752,834)]),
    (757,[(758,834)]),
    (761,[(762,834)]),
    (769,[(770,834)]),
    (773,[(774,834)])
  ]

set_option maxHeartbeats 0 in
private theorem smallestTable : ∀ i : Fin 154,
    candidatePrime (631+i.val) = true → 631+i.val ∈ ranges.map Prod.fst := by
  decide +kernel

theorem smallestCovered (a : ℕ) (start : 630 < a) (stop : a ≤ 784) (prime : a.Prime) :
    a ∈ ranges.map Prod.fst := by
  let i : Fin 154 := ⟨a-631,by omega⟩
  have value : 631+i.val = a := by dsimp [i]; omega
  have test := candidatePrime_of_prime prime (by omega)
  exact value ▸ smallestTable i (value.symm ▸ test)

theorem rangesCovered : ranges.all rowCovered = true := by decide +kernel

end PrizeFormalizations.Erdos470.FiveCertificate
