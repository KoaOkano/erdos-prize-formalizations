import Prize.Erdos470.FiveEnumeration

/-! # Kernel checks for second-prime intervals, part 6 of 12 -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem interval641_673_676 : checkRange 641 673 676 = true := by
  decide +kernel

theorem interval641_743_834 : checkRange 641 743 834 = true := by
  decide +kernel

theorem interval643_644_652 : checkRange 643 644 652 = true := by
  decide +kernel

theorem interval647_661_672 : checkRange 647 661 672 = true := by
  decide +kernel

theorem interval647_673_676 : checkRange 647 673 676 = true := by
  decide +kernel

theorem interval659_673_676 : checkRange 659 673 676 = true := by
  decide +kernel

theorem interval661_683_690 : checkRange 661 683 690 = true := by
  decide +kernel

end PrizeFormalizations.Erdos470.FiveCertificate
