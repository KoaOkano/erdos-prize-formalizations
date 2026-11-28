import Prize.Erdos470.FiveEnumeration

/-! # Kernel checks for second-prime intervals, part 12 of 12 -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem interval631_661_672 : checkRange 631 661 672 = true := by
  decide +kernel

theorem interval631_719_738 : checkRange 631 719 738 = true := by
  decide +kernel

theorem interval641_659_660 : checkRange 641 659 660 = true := by
  decide +kernel

theorem interval643_743_834 : checkRange 643 743 834 = true := by
  decide +kernel

theorem interval653_677_682 : checkRange 653 677 682 = true := by
  decide +kernel

theorem interval661_691_708 : checkRange 661 691 708 = true := by
  decide +kernel

theorem interval677_701_732 : checkRange 677 701 732 = true := by
  decide +kernel

end PrizeFormalizations.Erdos470.FiveCertificate
