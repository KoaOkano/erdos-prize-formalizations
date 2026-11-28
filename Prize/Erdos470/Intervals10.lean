import Prize.Erdos470.FiveEnumeration

/-! # Kernel checks for second-prime intervals, part 11 of 12 -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem interval631_677_682 : checkRange 631 677 682 = true := by
  decide +kernel

theorem interval643_659_660 : checkRange 643 659 660 = true := by
  decide +kernel

theorem interval647_648_658 : checkRange 647 648 658 = true := by
  decide +kernel

theorem interval653_673_676 : checkRange 653 673 676 = true := by
  decide +kernel

theorem interval659_739_834 : checkRange 659 739 834 = true := by
  decide +kernel

theorem interval661_677_682 : checkRange 661 677 682 = true := by
  decide +kernel

theorem interval661_709_738 : checkRange 661 709 738 = true := by
  decide +kernel

end PrizeFormalizations.Erdos470.FiveCertificate
