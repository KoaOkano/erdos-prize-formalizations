import Prize.Erdos470.FiveEnumeration

/-! # Kernel checks for second-prime intervals, part 8 of 12 -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem interval641_653_658 : checkRange 641 653 658 = true := by
  decide +kernel

theorem interval653_654_660 : checkRange 653 654 660 = true := by
  decide +kernel

theorem interval659_677_682 : checkRange 659 677 682 = true := by
  decide +kernel

theorem interval659_683_690 : checkRange 659 683 690 = true := by
  decide +kernel

theorem interval673_683_700 : checkRange 673 683 700 = true := by
  decide +kernel

theorem interval673_701_726 : checkRange 673 701 726 = true := by
  decide +kernel

theorem interval691_692_738 : checkRange 691 692 738 = true := by
  decide +kernel

end PrizeFormalizations.Erdos470.FiveCertificate
