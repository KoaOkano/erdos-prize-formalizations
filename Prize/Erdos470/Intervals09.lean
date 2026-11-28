import Prize.Erdos470.FiveEnumeration

/-! # Kernel checks for second-prime intervals, part 10 of 12 -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem interval631_659_660 : checkRange 631 659 660 = true := by
  decide +kernel

theorem interval641_691_700 : checkRange 641 691 700 = true := by
  decide +kernel

theorem interval643_683_690 : checkRange 643 683 690 = true := by
  decide +kernel

theorem interval647_659_660 : checkRange 647 659 660 = true := by
  decide +kernel

theorem interval647_691_708 : checkRange 647 691 708 = true := by
  decide +kernel

theorem interval653_733_834 : checkRange 653 733 834 = true := by
  decide +kernel

theorem interval701_702_834 : checkRange 701 702 834 = true := by
  decide +kernel

end PrizeFormalizations.Erdos470.FiveCertificate
