import Prize.Erdos470.FiveEnumeration

/-! # Kernel checks for second-prime intervals, part 7 of 12 -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem interval631_653_658 : checkRange 631 653 658 = true := by
  decide +kernel

theorem interval631_691_700 : checkRange 631 691 700 = true := by
  decide +kernel

theorem interval631_701_718 : checkRange 631 701 718 = true := by
  decide +kernel

theorem interval643_661_672 : checkRange 643 661 672 = true := by
  decide +kernel

theorem interval643_677_682 : checkRange 643 677 682 = true := by
  decide +kernel

theorem interval683_719_834 : checkRange 683 719 834 = true := by
  decide +kernel

theorem interval719_720_834 : checkRange 719 720 834 = true := by
  decide +kernel

theorem interval757_758_834 : checkRange 757 758 834 = true := by
  decide +kernel

end PrizeFormalizations.Erdos470.FiveCertificate
