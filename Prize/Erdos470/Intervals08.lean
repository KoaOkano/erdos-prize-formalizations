import Prize.Erdos470.FiveEnumeration

/-! # Kernel checks for second-prime intervals, part 9 of 12 -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem interval641_661_672 : checkRange 641 661 672 = true := by
  decide +kernel

theorem interval641_683_690 : checkRange 641 683 690 = true := by
  decide +kernel

theorem interval643_653_658 : checkRange 643 653 658 = true := by
  decide +kernel

theorem interval643_691_700 : checkRange 643 691 700 = true := by
  decide +kernel

theorem interval643_701_718 : checkRange 643 701 718 = true := by
  decide +kernel

theorem interval643_719_742 : checkRange 643 719 742 = true := by
  decide +kernel

theorem interval647_733_834 : checkRange 647 733 834 = true := by
  decide +kernel

end PrizeFormalizations.Erdos470.FiveCertificate
