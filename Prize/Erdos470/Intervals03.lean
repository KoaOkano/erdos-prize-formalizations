import Prize.Erdos470.FiveEnumeration

/-! # Kernel checks for second-prime intervals, part 4 of 12 -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem interval631_647_652 : checkRange 631 647 652 = true := by
  decide +kernel

theorem interval647_677_682 : checkRange 647 677 682 = true := by
  decide +kernel

theorem interval653_661_672 : checkRange 653 661 672 = true := by
  decide +kernel

theorem interval653_683_690 : checkRange 653 683 690 = true := by
  decide +kernel

theorem interval653_691_708 : checkRange 653 691 708 = true := by
  decide +kernel

theorem interval659_691_708 : checkRange 659 691 708 = true := by
  decide +kernel

theorem interval727_728_834 : checkRange 727 728 834 = true := by
  decide +kernel

theorem interval761_762_834 : checkRange 761 762 834 = true := by
  decide +kernel

theorem interval773_774_834 : checkRange 773 774 834 = true := by
  decide +kernel

end PrizeFormalizations.Erdos470.FiveCertificate
