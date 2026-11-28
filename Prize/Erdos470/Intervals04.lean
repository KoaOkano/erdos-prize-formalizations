import Prize.Erdos470.FiveEnumeration

/-! # Kernel checks for second-prime intervals, part 5 of 12 -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem interval631_673_676 : checkRange 631 673 676 = true := by
  decide +kernel

theorem interval641_647_652 : checkRange 641 647 652 = true := by
  decide +kernel

theorem interval647_683_690 : checkRange 647 683 690 = true := by
  decide +kernel

theorem interval673_727_834 : checkRange 673 727 834 = true := by
  decide +kernel

theorem interval677_678_700 : checkRange 677 678 700 = true := by
  decide +kernel

theorem interval683_684_718 : checkRange 683 684 718 = true := by
  decide +kernel

theorem interval691_739_834 : checkRange 691 739 834 = true := by
  decide +kernel

theorem interval739_740_834 : checkRange 739 740 834 = true := by
  decide +kernel

end PrizeFormalizations.Erdos470.FiveCertificate
