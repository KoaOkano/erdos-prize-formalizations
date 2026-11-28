import Prize.Erdos470.FiveEnumeration

/-! # Kernel checks for second-prime intervals, part 3 of 12 -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem interval631_739_834 : checkRange 631 739 834 = true := by
  decide +kernel

theorem interval641_642_646 : checkRange 641 642 646 = true := by
  decide +kernel

theorem interval641_701_718 : checkRange 641 701 718 = true := by
  decide +kernel

theorem interval641_719_742 : checkRange 641 719 742 = true := by
  decide +kernel

theorem interval661_662_676 : checkRange 661 662 676 = true := by
  decide +kernel

theorem interval677_733_834 : checkRange 677 733 834 = true := by
  decide +kernel

theorem interval733_734_834 : checkRange 733 734 834 = true := by
  decide +kernel

theorem interval743_744_834 : checkRange 743 744 834 = true := by
  decide +kernel

theorem interval769_770_834 : checkRange 769 770 834 = true := by
  decide +kernel

end PrizeFormalizations.Erdos470.FiveCertificate
