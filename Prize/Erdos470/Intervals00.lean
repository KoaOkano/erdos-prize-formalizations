import Prize.Erdos470.FiveEnumeration

/-! # Kernel checks for second-prime intervals, part 1 of 12 -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem interval631_632_642 : checkRange 631 632 642 = true := by
  decide +kernel

theorem interval641_677_682 : checkRange 641 677 682 = true := by
  decide +kernel

theorem interval647_709_732 : checkRange 647 709 732 = true := by
  decide +kernel

theorem interval659_660_672 : checkRange 659 660 672 = true := by
  decide +kernel

theorem interval661_739_834 : checkRange 661 739 834 = true := by
  decide +kernel

theorem interval709_710_834 : checkRange 709 710 834 = true := by
  decide +kernel

end PrizeFormalizations.Erdos470.FiveCertificate
