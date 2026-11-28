import Prize.Erdos470.FiveEnumeration

/-! # Kernel checks for second-prime intervals, part 2 of 12 -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem interval631_643_646 : checkRange 631 643 646 = true := by
  decide +kernel

theorem interval631_683_690 : checkRange 631 683 690 = true := by
  decide +kernel

theorem interval643_673_676 : checkRange 643 673 676 = true := by
  decide +kernel

theorem interval653_709_732 : checkRange 653 709 732 = true := by
  decide +kernel

theorem interval659_709_738 : checkRange 659 709 738 = true := by
  decide +kernel

theorem interval673_674_682 : checkRange 673 674 682 = true := by
  decide +kernel

theorem interval751_752_834 : checkRange 751 752 834 = true := by
  decide +kernel

end PrizeFormalizations.Erdos470.FiveCertificate
