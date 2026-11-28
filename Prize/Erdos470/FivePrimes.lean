import Prize.Erdos470.FiveRanges
import Prize.Erdos470.Intervals00
import Prize.Erdos470.Intervals01
import Prize.Erdos470.Intervals02
import Prize.Erdos470.Intervals03
import Prize.Erdos470.Intervals04
import Prize.Erdos470.Intervals05
import Prize.Erdos470.Intervals06
import Prize.Erdos470.Intervals07
import Prize.Erdos470.Intervals08
import Prize.Erdos470.Intervals09
import Prize.Erdos470.Intervals10
import Prize.Erdos470.Intervals11

/-! # The excess-630 equation requires at least six prime factors -/

namespace PrizeFormalizations.Erdos470.FiveCertificate

set_option maxHeartbeats 1500000 in
private theorem allIntervals : ranges.all rowChecked = true := by
  simp [ranges,rowChecked,
    interval631_632_642,interval631_643_646,interval631_647_652,interval631_653_658,
    interval631_659_660,interval631_661_672,interval631_673_676,interval631_677_682,
    interval631_683_690,interval631_691_700,interval631_701_718,interval631_719_738,
    interval631_739_834,interval641_642_646,interval641_647_652,interval641_653_658,
    interval641_659_660,interval641_661_672,interval641_673_676,interval641_677_682,
    interval641_683_690,interval641_691_700,interval641_701_718,interval641_719_742,
    interval641_743_834,interval643_644_652,interval643_653_658,interval643_659_660,
    interval643_661_672,interval643_673_676,interval643_677_682,interval643_683_690,
    interval643_691_700,interval643_701_718,interval643_719_742,interval643_743_834,
    interval647_648_658,interval647_659_660,interval647_661_672,interval647_673_676,
    interval647_677_682,interval647_683_690,interval647_691_708,interval647_709_732,
    interval647_733_834,interval653_654_660,interval653_661_672,interval653_673_676,
    interval653_677_682,interval653_683_690,interval653_691_708,interval653_709_732,
    interval653_733_834,interval659_660_672,interval659_673_676,interval659_677_682,
    interval659_683_690,interval659_691_708,interval659_709_738,interval659_739_834,
    interval661_662_676,interval661_677_682,interval661_683_690,interval661_691_708,
    interval661_709_738,interval661_739_834,interval673_674_682,interval673_683_700,
    interval673_701_726,interval673_727_834,interval677_678_700,interval677_701_732,
    interval677_733_834,interval683_684_718,interval683_719_834,interval691_692_738,
    interval691_739_834,interval701_702_834,interval709_710_834,interval719_720_834,
    interval727_728_834,interval733_734_834,interval739_740_834,interval743_744_834,
    interval751_752_834,interval757_758_834,interval761_762_834,interval769_770_834,
    interval773_774_834]

/-- Every multiplier in the excess-630 construction has at least six distinct
prime factors. The exponents and the size of the multiplier are unrestricted. -/
theorem atLeastSix {t : ℕ} (rough : ∀ p ∈ t.primeFactors, 630 < p)
    (eqn : 32656 * ArithmeticFunction.sigma 1 t = 32865*t+105) :
    6 ≤ t.primeFactors.card :=
  supportBoundOfChecks ranges smallestCovered rangesCovered allIntervals rough eqn

end PrizeFormalizations.Erdos470.FiveCertificate

/-- info: 'PrizeFormalizations.Erdos470.FiveCertificate.atLeastSix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos470.FiveCertificate.atLeastSix
