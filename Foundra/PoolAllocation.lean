import LeanSVM.Math
import LeanSVM.Verify.Specs

set_option warningAsError true

open LeanSVM LeanSVM.Verify

namespace Foundra.PoolAllocation

@[inline] def quote (pot winningStake start stop : UInt64) : SolanaM UInt64 := do
  SolanaM.require (winningStake > 0 && start <= stop && stop <= winningStake) Err.invalidArgument
  let before ← Math.mulDiv64 pot start winningStake
  let after ← Math.mulDiv64 pot stop winningStake
  checkedSub64 after before Err.arithmeticOverflow

end Foundra.PoolAllocation
