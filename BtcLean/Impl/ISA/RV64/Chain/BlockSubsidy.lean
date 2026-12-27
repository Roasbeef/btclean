import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Consensus.BlockSubsidy

/-!
  # Core's GetBlockSubsidy on RV64

  The function divides the height by the halving interval of the parameters.
  It shifts 50 coins by the number of halvings and gives zero from 64
  halvings on.

  Checked claims:
  * `leads_blockSubsidy`: the function returns `Consensus.blockSubsidy` for
    every height below 2^31 and every positive interval below 2^31. It writes
    only to its own stack frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {interval height : Nat}

private theorem shifted (n : Nat) (lt : n < 64) :
    (5000000000#64).sshiftRight ((BitVec.ofNat 64 n) &&& 63#64).toNat =
      BitVec.ofNat 64 ((50 * Consensus.coin) >>> n) := by
  revert n
  decide

set_option maxRecDepth 65536 in
/-- GetBlockSubsidy returns the subsidy of the rule. A0 is the height and A1
points to the parameters. The halving interval is 32 bytes behind A1. -/
theorem leads_blockSubsidy (host : Host p lib cell m) (code : Linked p CoreHeaderRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32))
    (params : Shown p.readable 4 (r 11 + 32#64, 4))
    (field : readLE m (r 11 + 32#64) 4 = BitVec.ofNat 64 interval) (pos : 0 < interval)
    (small : interval < 2 ^ 31) (arg : r 10 = BitVec.ofNat 64 height) (low : height < 2 ^ 31) :
    Leads p lib ⟨coreRV64GetBlockSubsidyBase, r, m⟩
      (Returned ⟨coreRV64GetBlockSubsidyBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        q 10 = BitVec.ofNat 64 (Consensus.blockSubsidy interval height)) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  have code := code .getBlockSubsidy
  have less : height / interval < 2 ^ 31 := lt_of_le_of_lt (Nat.div_le_self _ _) low
  rv_run code
  rw [arg, narrow_ofNat, narrow_ofNat, quotient_small low small pos, signed_small less,
    toInt_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · rv_run code
    rv_run code
    rv_return
    rw [Consensus.blockSubsidy, ite_eq_left (by omega)]
  · rv_run code
    rv_run code
    rv_return
    rw [Consensus.blockSubsidy, ite_eq_right (by omega), shifted _ (by omega)]

end BtcLean.Impl.ISA.RV64.Chain
