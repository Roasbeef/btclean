import BtcLean.Consensus.BlockSubsidy
import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # Core's GetBlockSubsidy on x86-64

  The function divides the height by the halving interval of the parameters.
  It shifts 50 coins by the number of halvings and gives zero from 64
  halvings on.

  Checked claims:
  * `leads_blockSubsidy`: the function returns `Consensus.blockSubsidy` for
    every height below 2^31 and every positive interval below 2^31. It writes
    only to its own stack frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {interval height : Nat}

private theorem shifted_coin (n : Nat) (lt : n < 64) :
    (5000000000#64).sshiftRight (n % 64) = BitVec.ofNat 64 ((50 * Consensus.coin) >>> n) := by
  revert n
  decide

set_option maxRecDepth 65536 in
/-- GetBlockSubsidy returns the subsidy of the rule. RDI is the height and RSI
points to the parameters. The halving interval is 32 bytes behind RSI. -/
theorem leads_blockSubsidy (host : Host p lib fs) (code : Linked p CoreHeaderAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24))
    (top : Shown (reads p) 8 (r 4, 8))
    (gap : Apart (r 4 - 24#64, 24) (r 6 + 32#64, 4))
    (params : Shown (reads p) 4 (r 6 + 32#64, 4))
    (field : readLE m (r 6 + 32#64) 4 = BitVec.ofNat 64 interval) (pos : 0 < interval)
    (small : interval < 2 ^ 31) (arg : r 7 = BitVec.ofNat 64 height) (low : height < 2 ^ 31) :
    Leads p lib ⟨coreAMD64GetBlockSubsidyBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64GetBlockSubsidyBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        q 0 = BitVec.ofNat 64 (Consensus.blockSubsidy interval height)) := by
  obtain ⟨guard, guardFixed, keep, _⟩ := host
  have code := code .getBlockSubsidy
  have less : height / interval < 2 ^ 31 := lt_of_le_of_lt (Nat.div_le_self _ _) low
  have fits := divisor_small (a := height) small pos
  x_run code
  all_goals simp only [narrow_ofNat]
  on_goal 2 => exact fits.2
  on_goal 2 => exact fits.1
  rw [sdiv_small low small pos, toInt_small32 less]
  refine leads_branch (fun h => ?_) fun h => ?_
  · x_run code
    x_run code
    x_return
    rw [Consensus.blockSubsidy, ite_eq_left (by omega)]
  · x_run code
    x_run code
    x_return
    have few : height / interval < 64 := by omega
    rw [wide_small (by omega), toNat_small (by omega), shifted_coin _ few, Consensus.blockSubsidy,
      ite_eq_right (by omega)]

end BtcLean.Impl.ISA.X86.Chain
