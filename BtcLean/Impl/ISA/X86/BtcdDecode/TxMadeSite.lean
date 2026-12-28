import BtcLean.Impl.ISA.RV64.Decode.ArenaMade
import BtcLean.Impl.ISA.X86.BtcdDecode.TxSite

/-!
  # The objects of the transaction reader of btcd on x86-64

  When the function returns, the chunks of the script buffer are new for its
  caller or were in the ranges that the caller gave.

  Checked claims: `TxSite.made` states this.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Go (Activation Given Now)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaMade ArenaOwn)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {pool r : Nat → Word} {start m₀ heap : Memory}
  {ws old w l new W : List (Word × Nat)} {cost depth k : Nat} {a : Word} {t : Arena}

/-- The script buffer at the end of the function. -/
theorem TxSite.made (site : TxSite G S pool r start ws old)
    (own : ArenaOwn G.base S ⟨r 4, ws, cost, m₀⟩ (r 4 + 18446744073709551120#64)
      (txFrame r :: txRanges r) W heap a t)
    (now : Now G.base S ⟨r 4, ws, cost, m₀⟩ (r 4 + 18446744073709551120#64) depth w l new k heap) :
    ArenaMade G.base m₀ heap a old W t := by
  refine own.made now (fun x low high => ⟨_, .head _, ?_⟩) site.writes
  dsimp only at high
  unfold Hits txFrame
  dsimp only
  bv_omega

end BtcLean.Impl.ISA.X86.BtcdDecode
