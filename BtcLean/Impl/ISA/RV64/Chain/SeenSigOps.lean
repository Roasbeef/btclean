import BtcLean.Impl.ISA.RV64.Chain.NarrowScript
import BtcLean.Impl.ISA.RV64.Chain.SigOps

/-!
  # Counting signature operations in a script that the program can write

  Checked claims:
  * `leads_countSeen`: `CScript::GetSigOpCount` counts correctly for every
    script outside its own stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {bytes : List UInt8} {accurate : Bool}

/-- `CScript::GetSigOpCount` on a script outside the stack of the function. -/
theorem leads_countSeen (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 8 (r 2 - 240#64, 240))
    (script : SeenAt p (r 2 - 240#64, 240) (r 10) bytes m)
    (flag : r 11 = if accurate then 1 else 0) :
    Leads p lib ⟨coreRV64SigOpCountBase, r, m⟩
      (Returned ⟨coreRV64SigOpCountBase, r, m⟩ [(r 2 - 240#64, 240)] fun q _ =>
        q 10 = sx (word (sigOpCount accurate bytes))) :=
  leads_narrow host (leads_sigOpCount host.narrow (linked_narrow code) link (owned_narrow stack)
    script flag)

end BtcLean.Impl.ISA.RV64.Chain
