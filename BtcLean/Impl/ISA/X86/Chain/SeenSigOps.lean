import BtcLean.Impl.ISA.X86.Chain.NarrowRun
import BtcLean.Impl.ISA.X86.Chain.SigOps

/-!
  # Counting signature operations in a script that the program can write

  Checked claims:
  * `leads_countSeen`: `CScript::GetSigOpCount` counts correctly for every
    script outside its own stack.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (SeenAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (zx)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {bytes : List UInt8} {accurate : Bool}

/-- `CScript::GetSigOpCount` on a script outside the stack of the function. -/
theorem leads_countSeen (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 168#64, 168)) (top : Shown (reads p) 8 (r 4, 8))
    (script : SeenAt (user p) (r 4 - 168#64, 168) (r 7) bytes m)
    (flag : (r 6).setWidth 8 = if accurate then 1 else 0) :
    Leads p lib ⟨coreAMD64SigOpCountBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64SigOpCountBase, r, f, m, fs⟩ [(r 4 - 168#64, 168)] fun q _ =>
        q 0 = zx (word (sigOpCount accurate bytes))) :=
  leads_seen host code stack fun _ _ host code stack wider same =>
    leads_sigOpCount host code link df stack (wider top) (same script) flag

end BtcLean.Impl.ISA.X86.Chain
