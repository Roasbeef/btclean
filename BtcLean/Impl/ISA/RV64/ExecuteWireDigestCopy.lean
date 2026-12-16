import BtcLean.Impl.ISA.RV64.ExecuteWireDigestStart

/-!
  # The RV64 digest transfers use their installed code

  Checked claims:
  * The driver sites and final signing site satisfy the same exact 32-byte transfer.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.Tokenizer

variable {s : State} {src dst : Word}

/-- At either driver site, the reached pointer and measured limit
determine a four-group transfer into the actual destination. -/
theorem driverCopy
    (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw s.mem)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (safe : DisjointRead dst 32 btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (offset : Nat) (which : offset = 202 ∨ offset = 284)
    (read : Span p.readable src 32) (write : Span p.writable dst 32)
    (gap : DisjointRead dst 32 src 32)
    (pc : s.pc = btcdRV64DoubleHashRawBase + word offset) (stop : s.regs 6 = src + word 32)
    (ptr : s.regs 8 = src) (dest : s.regs 7 = dst) :
    CheckedArrives p s (fun t => t.pc = btcdRV64DoubleHashRawBase + word offset + 72 ∧
      t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧ Prefix s.mem t.mem src dst 32 32) := by
  obtain ⟨image, access, apart⟩ := digestSite mapped ex safe offset which
  have loops : DigestMoves (btcdRV64DoubleHashRawBase + word offset) driverBytes 8 7 :=
    ⟨driverEight, driverNext⟩
  exact loops.run image access apart read write gap pc stop ptr dest

/-- The signing caller invokes its own measured copy loop with x7
as the source and the reloaded x10 result slice as destination. -/
theorem signerCopy
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash s.mem)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (safe : DisjointRead dst 32 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (read : Span p.readable src 32) (write : Span p.writable dst 32)
    (gap : DisjointRead dst 32 src 32)
    (pc : s.pc = btcdRV64CalcSignatureHashBase + 512) (stop : s.regs 6 = src + word 32)
    (ptr : s.regs 7 = src) (dest : s.regs 10 = dst) :
    CheckedArrives p s (fun t => t.pc = btcdRV64CalcSignatureHashBase + 584 ∧
      t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧ Prefix s.mem t.mem src dst 32 32) := by
  obtain ⟨image, access, apart⟩ := digestLastSite mapped ex safe
  have loops : DigestMoves (btcdRV64CalcSignatureHashBase + 512) signerBytes 7 10 :=
    ⟨signerEight, signerNext⟩
  exact loops.run image access apart read write gap pc stop ptr dest

end BtcLean.Impl.ISA.RV64.Execute
