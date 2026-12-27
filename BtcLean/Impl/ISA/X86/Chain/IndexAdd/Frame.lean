import BtcLean.Impl.ISA.BlockImages.CoreDataAMD64
import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.BlockImages.CoreIndexAMD64
import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.X86.Chain.Constant
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The stack frame of `AddToBlockIndex` in Core on x86-64

  Checked claims:
  * `IndexFrame.copied`: the frame survives a step that keeps its bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (fixed_copy)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The memory of the frame. The function was entered with the registers `r` and the
memory `m`. -/
structure IndexFrame (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) :
    Prop where
  /-- The code of the function. -/
  code : Linked p CoreIndexAMD64.image heap
  /-- The code for headers. -/
  header : Linked p CoreHeaderAMD64.image heap
  /-- The code for numbers of 256 bits. -/
  uint : Linked p CoreUintAMD64.image heap
  /-- The constant for the complement of a target. -/
  ones : Constant p coreAMD64OnesBase coreAMD64Ones heap
  /-- The constant for the successor of a number. -/
  one : Constant p coreAMD64OneBase coreAMD64One heap
  /-- The return address. -/
  link : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The caller's R15. -/
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  /-- The caller's R14. -/
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  /-- The caller's R13. -/
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  /-- The caller's R12. -/
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  /-- The caller's RBP. -/
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  /-- The caller's RBX. -/
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8

variable {p : Permissions} {lib : Library} {fs : Word} {r : Nat → Word} {m mid heap : Memory}

/-- The frame survives a step that keeps its bytes. -/
theorem IndexFrame.copied (h : IndexFrame p fs r m mid) (host : Host p lib fs)
    (same : Frozen (user p) mid heap) (frame : Copy mid heap (r 4 - 64#64) (r 4 - 64#64) 72) :
    IndexFrame p fs r m heap := by
  obtain ⟨code, header, uint, ones, one, link, s15, s14, s13, s12, s5, s3, sg⟩ := h
  have guard := fixed_copy (p := user p) same host.guardFixed
  have code := code.frozen same
  have header := header.frozen same
  have uint := uint.frozen same
  have ones := ones.frozen same
  have one := one.frozen same
  constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Chain
