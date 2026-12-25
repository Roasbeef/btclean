import BtcLean.Impl.ISA.RV64.EngineParseInvalid
import BtcLean.Impl.ISA.RV64.EnginePushAccess

/-!
  # Scanner access to an RV64 unlocking script that ends inside a push

  The push-only scan uses a different stack frame from the ordinary
  parser. It reads the same script bytes and the opcode number at the
  start of each linked record.

  Checked claims:
  * All scanner reads and frame writes are permitted even for an
    incomplete final push.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

variable {p : Permissions} {live : Word → Prop} {m : Memory} {g sp data cap : Word}
  {bytes : List UInt8}

/-- An incomplete token read requires the same scanner permissions
as a complete script of the same length. -/
theorem InvalidInput.pushAccess (ctx : InvalidInput p live m sp g data cap bytes)
    (image : ParserImage p live m sp g) (push : PushImage p live m sp)
    (free : StackClear live sp) : PushOnly.Access p (pushStack sp) g data bytes := by
  have code := (free _ _ image.next.2.2.1 image.next.2.2.2).2.1
  have sep := (free _ _ push.1.2.2.1 push.1.2.2.2).2.1
  have layout := ctx.access.layout
  refine ⟨⟨layout.next, layout.read.field 120 120 (by decide),
    layout.write.field 120 120 (by decide), ?_, ?_, ?_, ?_, ?_, ctx.access.guard, ?_,
    ctx.access.barrier, ?_, ctx.access.lookup, push.2⟩, push.1.2.1,
    sep.storeField 120 120 (by decide)⟩
  · exact (Spend.rvSlot (off := 120) (n := 8) layout.read layout.aligned
      (by decide) (by decide) (by decide)).1
  · rw [pushBottom]
    exact Spend.rvSlot layout.write layout.aligned (by decide) (by decide) (by decide)
  · rw [pushBottom]
    exact Spend.rvSlot layout.read layout.aligned (by decide) (by decide) (by decide)
  · rw [Scan.Clear, pushBottom]
    exact code.storeField 16 224 (by decide)
  · rw [pushBottom]
    exact ctx.access.tables.field 16 224 (by decide)
  · rw [Scan.Clear, pushBottom]
    exact ctx.access.guardFrame.storeField 16 224 (by decide)
  · rw [Scan.Clear, pushBottom]
    exact ctx.access.flag.storeField 16 224 (by decide)

end BtcLean.Impl.ISA.RV64.NewEngine
