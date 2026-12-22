import BtcLean.Impl.ISA.RV64.VerifyKeyHashReaderStack
import BtcLean.Impl.ISA.RV64.VerifyVectorActive

/-!
  # Framing a reused reader

  Checked claims:
  * The linked call preserves both the header array and the nonempty payloads.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable access)

set_option maxRecDepth 65536

variable {r : Nat → Word}
open Core.SequencePool (reader)
variable {hash : List UInt8} {array : Word}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open BtcLean.Impl.ISA.SpendImages
open Eval.Payload.Sequence (protectSpan)
open Eval.Payload.Sequence (protect)
open Eval.Payload (Kept)
open Core.StackItems (Items)
variable {items : Items} {position count : Nat} {cursor : Word}
variable {ctx : LoopFrame}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked reader reuses the original buffer. Every occupied
stack slot and the header array survive its writes. -/
theorem VectorActive.stackAfterRead {heap : Memory}
    (state : VectorActive hash items array position count cursor s ctx)
    (keep : Kept (protect ctx.reserved items array 4) (child sp) s.mem heap) :
    Eval.Payload.Initial.Slots permissions ctx.reserved heap (sp + 56) items array 4 (reader
      20) 20 := by
  have stack := state.store
  refine ⟨stack.pos, stack.fits, keep.header (protectSpan (ctx.span (by decide)))
    (away (by decide)) (away (by decide)) stack.header, stack.afterReads ?_, stack.reader⟩
  exact fun _ _ span gap => keep.external span (gap _ _ (ctx.span (by decide)))
    (gap _ _ (ctx.span (by decide)))

/-- The loop calls the linked reader with the original script
end and all three addresses installed by the prologue. -/
theorem VectorActive.call (state : VectorActive hash items array position count cursor s ctx)
    (pc : s.pc = coreRV64EvalScriptBase + 372) (size : hash.length = 20) :
    CheckedArrives permissions s (Eval.ReaderCall coreRV64EvalScriptBase s.regs s.mem) := by
  obtain ⟨image, ex⟩ := state.image.interpreter size
  obtain ⟨code, fetch⟩ := Eval.executableWindow (code := Eval.body) (off := 0)
    (len := 1408) image ex rfl (by decide) (by decide) (by decide +kernel)
  obtain ⟨r, _, obj, regs⟩ := state.regs
  have top := regs.1.1
  have src := regs.1.2.2.2.2.1.trans obj
  have last := regs.2.2.2.2
  have call := Eval.callReader (base := coreRV64EvalScriptBase) (r := s.regs)
    (p := permissions) code (by rw [top]; exact readable (by decide)) (by rw [top]; decide)
    (by rw [top]; exact state.control.1) (by rw [src, last]; exact (state.image.header size).1)
    (by rw [src]; exact access (by decide)) (by rw [src]; exact access (by decide)) fetch
  rw [← pc] at call
  exact call

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
