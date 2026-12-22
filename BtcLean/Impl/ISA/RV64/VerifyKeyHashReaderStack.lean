import BtcLean.Impl.ISA.RV64.VerifyKeyHashNext

/-!
  # Calling the linked RV64 reader with an occupied stack

  Reuse the registered script object. The reader may update
  its own vector and the cursor. All occupied stack items must
  survive even when the next token has no data.

  Checked claims:
  * The linked call passes the three live references and original script end.
  * The reader frame protects every occupied stack item.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)

open Core.StackItems (Items)
variable {items : Items} {position count : Nat} {cursor : Word}
  {op : UInt8} {tail : List UInt8}

variable {ctx : LoopFrame}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked reader reuses the original buffer. Every occupied
stack slot and the header array survive its writes. -/
theorem Active.stackAfterRead {heap : Memory}
    (state : Active hash items array position count cursor s ctx)
    (keep : Kept (protect ctx.reserved items array 4) (child sp) s.mem heap) :
    Store permissions ctx.reserved heap (sp + 56) items array 4 (reader 20) 20 := by
  have stack := state.store
  refine ⟨stack.pos, stack.fits, keep.header (protectSpan (ctx.span (by decide)))
    (away (by decide)) (away (by decide)) stack.header, stack.afterReads ?_, stack.reader⟩
  exact fun _ _ span gap => keep.external span (gap _ _ (ctx.span (by decide)))
    (gap _ _ (ctx.span (by decide)))

/-- The loop calls the linked reader with the original script
end and all three addresses installed by the prologue. -/
theorem Active.call (state : Active hash items array position count cursor s ctx)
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
