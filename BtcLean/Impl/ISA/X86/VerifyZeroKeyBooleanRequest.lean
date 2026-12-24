import BtcLean.Impl.ISA.X86.VerifyZeroKeyBoolean
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanRequest

/-!
  # The selected Boolean allocation

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * Only equality requests the one-byte allocation after the two operand deletes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- Checking the selected header and free slot gives the one-byte
request on a match and the direct empty arm on a mismatch. -/
theorem Selected.requestZeroKey [supplied : Core.CallerMemory (BitVec 64)]
    (h : Selected yes array u w)
    (site : AtZeroKeyEqualVerify hash signature array fresh call result v)
    (prior : ZeroKeyOperands hash signature array fresh v out u)
    (size : hash.length = 20) : ∃ req, BooleanRequest yes array w req := by
  obtain ⟨_, _, _, _, _, handler⟩ := site.1
  obtain ⟨source, image, _⟩ := handler.loaded size prior.reads
  rw [← h.mem] at source image
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have read : UserSpan permissions.readable (w.regs 14) 24 := by
    rw [h.source]
    cases yes <;> exact readable (by decide)
  have write : UserSpan permissions.writable (w.regs 3) 24 := by
    rw [h.next]
    exact prior.stack.storage.2.2.2.1.field 48 24 (by decide)
  have link : UserSpan permissions.writable (w.regs 4 - 8) 8 := by
    rw [h.regs.1]
    exact writable (by decide) (by decide)
  obtain ⟨_, req, path, edge⟩ := Eval.Equal.requestSlot yes image h.pc ex h.length read write link
  rw [h.next] at edge
  refine ⟨req, path, edge, Eval.preserve path image ex, ?_⟩
  rintro rfl
  obtain ⟨_, _, _, _, _, _, _, _, top, _, mem⟩ := edge
  rw [h.regs.1] at top mem
  have exec : UserSpan permissions.executable coreAMD64OperatorNewBase coreAMD64OperatorNew.size :=
    executable (by decide) (by decide +kernel)
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide))
  have loaded := source.loaded (code := coreAMD64OperatorNew)
    (Segment.mappedWith (i := imageIndex coreAMD64OperatorNewBase) ok rfl) exec
    (held (by decide +kernel)) (by decide)
  refine ⟨Eval.preserve path loaded exec, exec, libraryEntry top (path.direction.trans h.direction)
    ?_ (by decide)⟩
  rw [mem]
  exact Btcd.RiscV.readLE_store64 _ _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
