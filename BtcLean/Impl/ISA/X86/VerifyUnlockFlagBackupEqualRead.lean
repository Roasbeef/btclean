import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupCommitmentPath
import BtcLean.Impl.ISA.X86.VerifyUnlockEqualRead

/-!
  # Reading OP_EQUALVERIFY with the saved region protected

  The previous push left a 20-byte buffer attached to the
  reader. The linked one-byte read clears its current length
  without replacing it or requesting another allocation.

  Checked claims:
  * The comparison read returns opcode 136 at +533.
  * The position increment and read preserve the original caller fields.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.EvalImages

variable {items : Items} {checked next : State} {hash : List UInt8}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked reader reuses the live buffer for OP_EQUALVERIFY
and keeps the backup and CHECKSIG inputs intact. -/
theorem readEqual (h : EqualLoop hash (Core.SequencePool.headers 4) items checked next)
    (size : hash.length = 20) :
    ∃ entry, EqualRead (Core.SequencePool.headers 4) items next entry ∧
      LiteralKeeps checked.mem entry.mem := by
  obtain ⟨_, start, via, args⟩ := h.invoke size
  obtain ⟨_, rd, r, env⟩ := h.path.frame.source.inputs (off := 23) (n := 2) size
    (by decide) (by decide)
  let rs := fun i => if i = 6 then registers 6 else r i
  have inputs : Eval.Payload.Inputs permissions live next.mem rs coreAMD64EvalScriptBase sp low
      0x6000 (registers 9) 0xc0ffee (data + 23) 2 :=
    ⟨env.reserved, env.copy, env.script, env.readable, env.reader, env.release⟩
  have parse : Script.Token.read 136 [172] = some (⟨136, []⟩, [172]) := by decide +kernel
  have space : StackCopy.DataAllocation (readLive items) permissions (reader 20) 20 :=
    StackItems.extendFresh h.space (separate (by decide) (by decide) (by decide))
  obtain ⟨dest, entry, ⟨before, route, dec, step⟩, pc, tls, regs, keep, ok, opcode, iter, _,
      vec⟩ :=
    Eval.Payload.Sequence.readToken (response := respond) (r := rs) args via
      (inputs.extend (more := readLive items) fun _ h => .inl (.inl (.inl h))) rd h.rest
      (readable (by decide))
      (writable (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) (by decide) space
      (by rw [Core.Output.payload, Scan.read, parse]; simp) h.path.regs parse
  rw [ite_eq_left (by decide)] at route
  obtain ⟨rfl, trace⟩ := route
  refine ⟨entry, ⟨⟨before, entry, via.trans trace, dec, step, rfl⟩, pc, tls, regs,
    fun _ _ span => keep _ _ (span.mono fun _ x => .inl x), ok, opcode, iter, vec⟩,
    (LiteralKeeps.advance h.path.mem).trans (LiteralKeeps.reader ?_)⟩
  exact fun _ _ span child => keep _ _ (span.mono (readLive.protect items))
    (child.storeField 16 120 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
