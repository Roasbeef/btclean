import BtcLean.Impl.ISA.X86.VerifyZeroKeySigInvoke
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupSigRead

/-!
  # Reading the last opcode with an empty key

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The selected read sees the final opcode and preserves both caller frames.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

open Core.StackItems (Items)

set_option maxRecDepth 65536

variable {n : Nat}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)

variable {hash : List UInt8} {entry next : State} {items : Items}

open VerifyWitness (low)
variable {checked : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked reader reuses the live buffer for OP_CHECKSIG
and keeps the backup and CHECKSIG inputs intact. -/
theorem readZeroKeyCheckSig (h : ZeroKeySigLoop hash (Core.SequencePool.headers 4) items checked
    next)
    (size : hash.length = 20) :
    ∃ entry, SigRead (Core.SequencePool.headers 4) items next entry ∧
      LiteralKeeps checked.mem entry.mem := by
  obtain ⟨_, start, via, args⟩ := h.invoke size
  obtain ⟨_, rd, r, env⟩ := h.source.inputs (off := 24) (n := 1) size
    (by decide) (by decide)
  let rs := fun i => if i = 6 then registers 6 else r i
  have inputs : Eval.Payload.Inputs permissions live next.mem rs coreAMD64EvalScriptBase sp low
      0x6000 (registers 9) 0xc0ffee (data + 24) 1 :=
    ⟨env.reserved, env.copy, env.script, env.readable, env.reader, env.release⟩
  have parse : Script.Token.read 172 [] = some (⟨172, []⟩, []) := by decide +kernel
  have space : StackCopy.DataAllocation (readLive items) permissions (reader 20) 20 :=
    StackItems.extendFresh h.space (separate (by decide) (by decide) (by decide))
  obtain ⟨dest, entry, ⟨before, route, dec, step⟩, pc, tls, regs, keep, ok, opcode, iter, _,
      vec⟩ :=
    Eval.Payload.Sequence.readToken (response := respond) (r := rs) args via
      (inputs.extend (more := readLive items) fun _ h => .inl (.inl (.inl h))) rd h.rest
      (readable (by decide))
      (writable (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) (by decide) space
      (by rw [Core.Output.payload, Scan.read, parse]; simp) h.regs parse
  rw [ite_eq_left (by decide)] at route
  obtain ⟨rfl, trace⟩ := route
  refine ⟨entry, ⟨⟨before, entry, via.trans trace, dec, step, rfl⟩, pc, tls, regs,
    fun _ _ span => keep _ _ (span.mono fun _ x => .inl x), ok, opcode, iter, vec⟩,
    (LiteralKeeps.advance h.mem).trans (LiteralKeeps.reader ?_)⟩
  exact fun _ _ span child => keep _ _ (span.mono (readLive.protect items))
    (child.storeField 16 120 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
