import BtcLean.Impl.ISA.X86.VerifySavedPairInline
import BtcLean.Impl.ISA.X86.VerifyUnlockSigReturned

/-!
  # The builder's linked return restores the real flag word

  The incoming EvalChecksig register R9 supplied R13 before
  insertion. Both the direct and grown results must return
  that exact saved word, along with both vector pointers.

  Checked claims:
  * The builder preserves the guard, checker, link and actual saves.
  * The checked return to +539 restores the supplied policy.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer Earlier)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned : State}

open Eval.Signature
open Eval.InlineInsert
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

variable {stub back done last after : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The prologue and every header route compose with the later
payload writes, preserving reads outside all three regions. -/
theorem SignatureHeader.reads
    (h : SignatureHeader hash signature key array ptr address s t z out y)
    (after : BodyReads y.mem m) : BuilderReads t.mem m := by
  intro a k stack script data
  have scratch : DisjointRead (insertSP - 8) 80 a k :=
    fun i hi => le_trans (by decide) (stack i hi)
  have moves : DisjointRead (insertSP - 8) 64 a k :=
    fun i hi => le_trans (by decide) (stack i hi)
  rw [after _ _ scratch script data, h.ready.frame _ _ scratch script,
    h.marker.returned.frame _ _ moves script]
  exact h.marker.start.called.kept (stack.storeField 72 72 (by decide))
    (stack.storeField 64 8 (by decide))

/-- EvalChecksig retains its original saves, guard, version, checker
pointer and interpreter link. The output byte remains initialized. -/
theorem BuildInput.retained
    (start : BuildInput hash signature key array ptr address s t)
    (keep : BuilderReads t.mem m) :
    HelperSaved m s.regs ∧ readLE m (helperSP + 120) 8 = readLE m (0x6000 + 40) 8 ∧
      (readLE m helperSP 8 = 0x4800 ∧ readLE m (helperSP + 44) 4 = 0) ∧
      readLE m (sp - 40) 8 = coreAMD64EvalScriptBase + 13704 ∧
      readLE m (sp + 178) 1 = 1 := by
  unfold BuilderReads at keep
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [HelperSaved, keep]
  exact ⟨start.saved, start.canary, start.mode, start.links.2, start.initial⟩

/-- The checked epilogue returns the encoded script and recovers
the enclosing helper's inputs for the remaining base-version logic. -/
structure SignatureReturned (signature : List UInt8) (array data : Word)
    (s t done last : State) : Prop where
  /-- The linked builder executed its own checked RET. -/
  run : Returns permissions done (· = last)
  /-- The return address follows the actual CALL. -/
  pc : last.pc = coreAMD64EvalCheckSigBase + 539
  /-- The epilogue preserved all memory. -/
  mem : last.mem = done.mem
  /-- The whole builder preserved all reads outside its designated writes. -/
  reads : BuilderReads t.mem last.mem
  /-- The helper stack, guard base and forward direction have been restored. -/
  frame : last.regs 4 = helperSP ∧ last.fsBase = 0x6000 ∧ last.directionFlag = false
  /-- The base version is zero and R13 recovers the original R9 word. -/
  mode : last.regs 3 = 0 ∧ last.regs 13 = s.regs 9
  /-- The first two stack slots are the signature and public key. -/
  vectors : last.regs 5 = array ∧ last.regs 12 = array + 24
  /-- The script status and Boolean output addresses have been restored. -/
  outputs : last.regs 14 = registers 9 ∧ last.regs 15 = sp + 178
  /-- RAX points at the script with the actual count and data address. -/
  storage : last.regs 0 = pushObject ∧
    Core.Storage last.mem (last.regs 0) data (Script.pushEncoding signature).length
  /-- The stored bytes include the entire signature and hash type. -/
  bytes : Core.ScriptRange last.mem data (data + word (Script.pushEncoding signature).length)
    (Script.pushEncoding signature)

/-- The linked RET recovers the original signature and key arguments
on the same execution as the payload writes. -/
theorem finishBuilder {buf : Word}
    (endAt : AtPayloadEnd signature buf back done)
    (h : SignatureHeader hash signature key array ptr address s t z out y)
    (after : BodyReads y.mem done.mem)
    (code : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript done.mem) :
    ∃ last, SignatureReturned signature array buf s t done last := by
  have called := h.marker.start.start
  obtain ⟨last, run, pc, mem, tls, top, result, direction, regs⟩ :=
    (h.saved.after after).close code called.exec endAt.pc endAt.frame.1 endAt.object
      endAt.frame.2 endAt.direction
  obtain ⟨sig, pub, flags, err, output, base⟩ := called.path.regs
  refine ⟨last, run, pc, mem, ?_, ⟨top, tls, direction⟩, ⟨(regs 3 (by decide)).trans base,
    (regs 13 (by decide)).trans flags⟩, ⟨(regs 5 (by decide)).trans (sig.trans
    called.vectors.1), (regs 12 (by decide)).trans (pub.trans called.vectors.2)⟩,
    ⟨(regs 14 (by decide)).trans err, (regs 15 (by decide)).trans output⟩, ⟨result, ?_⟩, ?_⟩
  · rw [mem]
    exact h.reads after
  · rw [mem, result]
    exact endAt.storage
  rw [mem]
  exact endAt.bytes

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
