import BtcLean.Impl.ISA.X86.VerifyUnlockSigRetained

/-!
  # Recovering EvalChecksig after the signature push

  The same epilogue serves both physical representations. It must
  recover the signature and key vectors and both interpreter result
  addresses, as well as return the encoded CScript.

  Checked claims:
  * The checked link returns to EvalChecksig +539.
  * All six restored registers have the values supplied by the caller.
  * The result still names the independently encoded signature.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

variable {last : State}

/-- The checked epilogue returns the encoded script and recovers
the enclosing helper's inputs for the remaining base-version logic. -/
structure SignatureReturned (signature : List UInt8) (array data : Word)
    (t done last : State) : Prop where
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
  /-- The saved base-version argument and disabled flags are both zero. -/
  mode : last.regs 3 = 0 ∧ last.regs 13 = 0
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked RET recovers the original signature and key arguments
on the same execution as the payload writes. -/
theorem AtPayloadEnd.finish {buf : Word}
    (endAt : AtPayloadEnd signature buf back done)
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (after : BodyReads y.mem done.mem)
    (code : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript done.mem) :
    ∃ last, SignatureReturned signature array buf t done last := by
  have called := h.marker.start.start
  obtain ⟨last, run, pc, mem, tls, top, result, direction, regs⟩ :=
    (h.saved.after after).close code called.exec endAt.pc endAt.frame.1 endAt.object
      endAt.frame.2 endAt.direction
  obtain ⟨sig, pub, flags, err, output, base⟩ := called.path.regs
  refine ⟨last, run, pc, mem, ?_, ⟨top, tls, direction⟩, ⟨(regs 3 (by decide)).trans base,
    (regs 13 (by decide)).trans flags⟩, ⟨(regs 5 (by decide)).trans (sig.trans
    called.start.vectors.1), (regs 12 (by decide)).trans (pub.trans called.start.vectors.2)⟩,
    ⟨(regs 14 (by decide)).trans err, (regs 15 (by decide)).trans output⟩, ⟨result, ?_⟩, ?_⟩
  · rw [mem]
    exact h.reads after
  · rw [mem, result]
    exact endAt.storage
  rw [mem]
  exact endAt.bytes

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
