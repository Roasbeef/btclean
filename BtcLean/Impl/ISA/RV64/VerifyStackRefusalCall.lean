import BtcLean.Impl.ISA.RV64.VerifyStackReply
import BtcLean.Impl.ISA.RV64.VerifyStackRefusal

/-!
  # The interpreter when the signature helper refuses the encoding

  The helper writes only its scratch memory and the DER error before it
  returns zero. This module carries the interpreter's state from the opcode
  dispatch to the instruction after that call.

  Checked claims:
  * Only scratch memory, the operation count and the status have changed.
  * The interpreter's registers and the linked image are intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Flags)
open SequencePool (signatureBuffer)
open Eval (charged)
open Eval.Dup (LoopRegs)
open Verify (child)
open VerifyWitness (sp away)
open KeyHash (StackRoom LoopFrame ScriptImage deleteScratch)
open VerifySplitFixture.ScriptCheck (Prepared BadEncoding)

set_option maxRecDepth 65536

variable {c z u v w : State} {pk signature key : List UInt8} {flags : Flags}
  {p q array buffer : Word} {n : Nat} {ctx : LoopFrame}

variable [supplied : Core.CallerMemory (BitVec 64)]
variable [room : StackRoom (BitVec 64)]

/-- A refusal of the helper resumes the interpreter after its call. -/
theorem AtCheckSig.refusal (call : AtCheckSig pk signature key p q array flags z u)
    (start : LoopRegs c.regs z.regs) (change : z.mem = charged c.mem (child sp) n)
    (bound : signature.length ≤ 520)
    (ready : Prepared pk signature key p q array buffer u v ctx)
    (done : BadEncoding flags signature u.regs v w) : Refusal pk c w := by
  have size := call.call.size.2
  have helper := ready.reads size bound
  have saved := done.restored
  obtain ⟨heap, frame, mem⟩ := done.writes
  have reads : RefusalReads c.mem w.mem := by
    intro a k low count byte high status
    have first : DisjointRead (child sp) 8 a k := low.storeField 0x660 8 (by decide)
    have second : DisjointRead (child sp + 8) 8 a k := low.storeField 0x668 8 (by decide)
    have inner := low.storeField 0 1632 (by decide)
    rw [show (0x7000 : Word) + word 0 = 0x7000 from rfl] at inner
    rw [mem, status.read_store, frame a k (low.storeField 0x420 336 (by decide)),
      helper a k inner high, call.mem, KeyHash.sigMemory, KeyHash.sigStack, KeyHash.sigPointer,
      byte.read_store, store64,
      first.read_store, second.read_store, change, charged, count.read_store]
  refine ⟨done.pc.trans call.link, done.failed, fun j hj => ?_, reads, done.status, ?_⟩
  · refine Eq.trans ?_ ((call.loop j hj).trans (start j hj))
    obtain ⟨_, h2, h3, h4, _, h9, h18, h19, _, h21, h22, h23, h24, _, _, h27⟩ := saved
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
  refine ready.memory.image.after fun a loc => KeyHash.byte_of_read ?_
  unfold KeyHash.staticByte at loc
  have status : (0x4000 : Word).toNat = 0x4000 := rfl
  have scratch : deleteScratch.toNat = 0x7420 := rfl
  rw [mem, DisjointRead.read_store (away (by omega)), frame a 1 (away (by omega))]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
