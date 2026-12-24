import BtcLean.Impl.ISA.RV64.VerifyStackCheckSig
import BtcLean.Impl.ISA.RV64.VerifyStackHelperReads

/-!
  # The interpreter when the signature helper returns a decision

  The helper has compared the signature and stored one byte. This module
  carries the interpreter's state from the opcode dispatch over the helper
  to the instruction after the call.

  Checked claims:
  * Only scratch memory, the operation count and the decision have changed.
  * The operands, the reader and the interpreter's registers are intact.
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
open VerifySplitFixture.ScriptCheck (HelperReads Prepared Decided)

set_option maxRecDepth 65536

variable {m heap : Memory} {c z u v w x y : State} {pk signature key : List UInt8}
  {flags : Flags} {p q array buffer : Word} {n : Nat} {ok : Bool} {ctx : LoopFrame}

/-- From the dispatch to the reply every read outside the interpreter's
scratch slots and the helper's memory keeps its value. -/
def ReplyReads (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead 0x7000 1648 a k → DisjointRead (child sp + 72) 8 a k →
    DisjointRead (child sp + 202) 1 a k → DisjointRead signatureBuffer 0x300000 a k →
    readLE heap a k = readLE m a k

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The state after the helper's return with its decision. -/
structure Reply (script : List UInt8) (ok : Bool) (c w : State) : Prop where
  /-- Control is at the instruction after the call. -/
  pc : w.pc = coreRV64EvalScriptBase + 7352
  /-- The helper let the operation continue. -/
  success : w.regs 10 = 1
  /-- The interpreter can read the decision from its own frame. -/
  byte : readLE w.mem (child sp + 202) 1 = if ok then 1 else 0
  /-- The interpreter's registers are intact. -/
  loop : LoopRegs c.regs w.regs
  /-- The depth calculation can reuse its factor. -/
  inverse : w.regs 20 = 0xaaaaaaaaaaaaaaab
  /-- All other memory is intact. -/
  reads : ReplyReads c.mem w.mem
  /-- The linked image is intact. -/
  image : ScriptImage script w.mem

variable [room : StackRoom (BitVec 64)]

/-- A decision of the helper resumes the interpreter after its call. -/
theorem AtCheckSig.reply (call : AtCheckSig pk signature key p q array flags z u)
    (start : LoopRegs c.regs z.regs) (change : z.mem = charged c.mem (child sp) n)
    (bound : signature.length ≤ 520)
    (ready : Prepared pk signature key p q array buffer u v ctx)
    (frame : Scan.Framed v.mem x.mem deleteScratch 336)
    (done : Decided ok u.regs x y w) : Reply pk ok c w := by
  have size := call.call.size.2
  have helper := ready.reads size bound
  have saved := done.restored
  have reads : ReplyReads c.mem w.mem := by
    intro a k low count byte high
    have first : DisjointRead (child sp) 8 a k := low.storeField 0x660 8 (by decide)
    have second : DisjointRead (child sp + 8) 8 a k := low.storeField 0x668 8 (by decide)
    have inner := low.storeField 0 1632 (by decide)
    rw [show (0x7000 : Word) + word 0 = 0x7000 from rfl] at inner
    rw [done.writes a k inner (by simpa using high.storeField 0 784 (by decide)) byte,
      frame a k (low.storeField 0x420 336 (by decide)), helper a k inner high, call.mem,
      KeyHash.sigMemory, KeyHash.sigStack, KeyHash.sigPointer, byte.read_store, store64,
      first.read_store, second.read_store, change, charged, count.read_store]
  refine ⟨done.pc.trans call.link, done.success, done.decision, fun j hj => ?_, ?_, reads, ?_⟩
  · refine Eq.trans ?_ ((call.loop j hj).trans (start j hj))
    obtain ⟨_, h2, h3, h4, _, h9, h18, h19, _, h21, h22, h23, h24, _, _, h27⟩ := saved
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
  · obtain ⟨_, _, _, _, _, _, _, _, h20, _⟩ := saved
    exact h20.trans call.inverse
  refine ready.memory.image.after fun a loc => KeyHash.byte_of_read ?_
  unfold KeyHash.staticByte at loc
  rw [done.writes a 1 (away (by
    have : (0x7000 : Word).toNat = 0x7000 := rfl
    omega)) (away (by
    have : signatureBuffer.toNat = 0x4600000 := rfl
    omega)) (away (by
    have : (child sp + 202).toNat = 0x772a := rfl
    omega)), frame a 1 (away (by
    have : deleteScratch.toNat = 0x7420 := rfl
    omega))]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
