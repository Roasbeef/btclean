import BtcLean.Impl.ISA.X86.CheckSigHelper
import BtcLean.Impl.ISA.X86.VerifyStackPubKey

/-!
  # EvalChecksig's answer to the x86-64 interpreter

  The proof of EvalChecksig gives its result for any state of the storage
  functions. This module turns that result into what the interpreter relies
  on after the call.

  Checked claims:
  * The helper changes only its stack, the status word, the decision and
    bytes that the storage functions had not handed out.
  * The interpreter finds the reference rule's answer.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (headers)
open KeyHash (flagMemory)
open StackItems (Items)
open CheckSig (stackRange)

variable {flags : Script.Flags} {pk key signature : List UInt8} {token : Script.Token}
  {items : Items} {m : Memory} {s c z u v : State} {p q : Word} {capacity next k : Nat}
  {H : Heap (Data permissions)} {answer : Except Script.ScriptError Bool}

/-- The body of EvalChecksig has this stack pointer. -/
def helperStack : Word := sp - 224#64

/-- The program's own memory is in use, and the storage functions never hand
it out. This covers the caller, both stacks and all blocks they hold. -/
def Reserved (H : Heap (Data permissions)) (m : Memory) : Prop :=
  ∀ x : Word, x.toNat < 0x4500000 → H.taken m x

/-- A range below the helper's blocks is in use. -/
theorem Reserved.owned (h : Reserved H m) {a : Word} {n : Nat} (fit : a.toNat + n ≤ 0x4500000) :
    H.Owned m a n := fun i lt => h _ (by
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega)

/-- The helper's writes leave these reads alone. -/
theorem keptReads (keep : H.Keeps [stackRange helperStack, (registers 9, 4), (sp + 178, 1)]
      u.mem v.mem) (held : Reserved H u.mem)
    (call : AtCheckSig flags pk signature key p q next s z u)
    (charged : z.mem = Eval.charge c.mem sp) : ReplyReads c.mem v.mem := by
  intro a k fit low status pointer count byte
  have link : DisjointRead (sp - 40) 40 a k := by
    have := low.storeField (helperSize - 40) 40 (by decide)
    rwa [show helperLow + BitVec.ofNat 64 (helperSize - 40) = sp - 40 from by decide] at this
  have slot : DisjointRead (sp + 100#64) 4 a k := count
  rw [keep.read (held.owned fit), call.mem, Eval.CheckSig.atCallRead _ _ link pointer byte,
    charged, Eval.charge, slot.read_store]
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have := low.storeField 0 65720 (by decide)
    rwa [show helperLow + BitVec.ofNat 64 0 = (stackRange helperStack).1 from by decide] at this
  · exact status
  exact byte

/-- The interpreter reads the reference rule's answer. -/
theorem replied
    (h : CheckSig.Answered H helperStack u.fsBase (registers 9) (sp + 178)
      (readLE u.mem (helperStack + 184#64) 8) u.regs k u.mem answer v)
    (held : Reserved H u.mem) (call : AtCheckSig flags pk signature key p q next s z u)
    (charged : z.mem = Eval.charge c.mem sp) : Replied answer c v := by
  obtain ⟨site, keep, _, returned, result, bit, full, byte, code⟩ := h
  have reads := keptReads keep held call charged
  have link : v.pc = coreAMD64EvalScriptBase + 13704 := by
    rw [site.pc, show helperStack + 184#64 = sp - 40 from by decide, call.link]
  have top : v.regs 4 = sp - 32 := site.top.trans (by decide)
  have frame : v.regs 5 = sp + 1840 ∧ v.regs 12 = registers 6 :=
    ⟨(site.kept 5 (by decide)).trans call.frame.1, (site.kept 12 (by decide)).trans call.frame.2⟩
  have tls := site.tls.trans call.tls
  cases answer with
  | error e =>
    have no : returned = false := code.returns
    exact ⟨link, full no, code.failure e rfl, top, frame, tls, site.direction, reads⟩
  | ok ok =>
    have yes : returned = true := code.returns
    obtain ⟨rfl, _⟩ := code.decision ok rfl
    refine ⟨link, by simpa [yes] using bit, ?_, top, frame, tls, site.direction, reads⟩
    rw [Btcd.RiscV.readByte, byte yes]
    cases result <;> rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
