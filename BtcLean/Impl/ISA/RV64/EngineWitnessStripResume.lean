import BtcLean.Impl.ISA.RV64.EngineWitnessStripReply
import BtcLean.Impl.ISA.RV64.ExecuteStripTest

/-!
  # Resuming the RV64 separator filter after Next

  Checked claims:
  * The published record and the saved target control the branch.
  * On a nonseparator, the loop enters Next with the exact next offset.
  * On exhaustion, the checked return carries the original script slice.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i pos : Nat} {sig h bytes code : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v a b c : State} {ptr : Word}

variable {token : Script.Token} {rest : List UInt8}

/-- A nonseparator's live record takes the preserving branch and
re-enters Next at the first byte of the unread suffix. -/
theorem StripReply.resume (answer : StripReply ptr code s t 1)
    (published : Published s.mem t.mem stripTok ptr btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier code pos 25 token rest)
    (skip : token.opcode ≠ 171) :
    ∃ u, CheckedTrace permissions t u ∧ StripFrame t.mem u.mem ∧
      StripAt ptr code (code.length - rest.length) u := by
  have image := answer.view.strip
  have input := published.2.2.1
  obtain ⟨a, path, pc, mem, sp, g, tok, empty⟩ :=
    stripContinue (r := t.regs) image.1 image.2.1 (readable (by decide)) (by decide)
      answer.caller.1 answer.result published.2.2.2.2.1 (recordAccess (readable (by decide)) _)
      (answer.view.tables.2 _).1 answer.slots.2.2.2.2 skip answer.empty
  rw [← answer.pc] at path
  obtain ⟨u, step, frame, ready⟩ := StripAt.invoke (code := code) (ptr := ptr)
    (pos := code.length - rest.length) pc sp (g.trans answer.caller.2) tok empty
    (by rw [mem]; exact answer.view) (by rw [mem]; exact answer.slots)
    (by rw [mem]; exact input)
  rw [mem] at frame
  exact ⟨u, path.trans step, frame, ready⟩

/-- After the stopped call, the filter reaches its caller's +124
continuation with the same slice and externally visible memory. -/
structure StripReturned (ptr : Word) (code : List UInt8) (s t : State) : Prop where
  /-- The final instruction retires an actual return. -/
  ret : Returns permissions s (· = t)
  /-- The loaded link resumes the signature helper. -/
  pc : t.pc = btcdRV64CalcSignatureHashBase + 124
  /-- The stack and goroutine are restored. -/
  caller : t.regs 2 = signingSP ∧ t.regs 27 = 0x6000
  /-- The result points to the full original slice with no capacity change. -/
  args : t.regs 10 = ptr ∧ t.regs 11 = word code.length ∧ t.regs 12 = 25
  /-- The combined stack frame encloses all writes. -/
  frame : StripFrame s.mem t.mem
  /-- All bytes of the same script remain readable in order. -/
  view : StripView ptr code t.mem

/-- The nil output pointer makes the checked exit reload the original
header and retire the saved link without writing memory. -/
theorem StripReply.finish (answer : StripReply ptr code s t 0) :
    ∃ u, StripReturned ptr code t u := by
  obtain ⟨link, data, size, cap, _⟩ := answer.slots
  have image := answer.view.strip
  obtain ⟨last, u, path, decoded, step, pc, mem, sp, g, ptr, len, max⟩ :=
    stripExit (r := t.regs) image.1 image.2.1 (readable (by decide)) (by decide)
      answer.caller.1 answer.result answer.empty link data size cap
  rw [← answer.pc] at path
  refine ⟨u, ⟨last, u, path, decoded, step, rfl⟩, pc,
    ⟨sp.trans (by decide), g.trans answer.caller.2⟩, ⟨ptr, len, max⟩, ?_, ?_⟩
  · rw [mem]
    exact ⟨fun _ _ _ => rfl, rfl⟩
  rw [mem]
  exact answer.view

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
