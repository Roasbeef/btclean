import BtcLean.Impl.ISA.RV64.VerifyBackupResultCursors
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseTop
import BtcLean.Impl.ISA.RV64.VerifyFalse

/-!
  # Testing the RV64 CHECKSIG result in the caller

  Checked claims:
  * The empty element selects error two before any witness test.
  * The one-byte element reaches the template checks.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (signatureBuffer)
variable {x y p final : State} {ok empty : Bool}

open Core.SequencePool (headers payload reader)
open KeyHash (trueStack falseStack AtResult ImageAt OperandsReleased TrueDepth)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (readable)

open Core.StackItems (withRegion withItems Owned restrictFresh)
open VerifySequenceFixture (live imageIndex kept releases)
open VerifySequencePool (respond)
open KeyHash (trueStack_header falseStack_header)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- On either Boolean result the original caller can check the top
item and later execute the linked stack destructor. -/
theorem ResultExit.verifier (h : ResultExit flags hash left right ptr address s v out empty ok)
    (size : hash.length = 20) :
    Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee (registers flags) out.mem ∧
    Text.Mapped coreRV64VerifyScriptBase truthCode out.mem ∧
    TextAccess permissions coreRV64VerifyScriptBase truthCode.size ∧
    Live (registers flags) sp 0x6028 out.regs := by
  have aligned : registers flags 1 &&& ~~~1 = registers flags 1 := by
    change VerifySequenceFixture.regs 1 &&& ~~~1 = VerifySequenceFixture.regs 1
    decide
  exact KeyHash.verifierFrom (q := registers flags)
    ⟨s, h.caller.call, rfl⟩ ⟨rfl, aligned⟩ h.caller.outer h.caller.key h.restore h.image size
    (h.image.mapped size (imageIndex coreRV64VerifyScriptBase) rfl (by decide +kernel))

/-- A false signature leaves an empty vector. Core reaches the
destructor with error two and the original saved stack bounds. -/
theorem ResultExit.reject (h : ResultExit flags hash left right ptr address s v out empty false)
    (size : hash.length = 20) :
    CheckedArrives permissions out (fun t =>
      AtRelease flags 0 t ∧ t.mem = storeLE 4 out.mem 0x4000 2) := by
  obtain ⟨head, item, slots⟩ := h.falseHeader
  obtain ⟨env, truth, test, current⟩ := h.verifier size
  have tail : readLE out.mem (sp + 64) 8 = headers 4 + 24 := head.2.1
  have zero : Core.ScriptRange out.mem 0 0 [] := ⟨rfl, by decide, by simp⟩
  have safe : Span permissions.readable 0 ([] : List UInt8).length := readable (by decide)
  have first : DataAccess permissions.readable (headers 4) 8 :=
    ⟨by decide, by simpa using slots.1.2.1.field 0 8 (by decide)⟩
  have second : DataAccess permissions.readable (headers 4 + 8) 8 :=
    ⟨by decide, slots.1.2.1.field 8 8 (by decide)⟩
  obtain ⟨a, steps, loc, mem, args, _⟩ :=
    Verify.topItem truth (readable (by decide)) (by decide) current h.success
      head.1 tail (by decide) first second item.1 item.2.1 zero safe test
  rw [← h.pc] at steps
  change a.pc = coreRV64VerifyScriptBase + 362 at loc
  obtain ⟨first, last, cap⟩ := h.caller.copy.bounds
  obtain ⟨start, path, dest, ready, written⟩ :=
    Verify.rejectItemWith env.code.1 env.frame.1 (by decide) args first last cap
      (fun nz => (resultSlot flags nz).1) env.code.2.1
  rw [← loc, ← mem] at path
  exact ⟨start, steps.trans path, ⟨dest, ready⟩, written⟩

/-- With a true signature, Core recognizes the copied byte as true
and reaches the template and witness checks. -/
theorem ResultExit.testTrue (h : ResultExit flags hash left right ptr address s v out empty true)
    (size : hash.length = 20) :
    CheckedArrives permissions out (TopChoice coreRV64VerifyScriptBase sp 0x6028
      (registers flags) out.regs out.mem true) := by
  obtain ⟨_, truth, test, current⟩ := h.verifier size
  have scan := Verify.MainStack.test (items := []) (ptr := payload 2) (bytes := [1])
    h.trueView truth (readable (by decide)) (by decide) current h.success (by decide) test
  rw [← h.pc] at scan
  exact scan

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
