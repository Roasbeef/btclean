import BtcLean.Impl.ISA.RV64.VerifyBackupResultPublish
import BtcLean.Impl.ISA.RV64.VerifyBackupResultReturned
import BtcLean.Impl.ISA.RV64.VerifyBackupPairCleanup

/-!
  # Completing the RV64 true-item path

  Checked claims:
  * The verifier releases the one-byte item and its allocation.
  * The public status distinguishes success and an unexpected witness.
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
variable {code verdict : Word}

open Core.StackItems (regionSpan)

/-- The verifier releases the one-byte payload and the four-slot array,
then returns with the verdict it held when entering the main destructor. -/
theorem finishByte
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
      (registers flags) s.mem)
    (entry : MainEntry coreRV64VerifyScriptBase s)
    (leave : Leaving (registers flags) sp 0x6028 verdict s.regs)
    (stack : MainStack permissions live s.mem sp (headers 4) 4 [(payload 2, [1])]) :
    ∃ back, StackDeleted permissions live respond coreRV64VerifyScriptBase sp (headers 4) 4
        [(payload 2, [1])] s back ∧
      Returns permissions back (fun t => t.pc = registers flags 1 ∧
        GetOp.Restored (registers flags) t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  have slots := stack.slots
  have fit := slots.2.2.2.1
  have pending : Pending permissions (withRegion live (headers 4) (24 * 4)) s.mem (headers 4)
      [(payload 2, [1])] :=
    ⟨stack.owned.extended slots, stack.entries, by decide, by decide,
      by simpa using slots.1.2.1.field 0 24 (by decide),
      by simpa using (regionSpan live fit.le).field 0 24 (by decide)⟩
  have head := stack.header
  have cap := head.2.2
  rw [BitVec.add_assoc] at cap
  exact pending.finish env ⟨head.1, cap⟩ (restrictFresh slots (fun _ hx => .inl hx))
    (pending.firstFrom env entry leave head pending.access.2.2) (releases _ _ _ _)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A true stack item leads to success or an unexpected witness error.
The public return restores the original caller after either release path. -/
theorem ResultExit.finishTrue
    (h : ResultExit flags hash left right ptr address s v out empty true)
    (size : hash.length = 20) (small : left.length ≤ 520) (bound : right.length ≤ 520)
    (source : s.regs 18 = 0x4900) (valid : flags.witness = true → flags.p2sh = true) :
    let accept := !(flags.witness && !empty)
    ∃ result, ResultReturned flags left right true (if accept then 1 else 0)
      (finalCode accept) out result := by
  intro accept
  obtain ⟨t, trace, frame, decision⟩ := h.route size source valid
  have env := (h.verifier size).1.routed trace frame (away (by decide)) (away (by decide))
  have text := (h.templates size).code.executed trace
  have copy := h.caller.copy.routed small bound frame
  have stack := h.trueView.routed frame (kept (by decide)) (kept (by decide))
  obtain ⟨start, publish, entry, mem⟩ := copy.publish text decision frame.2.2.2
  have current := env.reported (code := finalCode accept) (resultSlot flags)
  have saved := copy.reported small bound (finalCode accept)
  have mainStack := stack.reported (code := finalCode accept) (resultSlot flags)
  change start.mem = report t.mem (registers flags 15) (finalCode accept) at mem
  rw [← mem] at current saved mainStack
  obtain ⟨main, path, pc, leave, same⟩ := entry.drop saved current
  rw [← same] at current mainStack
  obtain ⟨back, drop, before, w, steps, ret, last, link, restore, answer, keptMem⟩ :=
    finishByte current pc leave mainStack
  refine ⟨w, start, main, back, trace.trans publish, entry.1, path, drop,
    ⟨before, w, steps, ret, last, rfl⟩, link, restore, answer, ?_, keptMem⟩
  rw [keptMem.read (show Span live 0x4000 4 from kept (by decide)), same, mem]
  change (readLE (storeLE 4 t.mem 0x4000 (finalCode accept)) 0x4000 4).truncate 32 = _
  rw [readLE_store32]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
