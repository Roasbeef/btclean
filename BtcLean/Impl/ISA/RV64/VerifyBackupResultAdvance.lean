import BtcLean.Impl.ISA.RV64.VerifyBackupResultDepth
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseExit

/-!
  # End of the RV64 locking script under the original flags

  The Boolean has replaced the two stack items. Neither outcome can
  change the instruction cursor or add an open conditional.

  Checked claims:
  * Both outcomes reach the normal exit with the locking caller's registers.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Publication keeps the actual cursor at the end of the locking script.
The loop reaches the normal exit with the locking caller's registers. -/
theorem ResultDepth.advance
    (h : ResultDepth flags hash left right ptr address s v z empty ok)
    (size : hash.length = 20) :
    CheckedArrives permissions z (fun a => a.pc = coreRV64EvalScriptBase + 11122 ∧
      a.regs 2 = child sp ∧ a.regs 3 = s.regs 3 ∧ a.regs 4 = s.regs 4 ∧
      a.regs 19 = s.regs 16 ∧ a.mem = z.mem) := by
  have before := h.start.active.preserved (t := ⟨z.pc, z.regs, v.mem⟩) rfl h.keep
  obtain ⟨r, _, _, caller, ⟨top, gp, tp, _, _, err⟩, _, idx, active, last⟩ := before.caller
  have callerEq : r = s.regs := caller.1
  subst r
  obtain ⟨mapped, ex⟩ := h.image.interpreter size
  have depth : readLE z.mem (child sp + 96) 8 = 0 := by
    rw [h.mem, resultStack_read _ _ (away (by decide)) (away (by decide))
      (away (by decide)) (away (by decide))]
    exact h.start.active.control.2.2.2.1
  have cursor : readLE z.mem (child sp + 208) 8 = 0x10000 + 25 := by
    rw [h.mem, resultStack_read _ _ (away (by decide)) (away (by decide))
      (away (by decide)) (away (by decide))]
    exact h.start.active.current
  change z.regs 2 = child sp at top
  change z.regs 27 = 0x10000 + 25 at last
  obtain ⟨rs, steps, _, _, same⟩ :=
    Eval.Payload.advancePush (r := z.regs) (regs := z.regs) (suffix := [])
      mapped ex (by rw [top]; exact readable (by decide)) (by rw [top]; decide)
      (fun _ _ => rfl) active idx (by decide)
      (by rw [top, depth]) (by rw [top, cursor, last]; exact ⟨rfl, by decide, by simp⟩)
  rw [← h.pc] at steps
  exact ⟨⟨coreRV64EvalScriptBase + 11122, rs, z.mem⟩, steps, rfl,
    (same 2 (by decide)).trans top, (same 3 (by decide)).trans gp,
    (same 4 (by decide)).trans tp, (same 19 (by decide)).trans err, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
