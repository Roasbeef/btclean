import BtcLean.Impl.ISA.RV64.VerifyZeroKeyResultDepth
import BtcLean.Impl.ISA.RV64.VerifyNullResultAdvance

/-!
  # Advancing past the RV64 empty-key result

  The last opcode has published false. The caller still needs to
  finish the interpreter loop before the verifier can test the item.

  Checked claims:
  * The cursor is at the end of the locking script and the checked
    loop reaches its normal exit with the caller registers intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t v z : State} {hash right : List UInt8} {flags : Flags} {a : State}
open BtcLean.Impl.ISA.EvalImages
variable {empty : Bool}
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (readable)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Publication keeps the actual cursor at the end of the locking script.
The loop reaches the normal exit with the locking caller's registers. -/
theorem ZeroKeyResultDepth.advance
    (h : ZeroKeyResultDepth flags hash right s v z empty)
    (size : hash.length = 20) :
    CheckedArrives permissions z (fun a => a.pc = coreRV64EvalScriptBase + 11122 ∧
      a.regs 2 = child sp ∧ a.regs 3 = s.regs 3 ∧ a.regs 4 = s.regs 4 ∧
      a.regs 19 = s.regs 16 ∧ a.mem = z.mem) := by
  have publishedStack : z.mem = resultStack false v.mem := h.depth.mem
  have before := h.start.active.preserved (t := ⟨z.pc, z.regs, v.mem⟩) rfl h.depth.keep
  obtain ⟨r, _, _, caller, ⟨top, gp, tp, _, _, err⟩, _, idx, active, last⟩ := before.caller
  have callerEq : r = s.regs := caller.1
  subst r
  obtain ⟨mapped, ex⟩ := h.depth.image.interpreter size
  have depth : readLE z.mem (child sp + 96) 8 = 0 := by
    rw [publishedStack, resultStack_read _ _ (away (by decide)) (away (by decide))
      (away (by decide)) (away (by decide))]
    exact h.start.active.control.2.2.2.1
  have cursor : readLE z.mem (child sp + 208) 8 = 0x10000 + 25 := by
    rw [publishedStack, resultStack_read _ _ (away (by decide)) (away (by decide))
      (away (by decide)) (away (by decide))]
    exact h.start.active.current
  change z.regs 2 = child sp at top
  change z.regs 27 = 0x10000 + 25 at last
  obtain ⟨rs, steps, _, _, same⟩ :=
    Eval.Payload.advancePush (r := z.regs) (regs := z.regs) (suffix := [])
      mapped ex (by rw [top]; exact readable (by decide)) (by rw [top]; decide)
      (fun _ _ => rfl) active idx (by decide)
      (by rw [top, depth]) (by rw [top, cursor, last]; exact ⟨rfl, by decide, by simp⟩)
  rw [← h.depth.pc] at steps
  exact ⟨⟨coreRV64EvalScriptBase + 11122, rs, z.mem⟩, steps, rfl,
    (same 2 (by decide)).trans top, (same 3 (by decide)).trans gp,
    (same 4 (by decide)).trans tp, (same 19 (by decide)).trans err, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
