import BtcLean.Impl.ISA.RV64.VerifyZeroKeyResultAdvance
import BtcLean.Impl.ISA.RV64.VerifyNullResultExit

/-!
  # The RV64 interpreter returns after an empty-key result

  A false stack item still means EvalScript completed successfully.
  VerifyScript tests the item on return.

  Checked claims:
  * The interpreter returns with the false item, cleared status,
    restored registers and the original witness cursors.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s u v z out : State} {hash right : List UInt8} {flags : Flags} {a q first : State}
open BtcLean.Impl.ISA.EvalImages
variable {empty : Bool}
open Core.SequencePool (reader)
open KeyHash (ImageAt)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (readable)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The locking script has returned successfully with the expected item
on its stack. VerifyScript must still test the item and the witness. -/
structure ZeroKeyResultExit (flags : Flags) (hash right : List UInt8)
    (s v out : State) (empty : Bool) : Prop where
  /-- The operand removals precede the reader release and interpreter return. -/
  path : ∃ z start back, ZeroKeyResultDepth flags hash right s v z empty ∧
    CheckedTrace permissions z start ∧ start.pc = coreRV64EvalScriptBase + 538 ∧
    KeyHash.DeleteAt (reader 20) 20 (coreRV64EvalScriptBase + 606) start back ∧
    Returns permissions back (fun u => u = out)
  /-- Execution resumes at the verifier's locking continuation. -/
  pc : out.pc = coreRV64VerifyScriptBase + 328
  /-- A false item still indicates successful script execution. -/
  success : out.regs 10 = 1
  /-- Both sets of saved registers and any P2SH copy remain valid. -/
  caller : ZeroKeyReturnState flags right s out.mem
  /-- The interpreter restores its actual calling registers. -/
  restore : GetOp.Restored s.regs out.regs
  /-- The verifier sees the same executable bytes and static tables. -/
  image : ImageAt hash out.mem
  /-- Normal execution clears the status word. -/
  status : (readLE out.mem 0x4000 4).truncate 32 = 0
  /-- The original witness cursors remain readable. -/
  view : WitnessView permissions out.mem 0x4900 empty
  /-- The result stack survives the status update and reader release. -/
  mem : out.mem = storeLE 4 (resultStack false v.mem) 0x4000 0

/-- After publishing false, the interpreter clears the error word,
releases the reader and returns successfully to the selected verifier. -/
theorem ZeroKeyResultDepth.exit (h : ZeroKeyResultDepth flags hash right s v z empty)
    (bound : right.length ≤ 520) (size : hash.length = 20) :
    ∃ out, ZeroKeyResultExit flags hash right s v out empty := by
  have publishedStack : z.mem = resultStack false v.mem := h.depth.mem
  obtain ⟨a, path, loc, stack, global, thread, err, mem⟩ := h.advance size
  obtain ⟨_, link, _, _, _, _, _, _, status, _⟩ := h.caller.call
  change s.regs 16 = 0x4000 at status
  have output : Eval.Output permissions (child sp) (s.regs 16) 4 := by
    rw [status]
    exact ⟨⟨by decide, EngineWitness.interval (by decide) (fun _ lo hi => .inl ⟨lo, hi⟩)⟩,
      away (by decide)⟩
  have region := resultStack_region (a := child sp + 312) (k := 40) false v.mem
    (away (by decide)) (away (by decide)) (away (by decide)) (away (by decide))
  rw [← publishedStack] at region
  obtain ⟨_, _, _, _, _, first, last, _⟩ := h.start.active.control
  have alt : readLE z.mem (child sp + 336) 8 = 0 := (region 24 8 (by decide)).trans first
  have stop : readLE z.mem (child sp + 344) 8 = 0 := (region 32 8 (by decide)).trans last
  obtain ⟨mapped, ex⟩ := h.depth.image.interpreter size
  obtain ⟨rs, ready, top, gp, tp, bit, front, limit⟩ :=
    Eval.successReady mapped ex (readable (by decide)) (by decide) alt stop
      (fun _ => output) stack global thread err
  rw [← loc, Eval.clearError, status, ite_eq_right (by decide)] at ready
  let start := State.mk (coreRV64EvalScriptBase + 538) rs (storeLE 4 z.mem 0x4000 0)
  have trace : CheckedTrace permissions z start := path.trans (by
    change CheckedTrace permissions a start
    change CheckedTrace permissions ⟨a.pc, a.regs, a.mem⟩ start
    rw [mem]
    exact ready)
  have current := h.depth.image.trace trace
  have now : ZeroKeyReturnState flags right s start.mem := h.caller.status bound 0
  have gap : DisjointRead 0x4000 4 (child sp + 312) 24 := away (by decide)
  have head : Core.Output.Header start.mem (child sp + 312) (reader 20) (reader 20)
      (reader 20 + 20) :=
    h.start.readerHeader.after fun i hi => ((gap.field i 8 hi).read_store _ _).trans
      (region i 8 (by omega))
  obtain ⟨back, drop, prior, out, run, ret, step, pc, restore, yes, same⟩ :=
    KeyHash.releaseReaderFrom (cap := 20) (by decide) (r := s.regs) (q := registers flags)
      ⟨s, now.call, rfl⟩ now.inner
      now.cell now.key current size rfl top gp tp front limit head
  refine ⟨out, ⟨z, start, back, h, trace, rfl, drop, prior, out, run, ret, step, rfl⟩,
    pc.trans link, yes.trans bit, same.symm ▸ now, restore,
    (drop.image current).trace (run.tail step), ?_, ?_, ?_⟩
  · rw [same]
    exact readLE_store32 z.mem 0x4000 0
  · rw [same]
    exact h.view.after (a := 0x4000) (n := 4)
      (fun _ _ safe => safe.read_store _ _) (away (by decide))
  rw [same, ← publishedStack]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
