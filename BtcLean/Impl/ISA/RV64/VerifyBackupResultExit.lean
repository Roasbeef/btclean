import BtcLean.Impl.ISA.RV64.VerifyBackupResultAdvance

/-!
  # Returning a CHECKSIG result from the RV64 interpreter

  EvalScript succeeds with either Boolean. VerifyScript checks
  that Boolean in the calling frame.

  Checked claims:
  * The final reader is released and the status word is zero.
  * The original caller can observe the result and witness condition.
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

/-- The locking script has returned successfully with the expected item
on its stack. VerifyScript must still test the item and the witness. -/
structure ResultExit (flags : Flags) (hash left right : List UInt8) (ptr address : Word)
    (s v out : State) (empty ok : Bool) : Prop where
  /-- Both operand releases precede the reader release and interpreter return. -/
  path : ∃ z start back, ResultDepth flags hash left right ptr address s v z empty ok ∧
    CheckedTrace permissions z start ∧ start.pc = coreRV64EvalScriptBase + 538 ∧
    KeyHash.DeleteAt (reader 20) 20 (coreRV64EvalScriptBase + 606) start back ∧
    Returns permissions back (fun u => u = out)
  /-- Execution resumes at the verifier's locking continuation. -/
  pc : out.pc = coreRV64VerifyScriptBase + 328
  /-- A false item still indicates successful script execution. -/
  success : out.regs 10 = 1
  /-- Both sets of saved registers and any P2SH copy remain valid. -/
  caller : ReturnState flags left right s out.mem
  /-- The interpreter restores its actual calling registers. -/
  restore : GetOp.Restored s.regs out.regs
  /-- The verifier sees the same executable bytes and static tables. -/
  image : ImageAt hash out.mem
  /-- Normal execution clears the status word. -/
  status : (readLE out.mem 0x4000 4).truncate 32 = 0
  /-- The original witness cursors remain readable. -/
  view : WitnessView permissions out.mem 0x4900 empty
  /-- The result stack survives the status update and reader release. -/
  mem : out.mem = storeLE 4 (resultStack ok v.mem) 0x4000 0

/-- After publishing either Boolean, the interpreter clears the error word,
releases the reader and returns successfully to the selected verifier. -/
theorem ResultDepth.exit (h : ResultDepth flags hash left right ptr address s v z empty ok)
    (sa : left.length ≤ 520) (kb : right.length ≤ 520) (size : hash.length = 20) :
    ∃ out, ResultExit flags hash left right ptr address s v out empty ok := by
  obtain ⟨a, path, loc, stack, global, thread, err, mem⟩ := h.advance size
  obtain ⟨_, link, _, _, _, _, _, _, status, _⟩ := h.caller.call
  change s.regs 16 = 0x4000 at status
  have output : Eval.Output permissions (child sp) (s.regs 16) 4 := by
    rw [status]
    exact ⟨⟨by decide, EngineWitness.interval (by decide) (fun _ lo hi => .inl ⟨lo, hi⟩)⟩,
      away (by decide)⟩
  have region := resultStack_region (a := child sp + 312) (k := 40) ok v.mem
    (away (by decide)) (away (by decide)) (away (by decide)) (away (by decide))
  rw [← h.mem] at region
  obtain ⟨_, _, _, _, _, first, last, _⟩ := h.start.active.control
  have alt : readLE z.mem (child sp + 336) 8 = 0 := (region 24 8 (by decide)).trans first
  have stop : readLE z.mem (child sp + 344) 8 = 0 := (region 32 8 (by decide)).trans last
  obtain ⟨mapped, ex⟩ := h.image.interpreter size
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
  have current := h.image.trace trace
  have now : ReturnState flags left right s start.mem := h.caller.status sa kb 0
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
  rw [same, ← h.mem]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
