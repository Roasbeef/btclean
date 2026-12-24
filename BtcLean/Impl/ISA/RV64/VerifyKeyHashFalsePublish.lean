import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseStack

/-!
  # Publishing the empty result without a payload copy

  The zero size selects two distinct jumps. The first supplies a null
  pointer. The second bypasses the copy before the vector is published.

  Checked claims:
  * The checked path has no allocation or byte copy.
  * Publication leaves one null item and reaches the common depth check.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers payload)
open TokenizerImages (coreRV64OperatorNewBase)
open VerifySequencePool (respond)
open Eval.Dup (LoopRegs)

variable {bit : Bool}

variable [supplied : Core.CallerMemory (BitVec 64)]

variable [room : StackRoom (BitVec 64)]

/-- From the decision-specific address the real constructor skips
allocation, writes a null header and skips the copy. It retains every
register needed for the stack depth computation. -/
theorem initializeFalse
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64EvalScriptBase + 7474)
    (top : s.regs 2 = child sp) (slot : s.regs 25 = headers room.slots)
    (source : s.regs 26 = booleanVector false) :
    CheckedArrives permissions s (fun t =>
      t.pc = coreRV64EvalScriptBase + 7580 ∧ t.regs 15 = 0 ∧ t.regs 26 = 0 ∧
      t.regs 25 = headers room.slots ∧ DepthRegs s.regs t.regs ∧
      t.mem = initializedSlot s.mem false) := by
  obtain ⟨mapped, ex⟩ := image.interpreter size
  obtain ⟨a, start, empty, _, dst, src, _, keep, cleared⟩ :=
    clearResult mapped ex top slot source (image.boolean size false)
  rw [← pc] at start
  change a.pc = coreRV64EvalScriptBase + 7504 at empty
  obtain ⟨b, skip, site, null, dest, vec, _, regs, same⟩ :=
    emptyResult (r := a.regs) (start.mapped mapped ex.2) ex
  rw [← empty] at skip
  have load : CheckedTrace permissions s b := start.trans skip
  have length : readLE b.mem (child sp + 120) 8 = booleanLength false := by
    rw [same, cleared, clearResultSlot, readLE_store64]
  have live := keep.trans regs
  obtain ⟨c, install, test, ptr, _, one, len, out, _, kept, mem⟩ :=
    installResult (bit := false) (load.mapped mapped ex.2) ex
      ((live.1 2 (by decide)).trans top) (dest.trans dst) (vec.trans src)
      null length ((image.trace load).boolean size false)
  change CheckedTrace permissions ⟨coreRV64EvalScriptBase + 7528, b.regs, b.mem⟩ c at install
  rw [← site] at install
  obtain ⟨t, next, atEnd, zero, short, pos, final, after⟩ :=
    skipEmptyResult (install.mapped (load.mapped mapped ex.2) ex.2) ex ptr one len out
  rw [← test] at next
  refine ⟨t, (load.trans install).trans next, atEnd, zero, short, pos,
    (live.trans kept).trans final, ?_⟩
  rw [after, mem, same, cleared]
  rfl

/-- A single empty result is published into the just-emptied stack,
and the saved CHECKSIG opcode transfers to the depth check. -/
theorem publishFalse
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64EvalScriptBase + 7474)
    (top : s.regs 2 = child sp) (head : s.regs 9 = sp + 56)
    (slot : s.regs 25 = headers room.slots) (source : s.regs 26 = booleanVector false)
    (empty : s.mem = emptyItems m (headers room.slots)) (op : readLE m (child sp + 204) 4 = 172) :
    CheckedArrives permissions s (fun t =>
      t.pc = coreRV64EvalScriptBase + 3884 ∧ DepthRegs s.regs t.regs ∧
      t.mem = falseStack m) := by
  obtain ⟨a, init, loc, dst, len, pos, keep, written⟩ :=
    initializeFalse image size pc top slot source
  have last : readLE a.mem (sp + 64) 8 = headers room.slots := by
    rw [written, initializedSlot_read _ _ (baseAway (by decide)) (away (by decide)),
      empty, emptyItems, readLE_store64]
  have code : readLE a.mem (child sp + 204) 4 = 172 := by
    rw [written, initializedSlot_read _ _ (baseAway (by decide)) (away (by decide)),
      empty, emptyItems, store64, DisjointRead.read_store (away (by decide)), op]
  obtain ⟨mapped, ex⟩ := (image.trace init).interpreter size
  obtain ⟨t, steps, atDepth, kept, after⟩ :=
    appendCheckSig (bit := false) mapped ex ((keep.1 2 (by decide)).trans top)
      ((keep.1 9 (by decide)).trans head) dst len pos last code
  rw [← loc] at steps
  refine ⟨t, init.trans steps, atDepth, keep.trans kept, ?_⟩
  rw [after, written, empty]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
