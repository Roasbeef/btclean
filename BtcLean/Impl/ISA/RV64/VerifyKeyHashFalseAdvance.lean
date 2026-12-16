import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseDepth

/-!
  # End of the locking script with an empty result

  The cursor is already past CHECKSIG. The interpreter advances one
  position and takes its success branch with no pending condition.

  Checked claims:
  * Exhaustion reaches the success block and preserves the caller,
    its status pointer and the empty reader.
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
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open Eval.Dup (LoopRegs)
open VerifySequenceFixture (readable)

/-- The final stack changes leave the reader empty with its original
pointer and capacity. -/
theorem falseStack_reader
    (h : Core.Output.Header m (child sp + 312) (reader 20) (reader 20) (reader 20 + 20)) :
    Core.Output.Header (falseStack m) (child sp + 312) (reader 20) (reader 20)
      (reader 20 + 20) := by
  apply h.after
  intro i hi
  apply falseStack_read
  all_goals exact (show DisjointRead _ _ (child sp + 312) 24 from away (by decide)).field i 8 hi

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Exhausting the locking script reaches the normal exit block even
when the signature check left an empty item. -/
theorem AtResult.advanceFalse
    (h : AtResult hash signature key ptr address (headers 4) false v)
    (image : ImageAt hash z.mem) (size : hash.length = 20)
    (pc : z.pc = coreRV64EvalScriptBase + 508) (keep : LoopRegs v.regs z.regs)
    (mem : z.mem = falseStack v.mem) :
    ∃ r, Caller r z.mem ∧
      CheckedArrives permissions z (fun a => a.pc = coreRV64EvalScriptBase + 11122 ∧
        a.regs 2 = child sp ∧ a.regs 3 = r 3 ∧ a.regs 4 = r 4 ∧ a.regs 19 = r 16 ∧
        a.mem = z.mem) := by
  have before := h.active.preserved (t := ⟨z.pc, z.regs, v.mem⟩) rfl keep
  obtain ⟨r, _, _, caller, ⟨top, gp, tp, _, _, err⟩, _, idx, active, last⟩ := before.caller
  obtain ⟨mapped, ex⟩ := image.interpreter size
  have depth : readLE z.mem (child sp + 96) 8 = 0 := by
    rw [mem, falseStack_read _ (away (by decide)) (away (by decide)) (away (by decide))]
    exact h.active.control.2.2.2.1
  have cursor : readLE z.mem (child sp + 208) 8 = 0x10000 + 25 := by
    rw [mem, falseStack_read _ (away (by decide)) (away (by decide)) (away (by decide))]
    exact h.active.current
  change z.regs 2 = child sp at top
  change z.regs 27 = 0x10000 + 25 at last
  obtain ⟨rs, steps, _, _, same⟩ :=
    Eval.Payload.advancePush (r := z.regs) (regs := z.regs) (suffix := [])
      mapped ex (by rw [top]; exact readable (by decide)) (by rw [top]; decide)
      (fun _ _ => rfl) active idx (by decide)
      (by rw [top, depth]) (by rw [top, cursor, last]; exact ⟨rfl, by decide, by simp⟩)
  rw [← pc] at steps
  exact ⟨r, mem.symm ▸ caller.change (falseStack_caller _),
    ⟨coreRV64EvalScriptBase + 11122, rs, z.mem⟩, steps, rfl,
    (same 2 (by decide)).trans top, (same 3 (by decide)).trans gp,
    (same 4 (by decide)).trans tp, (same 19 (by decide)).trans err, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
