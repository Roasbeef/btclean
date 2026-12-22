import BtcLean.Impl.ISA.X86.VerifyNullMethodBack
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerCaller

/-!
  # Restoring the enclosing x86-64 frame for an empty signature

  Checked claims:
  * The checked method preserves the saved helper link, registers, guard and script count.
  * The original null slot, allocated key and both caller frames remain live.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (headers reader signatureBuffer)
open Core.StackItems (Items)
open Eval.Checker
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin start t done last target before checked entry out final first
    s u v w z sigEntry signed keyEntry middle result back
    prev ip handler loop earlier returned : State}
  {items : Items}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The saved helper state, checker resources and remaining live
reads survive from the handler through the checker return. -/
theorem NullMethodBack.spills
    (h : NullMethodBack flags hash key array last out back)
    (built : NullBuiltPush flags hash key array origin start t done last)
    (inv : NullSigInvocation flags hash key origin checked handler start)
    (writes : FindWrites last.mem out.mem) :
    HelperSaved back.mem start.regs ∧
    readLE back.mem (helperSP + 120) 8 = readLE back.mem (0x6000 + 40) 8 ∧
    readLE back.mem (helperSP + 184) 8 = coreAMD64EvalScriptBase + 13704 ∧
    CheckerReads handler.mem back.mem := by
  obtain ⟨_, _, _, _, _, header, _⟩ := built.via
  have initial := header.marker.start.start
  have frame := h.frame writes
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Scan.Framed at frame
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [HelperSaved, frame]
    exact built.pushed.saved
  · rw [frame _ _ (separate (by decide) (by decide) (by decide)),
      frame _ _ (separate (by decide) (by decide) (by decide))]
    exact built.pushed.guard
  · rw [frame _ _ (separate (by decide) (by decide) (by decide))]
    exact built.pushed.link
  intro a n gap buf endPtr ok
  rw [frame a n (gap.storeField 3592 368 (by decide)),
    built.pushed.returned.reads a n (gap.storeField 3728 152 (by decide))
      (gap.storeField 3960 32 (by decide)) buf,
    initial.path.frame a n (gap.storeField 3872 192 (by decide)), inv.mem]
  exact Eval.CheckSig.atCallRead _ _ (gap.storeField 4064 40 (by decide)) endPtr ok

/-- The checker did not write over the helper's other local object.
The script count is still 25 on return. -/
theorem NullMethodBack.length
    (h : NullMethodBack flags hash key array last out back)
    (count : readLE out.mem (scriptCode + 28) 4 = word 25) :
    readLE back.mem (helperSP + 76) 4 = word 25 :=
  (h.reads _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans count

/-- The caller's code, external fields and both input slots survive
through the three checked returns. -/
theorem NullMethodBack.resources
    (h : NullMethodBack flags hash key array last out back)
    (b : NullBuiltPush flags hash key array origin start t done last)
    (writes : FindWrites last.mem out.mem) :
    NullSource hash back.mem ∧ NullCheckCaller flags key origin back.mem ∧
    ItemStack permissions live back.mem sp array 4 [(0, []), (keySlot, key)] := by
  have frame := h.frame writes
  refine ⟨b.pushed.source.after (fun a n gap => frame a n (gap.2.storeField 3592 368 (by decide))),
    b.caller.after (fun a n _ gap => frame a n (gap.storeField 3592 368 (by decide))), ?_⟩
  apply b.pushed.stack.after
  · apply b.pushed.stack.header.after
    intro i hi
    exact frame _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead findScratch 368 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact frame _ _ (away _ _ (held (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
