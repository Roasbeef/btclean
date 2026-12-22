import BtcLean.Impl.ISA.X86.VerifySavedPairMethodFalseRoute
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodPublishSaved

/-!
  # The witness decision and the saved stack

  After a successful signature check the remaining template calls
  can still reject the input for an unexpected witness.

  Checked claims:
  * The final witness test selects the same status on both backup routes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader signatureBuffer)
open VerifyWitness (sp low)
open Eval.InlineInsert

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u z back done next : State} {ok : Bool}
  [supplied : Core.CallerMemory (BitVec 64)]

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)

variable {t first earlier loop alloc : State} {items : Items} {heap : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open Core.SequencePool renaming payload → poolPayload

variable {req start main : State} {code : Word} {yes empty : Bool}

/-- A true top leaves the witness check to decide the public result.
The P2SH branch accounts for exactly the allocations it made. -/
theorem VerifiedEval.trueRoute
    (h : VerifiedEval flags hash signature key ptr address array origin target u z done t true)
    (size : hash.length = 20)
    (tests : TemplateReady permissions t.mem coreAMD64VerifyScriptBase sp 0x6000 (registers 6))
    (inputs : TemplateInputs permissions t.mem sp (registers 6) Core.SequenceWitness.address
      array (array + 24) flags.p2sh flags.witness empty)
    (valid : flags.witness = true → flags.p2sh = true) :
    ∃ main, VerifiedRoute flags signature key array t main (finalCode (!flags.witness || empty))
      (!flags.witness || empty) := by
  obtain ⟨_, ⟨pc, rs, f, mem, seg⟩, path, dest, same, tls, args, _, _, yes⟩ :=
    h.test size
  dsimp only at dest same tls args yes
  subst pc mem seg
  obtain ⟨_, mid, checks, chosen⟩ :=
    chooseMiss (f := f) tests inputs ⟨args, yes⟩ valid
  cases bit : flags.p2sh
  · obtain ⟨out, temp, decision⟩ := chosen
    have text := (tests.text.after (cleared_frame t.mem sp flags.witness)).after temp.whole
    obtain ⟨_, main, run, pc, thread, leave, route⟩ :=
      publish text.1 tests.read tests.write statusSlot ((h.noCopy bit).after temp)
        decision text.2.1
    refine ⟨main, h.routePlain size bit (path.trans (checks.trans run)) pc thread leave ?_⟩
    rw [route]
    exact temp.routed _ _
  have saved := h.caller.saved.2.1
  rw [bit] at saved
  obtain ⟨_, _, run, site, thread, leave, base, end2, width, route⟩ :=
    publishSavedPair (dst := vector) tests.text tests.read tests.write statusSlot saved chosen
  exact h.routeSaved size bit (path.trans (checks.trans run)) site thread leave
    base end2 width route

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
