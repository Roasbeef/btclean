import BtcLean.Impl.ISA.X86.VerifySavedPairMethodTemplateInputs
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerNull
import BtcLean.Impl.ISA.X86.VerifyStackFinish

/-!
  # The actual result stack and destructor

  The P2PKH locking program leaves one occupied slot in a four-slot
  allocation. The empty item skips the payload deletion while the
  nonempty item releases one byte before that same array.

  Checked claims:
  * Both paths release the whole array and return to the original caller.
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

/-- The nonempty result owns the byte. The empty result holds only a header. -/
def verifiedPayloads (ok : Bool) : Items :=
  if ok then [(poolPayload 2, [1])] else []

/-- Both public outcomes release exactly the allocated items and all
four header slots. The actual RET restores the caller and reports the verdict. -/
theorem VerifiedEval.deleteMain
    (h : VerifiedEval flags hash signature key ptr address array origin target u z done t ok)
    (release : VerifiedRoute flags signature key array t main code (ok && yes)) :
    ∃ back, StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array 4
      (verifiedPayloads ok) main back ∧
      Returns permissions back (fun out => out.pc = 0x5000 ∧ out.fsBase = main.fsBase ∧
        GetOp.Restored (flagRegisters flags) out.regs ∧ out.regs 0 = Verify.answer (ok && yes) ∧
        Verify.Retained live sp main.mem out.mem) := by
  obtain ⟨_, site, frame, route⟩ := release
  change Routed t.mem main.mem sp (registers 9) code at route
  have env := frame.env
  rw [← frame.tls] at env
  have item := h.item
  cases ok
  · change Core.Output.Header t.mem array 0 0 0 at item
    have cap : readLE main.mem (sp + 2000#64) 8 = array + 96#64 := by
      have limit := h.head.2.2
      rw [BitVec.add_assoc] at limit
      obtain ⟨_, _, unchanged, spill⟩ := route
      have gap : DisjointRead sp 1968 (sp + 2000#64) 8 :=
        separate (by decide) (by decide) (by decide)
      rw [spill _ _ gap, report_read statusSlot _ _ _ _ (by decide), unchanged]
      exact limit
    have empty : readLE main.mem array 8 = 0 := by
      have kept (a : Word) (k : Nat) (span : Span live a k) : DisjointRead a k array 8 := by
        simpa using (h.slots.apart span).flip.field 0 8 (by decide)
      have gap : Outside sp (registers 9) array 8 :=
        ⟨kept _ _ (held (by decide)), fun _ => kept _ _ (held (by decide))⟩
      exact (route.preserved _ _ gap).trans item.1
    exact finishOnlyNull (s := main)
      ⟨env.code, env.release, env.access, env.write, env.frame, env.aligned, env.stack,
        env.link, env.saved, env.key⟩ site frame.bounds empty cap h.slots
  change MainStack permissions live t.mem sp array 4 [(poolPayload 2, [1])] at item
  obtain ⟨cap, data⟩ := item.routed route statusSlot (held (by decide)) fun _ =>
    held (a := registers 9) (by decide)
  exact finishStack env (fun _ good => good) (held (by decide)) site frame.bounds cap
    item.nonempty item.fits item.storage.2.2 item.storage.2.1 data
    (stackReleases (array := array) (count := 4) [(poolPayload 2, [1])] main)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
