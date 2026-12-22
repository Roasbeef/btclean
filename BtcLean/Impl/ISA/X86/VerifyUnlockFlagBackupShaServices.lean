import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupShaWrite

/-!
  # SHA-256 Write and Finalize on the reached public key

  The original writer receives the copied key. Its modeled
  response can choose arbitrary private scratch. The checked
  caller reads the live digest vector length before using the
  intermediate buffer for the next method.

  Checked claims:
  * Each Write reply uses the entire original key and its exact length.
  * The next CALL enters Finalize with receiver, buffer and link checked.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open Scan (Framed)

variable {hash signature key : List UInt8} {address : Word}
  {back call out fin done : State} {scratch : Memory}

open Eval.Hash (finishCode_eq invokeFinalize)

/-- Every choice of private scratch gives a Write response for
this initialized receiver and the original public key bytes. -/
theorem Writer.returned
    (h : Writer hash signature key ptr address v back call)
    (scratch : Memory) : ∃ out, AfterWrite key scratch call out := by
  have entry := libraryEntry h.callAt.top h.callAt.clear h.callAt.link (by decide)
  let m := Core.Sha.write call.mem (call.regs 7) (call.regs 6) (call.regs 2)
  have prev := entry.resumed (value := call.regs 7) m scratch
  obtain ⟨pc, top, tls, df, obj, bp, script, _, _, _, frame⟩ := prev
  have buf := Core.Sha.written h.initial h.callAt.length (by have := h.input.bounds.2; omega)
    h.input.bytes
  have kept : Framed call.mem m (call.regs 7) 104 := Core.Sha.writeFramed _ _ _ _
  rw [h.callAt.receiver] at buf kept
  have data : Core.Sha.Buffered m (sp + 1488#64) key := by
    unfold m
    rw [h.callAt.receiver]
    exact buf
  refine ⟨hashReturn call (call.regs 7) m scratch, entry, h.initial, ?_, ?_,
    by rw [writeReply, ite_eq_left h.callAt.pc], pc, top, bp.trans h.callAt.bp,
    obj.trans h.callAt.saved, ⟨tls.trans h.callAt.tls, script, df⟩,
    data.after frame (separate (by decide) (by decide) (by decide)), ?_⟩
  · rw [h.callAt.top, h.callAt.src]
    exact (h.liveAt.stack.storage.2.1.tail.tail.head.2.apart
      (Core.StackItems.prior _ (held (by decide)))).flip
  · rw [h.callAt.top, h.callAt.receiver]
    exact separate (by decide) (by decide) (by decide)
  exact fun a n low ctx => (frame a n low).trans (kept a n ctx)

/-- After Write the checked caller reaches the SHA finalizer
with the 32-byte intermediate destination and original receiver. -/
theorem Writer.finalizing
    (h : Writer hash signature key ptr address v back call)
    (returned : AfterWrite key scratch call out) :
    ∃ fin, Finalizing key call out fin := by
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have image := returned.effects.keeps.mapped
    (ex.mono fun _ h => permissions.protectedCode _ h.2) h.images.code
  have code := region_mapped image 9574 42
  have exec := region_span ex (by decide +kernel : 9574 + 42 ≤ coreAMD64EvalScript.size)
  rw [← finishCode_eq] at code exec
  have run := invokeFinalize (r := out.regs) (f := out.flags) (fs := out.fsBase)
    code exec returned.top returned.bp returned.saved (readable (by decide))
    (returned.effects.result h.liveAt.result) (writable (by decide) (by decide)) (by decide)
  rw [← show out.pc = coreAMD64EvalScriptBase + 9574#64 + 0 from returned.pc] at run
  obtain ⟨_, fin, path, target, tls, top, obj, dest, _, bp, script, buf, mid, df, mem⟩ := run
  have pc : fin.pc = coreAMD64Sha256FinalizeBase := target
  have effects : ShaEffects call.mem fin.mem := by rw [mem]; exact returned.effects.push _
  have clear : fin.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df]
    exact returned.regs.2.2
  have slot : readLE fin.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 9616 := by
    rw [mem]
    exact Scan.read_eight ..
  refine ⟨fin, path, pc, ?_, ?_, libraryEntry top clear slot (by decide), obj, dest,
    ⟨buf, mid.trans dest.symm⟩, ⟨tls.trans returned.regs.1, bp.trans returned.bp,
      script.trans returned.regs.2.1⟩, ?_, ?_, ?_, ?_, ?_, effects⟩
  · rw [pc]
    exact (effects.images h.images.text).shaFinish
  · rw [pc]
    exact executable (by decide) (by decide +kernel)
  · rw [obj]
    exact ⟨readable (by decide), writable (by decide) (by decide)⟩
  · rw [dest]
    exact writable (by decide) (by decide)
  · rw [obj, dest]
    exact separate (by decide) (by decide) (by decide)
  · rw [top, obj, dest]
    constructor <;> exact separate (by decide) (by decide) (by decide)
  rw [obj, mem]
  exact returned.data.after (base := sp - 8) (n := 8)
    (fun _ _ gap => gap.read_store _ _) (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
