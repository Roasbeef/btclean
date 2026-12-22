import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupShaServices

/-!
  # Routing the SHA-256 result to RIPEMD-160

  EvalScript uses a separate RIPEMD context. The checked CALL
  retains the intermediate digest, the entire active stack and
  the original empty result vector for either verifier branch.

  Checked claims:
  * The reached SHA response leads to the linked RIPEMD constructor.
  * The constants and all continuation inputs survive both SHA calls.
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

open Eval.Hash (ripemdCode_eq invokeRipemd)

/-- A returned SHA digest reaches the linked RIPEMD constructor
with the intermediate digest and the caller's original registers. -/
theorem Writer.ripemdAt
    (h : Writer hash signature key ptr address v back call)
    (returned : Finalized key scratch call fin done) :
    ∃ ripemd, RipemdAt key call done ripemd := by
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have image := returned.effects.keeps.mapped
    (ex.mono fun _ h => permissions.protectedCode _ h.2) h.images.code
  have code := region_mapped image 9616 15
  have exec := region_span ex (by decide +kernel : 9616 + 15 ≤ coreAMD64EvalScript.size)
  rw [← ripemdCode_eq] at code exec
  have run := invokeRipemd (r := done.regs) (f := done.flags) (fs := done.fsBase)
    code exec returned.top returned.bp (writable (by decide) (by decide)) (by decide)
  rw [← show done.pc = coreAMD64EvalScriptBase + 9616#64 + 0 from returned.pc] at run
  obtain ⟨_, r, path, target, tls, top, arg, obj, bp, script, buf, mid, df, mem⟩ := run
  have pc : r.pc = coreAMD64Ripemd160CtorBase := target
  have effects : ShaEffects call.mem r.mem := by rw [mem]; exact returned.effects.push _
  have clear : r.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df]
    exact returned.regs.2.2
  have slot : readLE r.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 9631 := by
    rw [mem]
    exact Scan.read_eight ..
  refine ⟨r, path, pc, ?_, ?_, libraryEntry top clear slot (by decide), arg, obj.trans arg.symm,
    ⟨buf.trans returned.saved.1, mid.trans returned.saved.2⟩,
    ⟨tls.trans returned.regs.1, bp.trans returned.bp, script.trans returned.regs.2.1⟩,
    ?_, ?_, ?_, ?_, effects⟩
  · rw [pc]
    exact (effects.images h.images.text).ripemdCtor
  · rw [pc]
    exact executable (by decide) (by decide +kernel)
  · rw [arg]
    exact ⟨readable (by decide), writable (by decide) (by decide)⟩
  · rw [mid, returned.saved.2]
    exact readable (by decide)
  · rw [arg, mid, returned.saved.2]
    exact separate (by decide) (by decide) (by decide)
  rw [mid, mem]
  apply returned.digest.after (base := sp - 8) (n := 8) (fun _ _ gap => gap.read_store _ _)
  rw [returned.saved.2]
  exact separate (by decide) (by decide) (by decide)

/-- The existing RIPEMD continuation accepts the surviving code,
original payloads and the still-empty digest destination. -/
theorem Writer.live {m : Memory}
    (h : Writer hash signature key ptr address v back call)
    (size : hash.length = 20) (fx : ShaEffects call.mem m) :
    RipemdLive hash signature key (Core.SequencePool.headers 4) ptr address
      (Core.SequencePool.payload 2) m := by
  have h := h.liveAt
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  refine ⟨fx.images h.text,
    fx.keeps.mapped (ex.mono fun _ h => permissions.protectedCode _ h.2) h.code, ?_,
    fx.stack h.stack, h.space, fx.result h.result, ?_, h.rest.after ?_, h.supply.frame fx.keeps⟩
  · intro i hi
    exact (fx.byte (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) hi).trans (h.constants i hi)
  · intro i hi
    exact (fx.byte (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) hi).trans (h.bytes i hi)
  intro i hi
  have bound : i < 23 := by simpa [size] using hi
  exact fx.byte (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) bound

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
