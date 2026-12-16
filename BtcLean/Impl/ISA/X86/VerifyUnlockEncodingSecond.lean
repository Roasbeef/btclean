import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingReturn

/-!
  # Placing the public-key arguments after signature success

  The actual first return supplies AL and preserves R12, R13
  and R14. These name the second vector, verification flags and
  status slot when the next call executes.

  Checked claims:
  * The signature encoding frame preserves the loader for the next call.
  * The key call carries the version address and linker target.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Under the caller's live-set guarantee, an encoding routine's
frame does not intersect the original text or relocation cells. -/
theorem Encoded.source (ok : Encoded target link slot s entry t)
    (src : Source hash s.mem) : Source hash t.mem :=
  src.after fun a n ext => ok.reads a n (ext.2.storeField 3688 192 (by decide))

/-- The signature helper's checked return reaches the public-key
check with the second slot, base-version address and error pointer. -/
theorem AtEncoding.callKey
    (h : AtEncoding hash signature key ptr address array buffer v u last s t done out first)
    (sig : Encoded coreAMD64CheckSignatureEncodingBase
      (coreAMD64EvalCheckSigBase + 662) array first sigEntry signed)
    (size : hash.length = 20) :
    ∃ keyEntry, EncodingCall coreAMD64CheckPubKeyEncodingBase
      (coreAMD64EvalCheckSigBase + 685) (array + 24) signed keyEntry ∧
      keyEntry.regs 2 = helperSP + 44 ∧ keyEntry.regs 1 = registers 9 ∧
      Mapped coreAMD64CheckPubKeyEncodingBase coreAMD64CheckPubKeyEncoding keyEntry.mem := by
  have src := sig.source (h.reads.source h.returned.source)
  obtain ⟨_, _, _, built⟩ := h.returned.scan.start.1
  have r := built.pushed.returned
  have keep : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → signed.regs j = last.regs j :=
    fun j hj => (sig.kept j hj).trans (h.saved j hj)
  obtain ⟨_, keyEntry, path, pc, tls, mem, top, slot, flags, version, status, held⟩ :=
    publicKeyCall (fs := signed.fsBase) (f := signed.flags) (src.checkSigCode size)
      (executable (by decide) (by decide +kernel)) sig.frame.1
      (writable (by decide) (by decide)) ((keep 13 (by decide)).trans r.mode.2) sig.success
  rw [← sig.next] at path
  have trace : CheckedTrace permissions signed keyEntry := path
  exact ⟨keyEntry, ⟨trace, pc, mem,
    ⟨top, tls.trans sig.frame.2.1, trace.direction.trans sig.frame.2.2⟩,
    ⟨slot.trans ((keep 12 (by decide)).trans r.vectors.2), flags⟩, held⟩,
    version, status.trans ((keep 14 (by decide)).trans r.outputs.1),
    Eval.preserve trace (src.encoding size).2 (executable (by decide) (by decide +kernel))⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
