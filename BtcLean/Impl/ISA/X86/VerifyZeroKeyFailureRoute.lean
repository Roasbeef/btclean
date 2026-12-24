import BtcLean.Impl.ISA.X86.VerifySavedPairReleasePair
import BtcLean.Impl.ISA.X86.VerifySavedPairReturn
import BtcLean.Impl.ISA.X86.VerifySavedPairFailureRoute
import BtcLean.Impl.ISA.X86.VerifyZeroKeyRoute
import BtcLean.Impl.ISA.X86.VerifyZeroKeyCleanup

/-!
  # Leaving a failed interpreter with an empty key on the stack

  The error may leave both operands live. A P2SH backup is released
  before the verifier reaches the main stack.

  Checked claims:
  * Both backup choices reach the main destructor at +750.
  * The published status is unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp resume resume_abi)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array : Word} {s t u : State}

variable {hash signature : List UInt8}
  {bound limit code : Word}

open BtcLean.Impl.Btcd.RiscV (storeLE)

/-- The original false return reaches the main destructor at +750. If P2SH
is set it releases the saved stack first. The main bounds and the published
error survive either path. -/
theorem ZeroKeyOriginal.failedToMain [Core.CallerMemory (BitVec 64)]
    (h : ZeroKeyOriginal flags signature s u.mem)
    (source : Source hash u.mem) (size : hash.length = 20)
    (link : u.pc = coreAMD64VerifyScriptBase + 523) (tls : u.fsBase = 0x6000)
    (restore : GetOp.Restored s.regs u.regs) (no : u.regs 0 = 0)
    (header : Core.Output.Header u.mem (sp + 1984#64) array bound limit)
    (written : readLE u.mem (registers 9) 4 = code) :
    ∃ main, ToMainZeroKey flags.p2sh signature u main ∧ main.pc = coreAMD64VerifyScriptBase + 750 ∧
      ReleaseFrame flags array bound false main ∧
      Routed u.mem main.mem sp (flagRegisters flags 9) code := by
  have reported := reportWritten written
  obtain ⟨env, tail, exec⟩ := h.cleanup source size
  have invocation := h.caller.1
  rw [show sp + 1984#64 = s.regs 7 from invocation.2.2.2.2.2.1.symm] at header
  have status : Status permissions sp (registers 9) :=
    fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  have saved := h.saved.2.1
  cases bit : flags.p2sh
  · rw [bit] at saved
    obtain ⟨_, main, path, site, thread, leave, route⟩ :=
      routeFailure invocation link tls restore no header reported
        env.code.1 env.code.2.1 tail exec env.access env.write saved
    exact ⟨main, path, site, ⟨env.routed path route status, thread, leave⟩, route⟩
  rw [bit] at saved
  obtain ⟨_, start, path, pc, tls, leave, base, stop, width, route⟩ :=
    routeSavedPairFailure (dst := vector) invocation link tls restore no header reported
      env.code.1 env.code.2.1 tail exec env.access env.write saved
  have frame : ReleaseFrame flags array bound false start :=
    ⟨env.routed path route status, tls, leave⟩
  have heldPair : ZeroKeyStored start.mem signature :=
    (h.saved.2.2 bit).exterior fun _ _ away => route.preserved _ _
      ⟨away _ _ (held (by decide)), fun _ => away _ _ (held (a := registers 9) (by decide))⟩
  obtain ⟨main, drops, site, ready, keep⟩ := frame.releaseZeroKey pc base stop width heldPair
  obtain ⟨before, fixed, cap, writes⟩ := route
  exact ⟨main, ⟨start, path, pc, drops⟩, site, ready, before, fixed, cap,
    fun a k gap => (keep _ _ gap).trans (writes _ _ gap)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
