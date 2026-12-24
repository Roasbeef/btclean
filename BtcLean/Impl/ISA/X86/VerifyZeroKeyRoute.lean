import BtcLean.Impl.ISA.X86.VerifyZeroKeyBooleanExit
import BtcLean.Impl.ISA.X86.VerifyZeroKeyCleanup
import BtcLean.Impl.ISA.X86.VerifyZeroKeySavedRelease

/-!
  # Both empty-key backup branches rejoin before the main destructor

  The same flag that selected the saved copy determines whether
  any backup storage needs release. All releases are tied to the
  failed interpreter return from this invocation.

  Checked claims:
  * A clear P2SH bit skips the empty saved vector.
  * A set bit releases the key and saved array in order.
  * Both routes enter +750 with the same main bounds and status.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array : Word} {s t u : State}
  {hash signature : List UInt8}

/-- A set P2SH bit requires the two actual saved-stack deletes
before the main destructor. A clear bit takes only checked steps. -/
def ToMainZeroKey (copy : Bool) (signature : List UInt8) (u main : State) : Prop :=
  if copy then
    ∃ start, CheckedTrace permissions u start ∧
      start.pc = coreAMD64VerifyScriptBase + 645 ∧ SavedZeroKeyReleased signature start main
  else CheckedTrace permissions u main

/-- The original failing interpreter return reaches the main
destructor with the correct status, accounting for each allocation
made by its own P2SH branch. -/
theorem ZeroKeyRejected.toMain [Core.CallerMemory (BitVec 64)]
    (h : ZeroKeyRejected flags signature array s t u)
    (source : Source hash t.mem) (size : hash.length = 20) :
    ∃ main, ToMainZeroKey flags.p2sh signature u main ∧ main.pc = coreAMD64VerifyScriptBase + 750 ∧
      ReleaseFrame flags array (array + 72) false main ∧
      Routed u.mem main.mem sp (flagRegisters flags 9) 11 := by
  have reported := alreadyFailed t.mem
  have original := source.after fun _ _ gap =>
    failedRead t.mem (gap.2.storeField 4096 8 (by decide)) (gap.1.2.2.2 (by decide))
  rw [← h.mem] at reported original
  obtain ⟨env, tail, exec⟩ := h.caller.cleanup original size
  have invocation := h.caller.caller.1
  have header := h.header
  rw [show sp + 1984#64 = s.regs 7 from invocation.2.2.2.2.2.1.symm] at header
  have status : Status permissions sp (registers 9) :=
    fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  have saved := h.caller.saved.2.1
  cases bit : flags.p2sh
  · rw [bit] at saved
    obtain ⟨_, main, path, site, thread, leave, route⟩ :=
      routeFailure invocation h.pc h.tls h.restored h.result header reported
        env.code.1 env.code.2.1 tail exec env.access env.write saved
    exact ⟨main, path, site, ⟨env.routed path route status, thread, leave⟩, route⟩
  rw [bit] at saved
  obtain ⟨_, start, path, pc, tls, leave, base, stop, width, route⟩ :=
    routeSavedPairFailure (dst := vector) invocation h.pc h.tls h.restored h.result header reported
      env.code.1 env.code.2.1 tail exec env.access env.write saved
  have frame : ReleaseFrame flags array (array + 72) false start :=
    ⟨env.routed path route status, tls, leave⟩
  have heldPair : ZeroKeyStored start.mem signature :=
    (h.caller.saved.2.2 bit).exterior fun _ _ away => route.preserved _ _
      ⟨away _ _ (held (by decide)), fun _ => away _ _ (held (a := registers 9) (by decide))⟩
  obtain ⟨main, drops, site, ready, keep⟩ := frame.releaseZeroKey pc base stop width heldPair
  obtain ⟨before, fixed, cap, writes⟩ := route
  exact ⟨main, ⟨start, path, pc, drops⟩, site, ready, before, fixed, cap,
    fun a k gap => (keep _ _ gap).trans (writes _ _ gap)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
