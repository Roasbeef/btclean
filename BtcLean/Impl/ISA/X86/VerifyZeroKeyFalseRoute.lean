import BtcLean.Impl.ISA.X86.VerifyZeroKeyFalseTest
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodFalseSaved
import BtcLean.Impl.ISA.X86.VerifyZeroKeyRoute

/-!
  # Reaching the stack destructor after an empty key

  The verifier writes EVAL_FALSE. The P2SH backup is released first
  when that flag is set.

  Checked claims:
  * Both backup choices reach the main destructor at +750.
  * The original status address holds two.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash signature : List UInt8} {origin done t main : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The false top leads to the active stack destructor with
EVAL_FALSE, after releasing exactly the optional backup. -/
theorem ZeroKeyFalseResult.toMain (h : ZeroKeyFalseResult flags hash signature origin done t)
    (size : hash.length = 20) :
    let array := Core.SequencePool.headers 4
    ∃ main, ToMainZeroKey flags.p2sh signature t main ∧ main.pc = coreAMD64VerifyScriptBase + 750 ∧
      ReleaseFrame flags array (array + 24) false main ∧
      Routed t.mem main.mem sp (flagRegisters flags 9) 2 := by
  let array := Core.SequencePool.headers 4
  have env := (h.caller.cleanup h.source size).1
  have status : Status permissions sp (registers 9) :=
    fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  obtain ⟨_, ⟨pc, rs, f, mem, seg⟩, path, dest, same, tls, args, stop, start, _⟩ :=
    h.test size
  dsimp only at dest same tls args stop start
  subst pc mem seg
  have saved := h.caller.saved.2.1
  cases bit : flags.p2sh
  · rw [bit] at saved
    obtain ⟨first, last, cap⟩ := saved
    rw [BitVec.add_assoc] at last cap
    have none : Verify.Backup t.mem sp := ⟨first, last, cap⟩
    obtain ⟨_, main, run, site, thread, leave, route⟩ :=
      routeFalse (f := f) (fs := 0x6000) env.code.1 env.access env.write status
        none args start stop env.code.2.1
    have steps := path.trans run
    exact ⟨main, steps, site, ⟨env.routed steps route status, thread, leave⟩, route⟩
  rw [bit] at saved
  obtain ⟨_, entry, run, site, thread, leave, base, end2, width, route⟩ :=
    routeFalseSavedPair (dst := vector) (f := f) (fs := 0x6000)
      env.code.1 env.access env.write status saved args start stop env.code.2.1
  have steps := path.trans run
  have frame : ReleaseFrame flags array (array + 24) false entry :=
    ⟨env.routed steps route status, thread, leave⟩
  have pair : ZeroKeyStored entry.mem signature :=
    (h.caller.saved.2.2 bit).exterior fun _ _ away => route.preserved _ _
      ⟨away _ _ (held (by decide)), fun _ => away _ _ (held (a := registers 9) (by decide))⟩
  obtain ⟨main, drops, doneAt, kept, frameRead⟩ := frame.releaseZeroKey site base end2 width pair
  obtain ⟨before, fixed, cap, writes⟩ := route
  exact ⟨main, ⟨entry, steps, site, drops⟩, doneAt, kept, before, fixed, cap,
    fun a k gap => (frameRead _ _ gap).trans (writes _ _ gap)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
