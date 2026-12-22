import BtcLean.Impl.ISA.X86.VerifySavedPairShapeTruth
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodFalseSaved

/-!
  # Releasing the saved pair on the key shape branch

  A failed shape test bypasses signature hashing. Both
  stack cursors and the conditional P2SH allocation still belong to
  the original caller.

  Checked claims:
  * After a null top the verifier records two and drops any saved pair.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open VerifyWitness (sp)

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u t : State} [supplied : Core.CallerMemory (BitVec 64)]

/-- The public verifier follows its original P2SH bit and reaches
the main destructor with status two and the false result. -/
theorem FalseResult.route
    (h : FalseResult flags hash signature key ptr address array origin target u t)
    (size : hash.length = 20) :
    ∃ main, VerifiedRoute flags signature key array t main 2 false := by
  have env := (h.caller.cleanup h.source size).1
  obtain ⟨_, ⟨pc, rs, f, mem, seg⟩, path, dest, same, tls, args, stop, beginPtr, _⟩ :=
    h.test size
  dsimp only at dest same tls args stop beginPtr
  subst pc mem seg
  have saved := h.caller.saved.2.1
  cases bit : flags.p2sh
  · rw [bit] at saved
    obtain ⟨first, last, cap⟩ := saved
    rw [BitVec.add_assoc] at last cap
    obtain ⟨_, main, run, site, thread, leave, route⟩ :=
      routeFalse (f := f) (fs := 0x6000) env.code.1 env.access env.write statusSlot
        ⟨first, last, cap⟩ args beginPtr stop env.code.2.1
    have full := path.trans run
    refine ⟨main, ?_, site, ⟨env.routed full route statusSlot, thread, leave⟩, route⟩
    rw [ToMain, bit]
    exact full
  rw [bit] at saved
  obtain ⟨_, start, run, pc, tls, leave, base, stop, width, route⟩ :=
    routeFalseSavedPair (dst := vector) (f := f) (fs := 0x6000)
      env.code.1 env.access env.write statusSlot saved args beginPtr stop env.code.2.1
  have path := path.trans run
  have frame : ReleaseFrame flags array (array + 24) false start :=
    ⟨env.routed path route statusSlot, tls, leave⟩
  have heldPair : Stored start.mem signature key :=
    (h.caller.saved.2.2 bit).exterior fun _ _ away => route.preserved _ _
      ⟨away _ _ (held (by decide)), fun _ => away _ _ (held (a := registers 9) (by decide))⟩
  obtain ⟨main, drops, site, ready, keep⟩ := frame.releasePair pc base stop width heldPair
  obtain ⟨before, fixed, cap, writes⟩ := route
  refine ⟨main, ?_, site, ready, before, fixed, cap,
    fun a k gap => (keep _ _ gap).trans (writes _ _ gap)⟩
  rw [ToMain, bit]
  exact ⟨start, path, pc, drops⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
