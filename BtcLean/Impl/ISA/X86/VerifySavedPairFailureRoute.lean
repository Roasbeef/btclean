import BtcLean.Impl.ISA.X86.VerifySavedPairReleasePair
import BtcLean.Impl.ISA.X86.VerifySavedPairReturn

/-!
  # Routing any published interpreter failure

  The failed interpreter has already written the error code.
  The same four bytes suffice to justify the failure route and
  the selected status of the main destructor, at any depth.

  Checked claims:
  * A repeated report leaves the status word and memory unchanged.
  * Both P2SH branches preserve the live stack bounds and error.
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

variable {ptr address : Word} {hash signature key : List UInt8}
  {bound limit code : Word}

open BtcLean.Impl.Btcd.RiscV (storeLE)

/-- Reporting a code already loaded from the error field preserves
memory byte for byte. -/
theorem reportWritten {m : Memory} {err : Word} (written : readLE m err 4 = code) :
    report m err code = m := by
  subst code
  unfold report
  split
  · rfl
  funext x
  by_cases small : (x - err).toNat < 4
  · simp only [storeLE, ite_eq_left small]
    have addr : m x = m (err + BitVec.ofNat 64 (x - err).toNat) := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    apply Eq.trans _ addr.symm
    generalize (x - err).toNat = k at small ⊢
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases k <;> interval_cases j <;> simp [readLE]
  simp only [storeLE, ite_eq_right small]

/-- The original false return reaches the main destructor at +750.
If P2SH is set it releases both saved payloads and their array first.
The main bounds and the published error survive either path. -/
theorem Original.failedToMain [Core.CallerMemory (BitVec 64)]
    (h : Original flags signature key s u.mem)
    (source : Source hash u.mem) (size : hash.length = 20)
    (link : u.pc = coreAMD64VerifyScriptBase + 523) (tls : u.fsBase = 0x6000)
    (restore : GetOp.Restored s.regs u.regs) (no : u.regs 0 = 0)
    (header : Core.Output.Header u.mem (sp + 1984#64) array bound limit)
    (written : readLE u.mem (registers 9) 4 = code) :
    ∃ main, ToMain flags.p2sh signature key u main ∧ main.pc = coreAMD64VerifyScriptBase + 750 ∧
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
  have heldPair : Stored start.mem signature key :=
    (h.saved.2.2 bit).exterior fun _ _ away => route.preserved _ _
      ⟨away _ _ (held (by decide)), fun _ => away _ _ (held (a := registers 9) (by decide))⟩
  obtain ⟨main, drops, site, ready, keep⟩ := frame.releasePair pc base stop width heldPair
  obtain ⟨before, fixed, cap, writes⟩ := route
  exact ⟨main, ⟨start, path, pc, drops⟩, site, ready, before, fixed, cap,
    fun a k gap => (keep _ _ gap).trans (writes _ _ gap)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
