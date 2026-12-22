import BtcLean.Impl.ISA.X86.VerifySavedPairRoute

/-!
  # The public return after a mismatching hash

  The active vector has two nonempty payloads followed by the
  empty result. The null third pointer needs no delete. The
  main destructor uses the full four-slot allocation size.

  Checked claims:
  * Both backup choices reach the original public return at 0x5000.
  * The result is zero, the status is 11 and the guard check succeeds.
  * The verifier restores the original calling registers.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array : Word} {s t u : State}
  {ptr address : Word} {hash signature key : List UInt8}

/-- The conditional saved-stack releases precede both active
payload deletes, the main array release and the public RET. -/
def FailureReturn (flags : Script.Flags) (signature key : List UInt8)
    (array ptr address : Word) (u done : State) : Prop :=
  ∃ main back, ToMain flags.p2sh signature key u main ∧
    main.pc = coreAMD64VerifyScriptBase + 750 ∧
    StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array 4
      [(ptr, signature), (address, key)] main back ∧ Returns permissions back (· = done)

/-- After error 11 the original verifier releases both stacks
as needed, checks its guard and returns zero to its public caller
with status 11 and all saved registers restored. -/
theorem Rejected.finish [Core.CallerMemory (BitVec 64)]
    (h : Rejected flags signature key array ptr address s t u)
    (source : Source hash t.mem) (size : hash.length = 20) :
    ∃ done, FailureReturn flags signature key array ptr address u done ∧
      Decided (flagRegisters flags) live u.mem sp 0x6000 0x5000 11 false done := by
  obtain ⟨main, path, site, frame, route⟩ := h.toMain source size
  have status : Status permissions sp (registers 9) :=
    fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  have limit := h.header.2.2
  rw [BitVec.add_assoc] at limit
  obtain ⟨cap, data, null⟩ := route.beforeNull (array := array) (capacity := 4) status
    (fun _ => held (a := registers 9) (by decide)) (held (by decide)) limit h.pair
    (by decide) h.empty
  have env := frame.env
  rw [← frame.tls] at env
  obtain ⟨back, deleted, before, done, trace, dec, step, link, tls, restored, result, same⟩ :=
    finishPairNull env site frame.bounds cap data (by decide) (held (by decide)) null
      (stackReleases (array := array) (count := 4) [(ptr, signature), (address, key)] main)
  refine ⟨done, ⟨main, back, path, site, deleted, before, done, trace, dec, step, rfl⟩,
    link, tls.trans frame.tls, restored, result, ?_, ?_⟩
  · intro nz
    rw [show flagRegisters flags 9 = registers 9 from rfl,
      same _ _ (held (a := registers 9) (by decide))
      ((status nz).2.flip.storeField 1864 104 (by decide))]
    exact route.status status nz
  intro a k area outside
  exact (same a k area (outside.1.storeField 1864 104 (by decide))).trans
    (route.preserved a k outside)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
