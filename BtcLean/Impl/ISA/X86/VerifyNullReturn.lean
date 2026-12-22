import BtcLean.Impl.ISA.X86.VerifyNullMainRoute
import BtcLean.Impl.ISA.X86.VerifyNullRoute

/-!
  # The public return after OP_0 and a mismatching hash

  The active vector holds a key between two empty items.
  The destructor releases the key and the full four-slot array.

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
  {hash key : List UInt8}

/-- The conditional saved-stack releases precede the active
key delete, the main array release and the public RET. -/
def NullFailureReturn (flags : Script.Flags) (key : List UInt8)
    (array : Word) (u done : State) : Prop :=
  ∃ main back, ToMainNull flags.p2sh key u main ∧
    main.pc = coreAMD64VerifyScriptBase + 750 ∧
    StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array 4
      [(keySlot, key)] main back ∧ Returns permissions back (· = done)

/-- After error 11 the original verifier releases both stacks
as needed, checks its guard and returns zero to its public caller
with status 11 and all saved registers restored. -/
theorem NullRejected.finish [Core.CallerMemory (BitVec 64)]
    (h : NullRejected flags key array s t u)
    (source : NullSource hash t.mem) (size : hash.length = 20) :
    ∃ done, NullFailureReturn flags key array u done ∧
      Decided (flagRegisters flags) live u.mem sp 0x6000 0x5000 11 false done := by
  obtain ⟨main, path, site, frame, route⟩ := h.toMain source size
  have status : Status permissions sp (registers 9) :=
    fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  have limit := h.header.2.2
  rw [BitVec.add_assoc] at limit
  obtain ⟨cap, data, null⟩ := route.beforeMiddleNull (array := array) (capacity := 4) status
    (fun _ => held (a := registers 9) (by decide)) (held (by decide)) limit h.pair
    (by decide) h.empty
  have env := frame.env
  rw [← frame.tls] at env
  obtain ⟨back, deleted, before, done, trace, dec, step, link, tls, restored, result, same⟩ :=
    finishMiddleNull env site frame.bounds cap data (by decide) (by decide)
      (held (by decide)) null
      (stackReleases (array := array) (count := 4) [(keySlot, key)] main)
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
