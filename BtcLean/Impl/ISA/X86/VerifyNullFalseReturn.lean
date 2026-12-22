import BtcLean.Impl.ISA.X86.VerifyNullFalseRoute
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerNull

/-!
  # The public x86-64 rejection after OP_0 with a matching key

  The sole result owns no payload. The active destructor releases
  the four-slot array and returns false after the optional backup
  has been released. The caller receives EVAL_FALSE.

  Checked claims:
  * The linked verifier releases the active array with no payload request.
  * The checked RET restores the original registers and reports status two.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8} {origin done t main : State}
  [supplied : Core.CallerMemory (BitVec 64)]

open BtcLean.Impl.ISA.RV64 (Span)

/-- The optional saved-stack releases precede the full active
array release and the checked verifier RET. -/
def NullFalseReturn (flags : Script.Flags) (key : List UInt8) (t final : State) : Prop :=
  ∃ main back, ToMainNull flags.p2sh key t main ∧
    main.pc = coreAMD64VerifyScriptBase + 750 ∧
    StackDeleted permissions live respond coreAMD64VerifyScriptBase sp
      (Core.SequencePool.headers 4) 4 [] main back ∧ Returns permissions back (· = final)

/-- A matching key and an empty signature lead through the checked
verifier RET to status two, false in RAX and the original caller frame. -/
theorem NullFalseResult.finish (h : NullFalseResult flags hash key origin done t)
    (size : hash.length = 20) :
    ∃ final, NullFalseReturn flags key t final ∧
      Decided (flagRegisters flags) live t.mem sp 0x6000 0x5000 2 false final := by
  let array := Core.SequencePool.headers 4
  obtain ⟨main, path, site, frame, route⟩ := h.toMain size
  change Routed t.mem main.mem sp (registers 9) 2 at route
  have status : Status permissions sp (registers 9) :=
    fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  have env := frame.env
  rw [← frame.tls] at env
  have cap : readLE main.mem (sp + 2000#64) 8 = array + 96#64 := by
    have limit := h.head.2.2
    rw [BitVec.add_assoc] at limit
    obtain ⟨_, _, unchanged, spill⟩ := route
    have gap : DisjointRead sp 1968 (sp + 2000#64) 8 :=
      separate (by decide) (by decide) (by decide)
    rw [spill _ _ gap, report_read status _ _ _ _ (by decide), unchanged]
    exact limit
  have empty : readLE main.mem array 8 = 0 := by
    have kept (a : Word) (k : Nat) (span : Span live a k) : DisjointRead a k array 8 := by
      simpa using (h.slots.apart span).flip.field 0 8 (by decide)
    have gap : Outside sp (registers 9) array 8 :=
      ⟨kept _ _ (held (by decide)), fun _ => kept _ _ (held (by decide))⟩
    exact (route.preserved _ _ gap).trans h.item.1
  obtain ⟨back, deleted, before, final, trace, dec, step, link, tls, restored, result, same⟩ :=
    finishOnlyNull (s := main)
      ⟨env.code, env.release, env.access, env.write, env.frame, env.aligned, env.stack,
        env.link, env.saved, env.key⟩ site frame.bounds empty cap h.slots
  refine ⟨final, ⟨main, back, path, site, deleted, before, final, trace, dec, step, rfl⟩,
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
