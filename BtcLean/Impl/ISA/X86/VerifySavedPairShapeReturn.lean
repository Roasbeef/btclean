import BtcLean.Impl.ISA.X86.VerifySavedPairShapeRoute
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerNull

/-!
  # Public rejection on the key shape branch

  The false item has no payload. The four-slot block still requires
  its own deallocation before the caller can observe the status.

  Checked claims:
  * The verifier returns RAX zero and status two with its original frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open VerifyWitness (sp)

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u t out : State} [supplied : Core.CallerMemory (BitVec 64)]

/-- The failed shape test returns the original frame with status two
after dropping both the optional backup and the main allocation. -/
def ShapeReturn (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address array : Word) (origin target u out : State) : Prop :=
  ∃ t main back,
    FalseResult flags hash signature key ptr address array origin target u t ∧
    VerifiedRoute flags signature key array t main 2 false ∧
    StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array 4 [] main back ∧
    Returns permissions back (· = out) ∧
    Decided (flagRegisters flags) live t.mem sp 0x6000 0x5000 2 false out

/-- The returned caller observes false in RAX and the evaluation failure in memory. -/
theorem ShapeReturn.result
    (h : ShapeReturn flags hash signature key ptr address array origin target u out) :
    out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) out.regs ∧
      out.regs 0 = 0 ∧ (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = 2 := by
  obtain ⟨_, _, _, _, _, _, _, pc, tls, regs, value, status, _⟩ := h
  exact ⟨pc, tls, regs, value, status (by change registers 9 ≠ 0; decide)⟩

/-- Returning from the key shape failure takes the checked public RET
after releasing the empty result and writing status two. -/
theorem FalseResult.finish
    (h : FalseResult flags hash signature key ptr address array origin target u t)
    (size : hash.length = 20) :
    ∃ out, ShapeReturn flags hash signature key ptr address array origin target u out := by
  obtain ⟨main, path⟩ := h.route size
  have site := path.2.1
  have frame := path.2.2.1
  have route := path.2.2.2
  change Routed t.mem main.mem sp (registers 9) 2 at route
  have env := frame.env
  rw [← frame.tls] at env
  have item := h.item
  have cap : readLE main.mem (sp + 2000#64) 8 = array + 96#64 := by
    have limit := h.head.2.2
    rw [BitVec.add_assoc] at limit
    obtain ⟨_, _, unchanged, spill⟩ := route
    have gap : DisjointRead sp 1968 (sp + 2000#64) 8 :=
      separate (by decide) (by decide) (by decide)
    rw [spill _ _ gap, report_read statusSlot _ _ _ _ (by decide), unchanged]
    exact limit
  have empty : readLE main.mem array 8 = 0 := by
    have kept (a : Word) (k : Nat) (span : Span live a k) : DisjointRead a k array 8 := by
      simpa using (h.slots.apart span).flip.field 0 8 (by decide)
    have gap : Outside sp (registers 9) array 8 :=
      ⟨kept _ _ (held (by decide)), fun _ => kept _ _ (held (by decide))⟩
    exact (route.preserved _ _ gap).trans item.1
  obtain ⟨back, deleted, before, out, trace, dec, step, link, tls, restored, result, same⟩ :=
    finishOnlyNull (s := main)
      ⟨env.code, env.release, env.access, env.write, env.frame, env.aligned, env.stack,
        env.link, env.saved, env.key⟩ site frame.bounds empty cap h.slots
  refine ⟨out, t, main, back, h, path, deleted, ⟨before, out, trace, dec, step, rfl⟩,
    link, tls.trans frame.tls, restored, result, ?_, ?_⟩
  · intro nz
    rw [show flagRegisters flags 9 = registers 9 from rfl,
      same _ _ (held (a := registers 9) (by decide))
      ((statusSlot nz).2.flip.storeField 1864 104 (by decide))]
    exact path.2.2.2.status statusSlot nz
  intro a k area outside
  exact (same a k area (outside.1.storeField 1864 104 (by decide))).trans
    (path.2.2.2.preserved a k outside)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
