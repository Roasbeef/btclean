import BtcLean.Impl.ISA.RV64.VerifyBothNullFrame
import BtcLean.Impl.ISA.RV64.VerifyBothNullStart
import BtcLean.Impl.ISA.RV64.VerifyBackupMethodRelease
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyEncoding

/-!
  # The ECDSA method's false return for an empty RV64 key

  A null key fails the first length test. The method returns before it
  copies the key, allocates a signature buffer or hashes the transaction.

  Checked claims:
  * The linked method returns zero from its two header loads.
  * The helper publishes false and the interpreter resumes with the original
    signature, the null key and both callers' saved state.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify (WitnessView)
open Core.SequencePool (headers)
open BtcLean.Script (Flags)
open KeyHash (deleteFrame FullReads HelperReturned VectorFramedResult)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s w z call site v u final : State} {hash left xs : List UInt8}
  {ptr address array : Word} {r : Nat → Word} {flags : Flags} {empty : Bool}

/-- The empty key's two header loads return equal pointers. The method then
restores its caller and returns zero without reading a payload byte. -/
theorem rejectEmptyKey
    (entered : KeyHash.Bip66.EnteredChecker flags hash left [] ptr address array r site v)
    (size : hash.length = 20) :
    Returns permissions v (fun u =>
      u.pc = coreRV64EvalCheckSigBase + 530 ∧ u.regs 10 = 0 ∧
      GetOp.Restored v.regs u.regs ∧
      KeyHash.CheckLive array u.regs (KeyHash.Bip66.argument flags) ∧ u.regs 24 = 1 ∧
      Framed v.mem u.mem deleteFrame 224 ∧
      KeyHash.CodeMemory hash left [] ptr address array r u.mem) := by
  have ready : KeyHash.CheckerReady hash left [] ptr address array r v
      (KeyHash.Bip66.argument flags) :=
    ⟨entered.pc, entered.args, entered.mapped, entered.access, entered.memory⟩
  obtain ⟨link, _, _, arg, _, _, one, live⟩ := ready.args
  have header := ready.memory.keyHeader
  obtain ⟨a, start, pc, regs, mem⟩ :=
    KeyHash.checkerStartEmpty ready.mapped ready.access live.1 (arg.symm ▸ header)
      (ready.memory.image.field size rfl (by decide)) ready.memory.guard
  rw [← ready.pc] at start
  have frame : Framed v.mem a.mem deleteFrame 224 :=
    mem.symm ▸ KeyHash.checkerSpills_frame _ v.regs
  have inputs := ready.memory.after (KeyHash.checkerInside frame) size
  obtain ⟨pre, u, trace, decoded, step, loc, keep, result, same⟩ :=
    KeyHash.returnBadKey (start.mapped ready.mapped ready.access.2) ready.access regs
      (mem.symm ▸ KeyHash.checkerSpills_words _ v.regs) live.1 (by rw [link]; decide)
      inputs.guard
  rw [← pc] at trace
  have s8 : u.regs 24 = v.regs 24 := keep.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨pre, u, start.trans trace, decoded, step, loc.trans link, result, keep,
    live.restored keep, s8.trans one, same.symm ▸ frame, same.symm ▸ inputs⟩

/-- The method's zero return passes through the helper to the handler. The
operands, both callers and the witness view are unchanged. -/
structure ZeroKeyShape (flags : Flags) (hash xs : List UInt8) (s call site v : State)
    (empty : Bool) (final : State) : Prop where
  /-- The encoding test admitted the signature and entered this method. -/
  entered : KeyHash.Bip66.EnteredChecker flags hash xs [] (firstPtr xs) 0 (headers 4)
    call.regs site v
  /-- The method returns zero and the helper publishes that byte. -/
  trace : ∃ u, Returns permissions v (· = u) ∧ u.pc = coreRV64EvalCheckSigBase + 530 ∧
    u.regs 10 = 0 ∧ HelperReturned false call u final
  /-- The handler finds both operands and the false byte. -/
  state : VectorFramedResult hash xs [] (firstPtr xs) 0 (headers 4) false final
    (lockingFrame flags s final)
  /-- Both saved register sets and the optional copy remain valid. -/
  caller : ZeroKeyReturnState flags xs s final.mem
  /-- The witness pointers still select the original input. -/
  view : WitnessView permissions final.mem 0x4900 empty

/-- Any nonempty signature that passes the encoding test leaves false for an
empty key. No digest, parser or curve operation is involved. -/
theorem ZeroKeySigCall.shape (h : ZeroKeySigCall flags hash xs s w z call)
    (reached : KeyHash.AtEncoding hash xs [] (firstPtr xs) 0 (headers 4) z call site
      (lockingFrame flags s w))
    (entered : KeyHash.Bip66.EnteredChecker flags hash xs [] (firstPtr xs) 0 (headers 4)
      call.regs site v)
    (size : hash.length = 20) (bound : xs.length ≤ 520)
    (view : WitnessView permissions call.mem 0x4900 empty) :
    ∃ final, ZeroKeyShape flags hash xs s call site v empty final := by
  obtain ⟨pre, u, path, decoded, step, pc, zero, keep, live, one, frame, inputs⟩ :=
    rejectEmptyKey entered size
  obtain ⟨origin, reads, fixed⟩ := reached.preserved bound
  obtain ⟨_, accepted, _, mem, more⟩ := entered.path
  have before : KeyHash.HelperReads call.mem v.mem :=
    mem.symm ▸ nestedHelper reads accepted.writes
  have full : FullReads call.mem u.mem := by
    have after := nestedHelper before (KeyHash.checkerInside frame)
    exact fun _ _ gap buf => after _ _ (gap.storeField 1056 576 (by decide)) buf
  obtain ⟨final, ret⟩ := KeyHash.finishHelperWith (ctx := lockingFrame flags s w)
    false (noNullFail flags) origin size pc live one zero
    (((fixed.trans accepted.globals).trans more).trans (.of_restored keep)) inputs
  have current := h.saved.onResult bound view full ret
  refine ⟨final, entered, ⟨u, ⟨pre, u, path, decoded, step, rfl⟩, pc, zero, ret⟩,
    ret.resumeVectorAt (dst := lockingFrame flags s final) origin
      (ret.resultReads origin full) rfl rfl ?_ inputs, current.1, current.2⟩
  intro r prior
  exact ⟨prior.1, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
