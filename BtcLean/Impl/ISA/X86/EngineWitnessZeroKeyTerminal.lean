import BtcLean.Impl.ISA.X86.EngineWitnessZeroTerminal
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyBranches

/-!
  # The x86-64 return with two empty stack items

  The empty signature goes directly to the false-result path. Both
  script pushes can encode their empty items independently.

  Checked claims:
  * The false stack result on the empty-key path returns ErrEvalFalse.
  * With two empty items, the measured CHECKSIG entry reaches Execute's
    caller with a false verdict and the same selected script.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Spend SpendImages TokenizerImages Tokenizer
open RV64.EngineWitness (Segment live old window prior)
open X86.NewEngine X86.Execute

set_option maxRecDepth 65536

variable {keyOp op : UInt8} {i count : Nat} {signature : Script.Token}
  {m left right : Memory} {s z a e f last : State} {flags : Script.Flags}
  {sig h hash : List UInt8}

namespace KeyHash

/-- A false top item after an empty key returns ErrEvalFalse for the
same selected script. -/
theorem SigStep.rejectZeroKey {bits : Word}
    (state : SigStep m i sig h s e f last
      (sigRegisters i (Script.payToPubKeyHashScript h) bits) bits)
    (clean : ((bits.truncate 32).zeroExtend 64).getLsbD 5 = false)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (unlock : ZeroKeyPush sig signature keyOp) (size : h.length = 20) :
    VerifierRejected m last := by
  obtain ⟨t, via, observed⟩ :=
    state.observeWith clean ok (WithWitness.installedInputsZeroKey unlock size ok).2 size
  obtain ⟨_, ret, _⟩ := state.fixed
  have clear := (objectsClear ret apart).1
  have read : UserSpan permissions.readable (child old) 440 := readable (by decide)
  have write : UserSpan permissions.writable (child old) 440 := writable (by decide) (by decide)
  have checks := terminalImages ok
  have drop := DigestLayout.dropCodeIn ok
  obtain ⟨u, box, result⟩ := observed.box checks drop read write stackClear clear
    ZeroNop.rejectLive (conversion t)
  obtain ⟨before, out, path, decoded, step, final⟩ :=
    result.finish (DigestLayout.executeCodeIn ok) drop checks read (by decide)
  exact ⟨before, out, ⟨t, via, box.append path⟩, decoded, step, final⟩

end KeyHash

namespace WithWitness

open KeyHash

/-- When both stack items are empty and the commitment matches, the
handler returns ErrEvalFalse without consulting the signature parser. -/
theorem ReachedCheckSig.zeroExecuteZeroKey
    (check : ReachedCheckSig m sig hash ⟨op, []⟩ ⟨keyOp, []⟩ s z left right a)
    (seen : ConstructorView m a.mem flags i)
    (start : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (seq : ZeroKeyPush sig ⟨op, []⟩ keyOp)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) :
    ∃ out, ZeroExecute m flags i sig hash op ⟨keyOp, []⟩ a out false ∧
      out.pc = 0x5000 ∧ (out.regs 0 == 0) = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨src, _⟩ := installedInputsZeroKey seq size ok
  obtain ⟨u, pops, view⟩ := check.popAndView seen src
  obtain ⟨t, entry⟩ :=
    pops.callZero check.loaded view.witness view.argument view.taproot
  obtain ⟨e, back⟩ := entry.returns pops check.loaded view.argument
  have orig := entry.origin pops call back view.taproot view.argument
  obtain ⟨_, _, _, _, _, _, active⟩ := call.1
  have setup := (DigestLayout.setupIn ok).after active.kept
  obtain ⟨f, stored⟩ := entry.store pops call back orig check.loaded setup
  have fixed : SigConstructor m (registers flags i (Script.payToPubKeyHashScript hash)) sig a.mem :=
    ⟨s, start, check.fixed, check.reset⟩
  obtain ⟨last, step⟩ := orig.stepStoredWith stored call size fixed ok
  obtain ⟨before, out, path, decode, ret, final⟩ :=
    step.rejectZeroKey (btcdFlagArgument_clean flags).2 ok seq size
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, verdict⟩ := id final
  exact ⟨out, ⟨u, t, e, f, last, pops, entry, back, step,
    before, path, decode, ret, final, verdict⟩, final.1, verdict⟩

end WithWitness

end BtcLean.Impl.ISA.X86.EngineWitness
