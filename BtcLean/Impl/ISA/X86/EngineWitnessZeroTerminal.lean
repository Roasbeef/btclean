import BtcLean.Impl.ISA.X86.EngineWitnessZeroOrigin
import BtcLean.Impl.ISA.X86.EngineWitnessFlagParseErrorObserved
import BtcLean.Impl.ISA.X86.EngineWitnessPushRejected

/-!
  # The x86-64 empty-signature rejection

  The handler bypasses the signature parser. Its false stack result
  reuses the checked terminal conversion and Execute epilogue.

  Checked claims:
  * An empty signature and matching key return ErrEvalFalse to Execute's caller.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window prior)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {op : UInt8} {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w y b d : State} {flags : Script.Flags}
  {q r : State} {sig hash : List UInt8}

/-- Both successful pops, the direct key check, the false result
and the actual Execute return belong to the same CHECKSIG invocation. -/
def ZeroExecute (m : Memory) (flags : Script.Flags) (i : Nat) (sig hash : List UInt8)
    (op : UInt8) (key : Script.Token) (a out : State) (verdict : Bool) : Prop :=
  ∃ u t e f last, CheckSigPopped m sig ⟨op, []⟩ key a u ∧
    ZeroEncodingCall sig op key a u t ∧ EncodingReturned permissions (checkFrame + 240) t e ∧
    SigStep m i sig hash a e f last
      (registers flags i (Script.payToPubKeyHashScript hash)) (btcdFlagArgument flags) ∧
    ParseErrorObserved m last out verdict

/-- After a matching public-key hash, an empty signature fails with ErrEvalFalse
at the original Execute caller without consulting a signature parser. -/
theorem ReachedCheckSig.zeroExecute
    (check : ReachedCheckSig m sig hash ⟨op, []⟩ key s z left right a)
    (seen : ConstructorView m a.mem flags i)
    (start : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (seq : KeyHashPushes sig [⟨op, []⟩, key])
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) :
    ∃ out, ZeroExecute m flags i sig hash op key a out false ∧
      out.pc = 0x5000 ∧ (out.regs 0 == 0) = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨src, _⟩ := installedInputsForPushes seq size ok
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
    step.rejectForPushes (btcdFlagArgument_clean flags).2 ok seq size
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, verdict⟩ := id final
  exact ⟨out, ⟨u, t, e, f, last, pops, entry, back, step,
    before, path, decode, ret, final, verdict⟩, final.1, verdict⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
