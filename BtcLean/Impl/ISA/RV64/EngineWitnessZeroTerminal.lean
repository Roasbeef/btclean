import BtcLean.Impl.ISA.RV64.EngineWitnessZeroOrigin
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagParseErrorObserved

/-!
  # The RV64 empty-signature rejection

  The handler bypasses the signature parser. Its false stack result
  reuses the checked terminal conversion and Execute epilogue.

  Checked claims:
  * An empty signature and matching key return ErrEvalFalse to Execute's caller.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {op : UInt8} {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w y b d : State} {flags : Script.Flags}
  {q r : State} {sig hash : List UInt8}

/-- Both successful pops, the direct key check, the false result
and the actual Execute return belong to the same CHECKSIG invocation. -/
def ZeroExecute (m : Memory) (flags : Script.Flags) (i : Nat) (sig hash : List UInt8)
    (op : UInt8) (key : Script.Token) (a out : State) (verdict : Bool) : Prop :=
  ∃ u t e f last, CheckSigPopped sig ⟨op, []⟩ key a u ∧
    ZeroEncodingCall sig op key u t ∧ EmptyEncodingBack t e ∧
    SigStep m i sig hash a e f last
      (registers flags i (Script.payToPubKeyHashScript hash)) (btcdFlagArgument flags) ∧
    ParseErrorObserved m last out verdict

/-- After a matching public-key hash, an empty signature fails with ErrEvalFalse
at the original Execute caller without consulting a signature parser. -/
theorem ReachedCheckSig.zeroExecute
    (check : ReachedCheckSig m flags i sig hash ⟨op, []⟩ key s z left right a)
    (seen : ConstructorView m a.mem flags i)
    (image : Segment.Installed m (SplitFixture.parts i count sig (Script.payToPubKeyHashScript hash)
      verifierSegments))
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) :
    ∃ out, ZeroExecute m flags i sig hash op key a out false ∧
      out.pc = 0x5000 ∧ (out.regs 10 == 0) = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨u, pops, view⟩ := check.popAndView seen
  obtain ⟨t, entry⟩ :=
    pops.callZero check.loaded view.witness view.argument view.taproot
  have text := (verifierCode (verifierText image) 2 rfl).after call.2.1.2.2.kept
  obtain ⟨e, back⟩ := entry.returns pops check.loaded text view.argument
  have orig := entry.origin pops call back view.argument
  have setup := (DigestLayout.setupIn ok).1.after call.2.1.2.2.kept
  obtain ⟨f, stored⟩ := entry.store pops back orig check.loaded setup
  obtain ⟨last, step⟩ := orig.stepStoredWith stored call ok size
  obtain ⟨before, out, path, decode, ret, final⟩ := step.rejectWith ok size
  have verdict := final.2.2.2.2.2.2
  exact ⟨out, ⟨u, t, e, f, last, pops, entry, back, step,
    before, path, decode, ret, final, verdict⟩, final.1, verdict⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
