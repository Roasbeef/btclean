import SailVerifyKeyHashWriterPublicWitness
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxVerified

/-!
  # Pairing a measured variable-width DER copy

  Checked claims:
  * Positive and zero-length copies reach the same measured
    stub, preserve every loaded image and use the actual
    byte move with the original permissions.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open BtcLean.Secp256k1
open Tokenizer (word)

set_option maxRecDepth 65536

open VerifySequencePool (move)
open Core.SecpParse (LaxFields Faithful compactField keptDigits)

variable {s t u v w a b c d e f g j k l n o out : State}
  {left right signature key hash : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool} {pad skip : Nat}
  {upper : Bool} {ptr : Word} {len : Nat}

/-- Both copies use their actual significant width, source
address and return link. The original transfer relation imposes
the access checks even for the resolved zero-length call. -/
def Moved (upper : Bool) (ptr : Word) (len : Nat) (s t : State) : Prop :=
  Strict.Transfer upper ptr len s t ∧
  ∃ call, PairedPath s call ∧ call.pc = 0x5700 ∧ Short.Args upper ptr len call.regs ∧
    call.mem = s.mem ∧ t = move call ∧ ∀ u, respond call = some u → u = t

/-- Every original stub instruction retires in both models,
and no byte touched by the response overlaps a code image. -/
theorem moved (images : Loaded permissions Images s.mem)
    (copy : Strict.Transfer upper ptr len s t) :
    Moved upper ptr len s t ∧ Loaded permissions Images t.mem := by
  refine ⟨⟨copy, ?_⟩, ?_⟩
  · cases copy with
    | positive copied =>
      obtain ⟨call, path, pc, args⟩ := copied.path
      exact ⟨call, (CoreSequence.paired images (checked path)).2 (by rw [pc]; decide), pc, args⟩
    | empty zero path _ _ _ _ =>
      subst len
      obtain ⟨call, trace, pc, args⟩ := path
      exact ⟨call, (CoreSequence.paired images (checked trace)).2 (by rw [pc]; decide), pc, args⟩
  cases copy with
  | positive copied =>
    exact codeKept images fun p text =>
      copied.copied.1 p 1 (codeGap copied.safe.2.2.1 text)
  | empty _ _ _ _ _ same =>
    rw [same]
    exact images

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.moved

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
