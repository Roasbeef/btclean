import SailVerifyKeyHashParserMove

/-!
  # The actual DER move or wide-field bypass

  Checked claims:
  * The checked 32-byte bound decides whether to transfer
    the field or take the marker path. Both routes retain
    the installed images.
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

/-- Only a fitting significant suffix enters the copy stub. -/
def Route (upper : Bool) (ptr : Word) (len : Nat) (s t : State) : Prop :=
  if len ≤ 32 then
    ∃ z u, PairedPath s z ∧ z.pc = coreRV64MemcpyPLTBase ∧
      Moved upper ptr len z u ∧ PairedPath u t
  else PairedPath s t

/-- The prescribed path through either half of the compact slot
keeps the original bytes and a paired path to the next test. -/
theorem route (images : Loaded permissions Images s.mem)
    (run : Strict.Route upper ptr len s t) (even : t.pc.toNat % 2 = 0) :
    Route upper ptr len s t ∧ Loaded permissions Images t.mem := by
  unfold Strict.Route at run
  unfold Route
  split at run <;> rename_i fits
  · rw [ite_eq_left fits]
    obtain ⟨z, back, setup, pc, call, last⟩ := run
    obtain ⟨here, start⟩ := CoreSequence.paired images (checked setup)
    obtain ⟨copied, kept⟩ := moved here call
    obtain ⟨after, done⟩ := CoreSequence.paired kept (checked last)
    exact ⟨⟨z, back, start (by rw [pc]; decide), pc, copied, done even⟩, after⟩
  rw [ite_eq_right fits]
  obtain ⟨after, done⟩ := CoreSequence.paired images (checked run)
  exact ⟨done even, after⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.route

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
