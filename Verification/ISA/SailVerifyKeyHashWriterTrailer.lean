import SailVerifyKeyHashWriterOutputs

/-!
  # Pairing the lock time and complete method

  Checked claims:
  * Each lock time response leads to a four-byte hash-type
    write whose full receiver is the independent signing
    preimage at +740.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open VerifySplitFixture.KeyHash.LegacyWriter
open VerifySplitFixture.KeyHash.LegacyWriter.Modes
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.Legacy (outputCount)
open Core.Legacy (inputCount caller)
open BtcLean.Serialize


variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool} {ptr address array : Word}
  {next : State → State → Prop}
variable {coins : List Coin} {b : BtcLean.Block}
open Script.Sighash (isSingle)
variable {after : Continuation}

/-- The last two client writes append the original lock time
and the selected method, including its high bit. -/
def Trailer (tx : Tx) (i : Nat) (hash signature : List UInt8) (method : UInt8)
    (size : hash.length = 20) (entry s : State) (next : State → Prop) : Prop :=
  let bytes := Modes.outputs tx.body i (outputCount tx.body i method.toUInt32)
    method hash signature size
  WriteThrough bytes (Codec.encode tx.body.lockTime) (coreRV64SignatureHashBase + 726)
    s fun back =>
      WriteThrough (bytes ++ Codec.encode tx.body.lockTime) (Codec.encode method.toUInt32)
        (coreRV64SignatureHashBase + 740) back fun out =>
          out.pc = coreRV64SignatureHashBase + 740 ∧
          Modes.Sending entry tx.body i method (Modes.message tx.body i hash signature method) out ∧
            next out

/-- All admitted pairs of final writes give a paired path and
the original linked images at the start of finalization. -/
theorem Trailer.paired (images : Loaded permissions Images s.mem)
    (run : Trailer tx i hash signature method size entry s P)
    (step : ∀ t, Paired s t → Loaded permissions Images t.mem → P t → Q t) :
    Trailer tx i hash signature method size entry s Q := by
  apply write run
  intro back sent tag
  apply write tag
  rintro out last ⟨pc, data, more⟩
  obtain ⟨kept, both⟩ := Path.paired images (sent.trans last)
  exact ⟨pc, data, step out (both (by rw [pc]; decide)) kept more⟩

/-- Admissible replies witness the full signing preimage. -/
theorem Trailer.witness (run : Trailer tx i hash signature method size entry s P) :
    ∃ out : State, out.pc = coreRV64SignatureHashBase + 740 ∧
      Modes.Sending entry tx.body i method (Modes.message tx.body i hash signature method) out ∧
      P out := by
  obtain ⟨_, _, _, _, _, tag⟩ := WriteThrough.witness run
  obtain ⟨_, out, _, _, _, post⟩ := WriteThrough.witness tag
  exact ⟨out, post⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.Trailer.paired
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.Trailer.witness

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
