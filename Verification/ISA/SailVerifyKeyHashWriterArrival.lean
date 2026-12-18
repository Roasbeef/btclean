import SailVerifyKeyHashWriterPublic

/-!
  # One returned regular checker

  Checked claims:
  * The measured input, paired signing preimage and x10
    readback belong to the same original signing call.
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

open Core.Legacy (caller)
open BtcLean.Secp256k1
open Core.SecpParse (Pair32 Faithful)

variable {hash signature bytes left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool}
  {ptr address array : Word} {s t u v w x p n o z entry : State}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {token key : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {size : hash.length = 20} {after : Continuation}

/-- One path runs from the selected transaction through the two
measured hash states to the returned checker. -/
def Arrival (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) (ok : Bool) (ptr address array : Word)
    (s t w entry atHash x : State) : Prop :=
  let supplied := caller tx i coin
  ∃ fresh, ∃ h out last : State,
    @Observed supplied input.scriptSig.code.val hash token.data key.data
      ptr address array fresh h out last ∧
    @AtHandler supplied hash token.data key.data ptr address array last s ∧
    Origin tx i coin hash token.data key.data method ok ptr address array s t w entry ∧
    atHash.pc = coreRV64SignatureHashBase + 740 ∧
    Modes.Sending entry tx.body i method (Modes.message tx.body i hash token.data method)
      atHash ∧ Paired entry atHash ∧ Loaded permissions Images atHash.mem ∧
    MessagePost entry x (Script.Sighash.digest (Modes.message tx.body i hash token.data method)) ∧
      Returned atHash x ∧ Result tx i hash token.data method ok entry x

/-- A paired continuation admits a full caller and a consistent
sequence of service replies through the actual digest return. -/
theorem ThroughHash.arrival
    (run : ThroughHash tx i coin input hash token key method size ok after) :
    ∃ ptr address array s t w entry atHash x,
      Arrival tx i input coin hash token key method ok ptr address array s t w entry atHash x ∧
      after ptr address array s t w entry x := by
  let supplied := caller tx i coin
  obtain ⟨ptr, address, array, fresh, h, out, last, s, t, w, entry, atHash, x,
    seen, active, origin, pc, stream, pre, images, digestAt, ret, actual, more⟩ := run.witness
  exact ⟨ptr, address, array, s, t, w, entry, atHash, x, ⟨fresh, h, out, last, seen, active,
    origin, pc, stream, pre, images, digestAt, ret, actual⟩, more⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.ThroughHash.arrival

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
