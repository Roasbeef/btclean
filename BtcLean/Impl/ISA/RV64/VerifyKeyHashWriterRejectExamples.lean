import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterRejectWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllRejected

/-!
  # Two public RV64 parser rejections for method one

  The first spend passes the key parser. The second has a
  parseable signature body. Both calls hash the transaction
  before failing at different points in the verifier.

  Checked claims:
  * Each original input fails the independent Script check.
  * Both executions return zero with status two to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signature key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {hash : List UInt8} {method : UInt8}
  {P Q : State → State → Prop}
  {verdict : Bool}

open Core.Legacy (inputCount inputPrefix)
open BtcLean.Serialize
variable {size : hash.length = 20}
open Core.SequencePool (signatureBuffer headers payload)
variable {ptr address array : Word} {x y z entry : State}

open BtcLean.Secp256k1
open Core.SecpParse (Faithful Pair32)
open VerifySequenceFixture (regs)
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {left right : List UInt8} {p n o final : State}

open Spend.LegacyHashExample

/-- A specific rejection has both an independent verdict and
a public return witness under the given key encoding. -/
def RejectedExample (encode : Point → Vector UInt8 64) (f : Fixture) : Prop :=
  Script.scriptCheck .none (List.replicate 3 f.coin) 2 f.tx = false ∧
    RejectsAll encode f.tx 2 f.input f.coin f.hash f.signature f.key false ∧
    ∃ final, AllRejection encode f.tx 2 f.coin f.hash f.signature.data f.key.data final

/-- Each weighted example with the stated parse failure has an
admissible sequence of replies through the public rejection. -/
theorem rejectedExample (encode : Point → Vector UInt8 64) {f : Fixture}
    (fields : RejectFields f) : RejectedExample encode f := by
  obtain ⟨⟨_, weight, member⟩, length, last, failed⟩ := fields
  obtain ⟨verdict, run⟩ := rejectAll_of_weight (coins := List.replicate 3 f.coin)
    encode weight member length.symm f.selected rfl f.seq f.pk f.size f.same f.good last failed
  rw [verdict] at run
  exact ⟨verdict, run, run.witness f.good⟩

/-- A valid key with an empty signature body and a failed key
with a valid signature body both reach the public false return. -/
theorem rejectedExamples (encode : Point → Vector UInt8 64) :
    RejectedExample encode emptyAll ∧ RejectedExample encode failedKeyAll :=
  ⟨rejectedExample encode emptyAll_fields.2.2, rejectedExample encode failedKeyAll_fields.2.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
