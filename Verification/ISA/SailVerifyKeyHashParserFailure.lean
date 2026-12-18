import SailVerifyKeyHashParserPublicWitness
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxMalformed

/-!
  # Paired early returns from the key and DER parsers

  Checked claims:
  * The failed key path returns after its own response.
    The malformed DER path retains both the key reply
    and the measured compact initializer.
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

open Core.Legacy (caller)
open Core.SequencePool (headers payload)
open BtcLean.Secp256k1
open Core.SecpParse (LaxFields Faithful)
open VerifySplitFixture.KeyHash.LegacyWriter
open Script.Sighash (isSingle)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8} {token key : Script.Token}
  {hash signature bytes left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool} {pad skip : Nat}
  {ptr address array : Word} {s t w x a v p n o z final entry : State}
  {size : hash.length = 20}

/-- Each rejected parse returns from the actually reached call.
Only the DER branch consumes the compact initializer reply. -/
def Failed (encode : Point → Vector UInt8 64) (signature bytes : List UInt8)
    (x v p o : State) : Prop :=
  AtPubParse bytes x v p ∧ PublicRequest bytes p ∧ PairedPath x v ∧ PairedPath v p ∧
    PubFailed x v o ∧ ∃ y, PublicReply encode p y ∧
      (SigReturn y o ∨
        ∃ a b c, AtDer encode signature bytes v p y a ∧ PairedPath y a ∧
          AtCompact a b ∧ PairedPath a b ∧ CompactReply b c ∧ SigReturn c o)

/-- Both early exits pair the exact caller and preserve all images
at the actual zero return without invoking the ECDSA verifier. -/
theorem failure (images : Loaded permissions Images x.mem)
    (run : ParseRejection encode signature bytes x v p o) :
    Failed encode signature bytes x v p o ∧ Loaded permissions Images o.mem := by
  obtain ⟨start, request, zero, y, answer, routes⟩ := run
  obtain ⟨dispatch, prologue, here⟩ := publicKey images start request
  rcases routes with direct | ⟨a, b, c, entry, init, cleared, ret⟩
  · obtain ⟨_, _, _, reply⟩ := id answer
    have after := parserImages here request.1.scratch.2.2 request.1.dest reply
    obtain ⟨back, kept⟩ := ending after .refl direct
    exact ⟨⟨start, request, dispatch, prologue, zero, y, answer, .inl back⟩, kept⟩
  obtain ⟨der, call, after⟩ := initializePair here request entry init cleared
  obtain ⟨back, kept⟩ := ending after .refl ret
  exact ⟨⟨start, request, dispatch, prologue, zero, y, answer,
    .inr ⟨a, b, c, entry, der, init, call, cleared, back⟩⟩, kept⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.failure

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
