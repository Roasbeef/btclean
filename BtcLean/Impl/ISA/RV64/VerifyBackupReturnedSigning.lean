import BtcLean.Impl.ISA.RV64.VerifyBackupCompletedItem
import BtcLean.Impl.ISA.RV64.VerifyBackupWriterDigestTrace
import BtcLean.Impl.ISA.RV64.VerifyBackupRegularResult
import BtcLean.Impl.ISA.RV64.VerifyBackupSingleResult

/-!
  # The actual RV64 signing and verifier returns

  Checked claims:
  * The observed verdict and status come from the original public return.
  * The caller's link and all callee-saved registers are restored.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open KeyHash (deleteFrame)
open Core.Legacy (image)
open BtcLean.Secp256k1

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {block : BtcLean.Block}

open Core.SecpParse (Faithful LaxFields)
open KeyHash (AtEncoding CheckerRelease HelperReturned AtResult HashPost CheckerResumed)
open KeyHash.Lax
variable {x y p entry final : State} {ok empty : Bool} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64}
  {pad skip : Nat}

open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
variable {yes : Bool} {raw : State}

/-- The digest returning to the checker came either from the checked
SINGLE shortcut or the measured version-to-finalization trace. -/
def SigningReturn (tx : Tx) (i : Nat) (hash left : List UInt8) (method : UInt8)
    (q x : State) : Prop :=
  let digest := Script.Sighash.legacy (Spend.keyHashCode hash left) tx i method.toUInt32
  if Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
    KeyHash.SinglePath tx.body i method q x ∧ HashPost q x digest
  else
    ∃ last, WriterTrace q last ∧ Returns permissions last (· = x) ∧
      KeyHash.LegacyWriter.MessagePost q x digest

/-- The actual RV64 execution starts in the selected input image and
ends after the last verifier return. The same digest, replies and
Boolean pass through the calling frames. -/
def ReturnedSigning (encode : Point → Vector UInt8 64) (compact : Nat → Nat → Vector UInt8 64)
    (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Script.Token) (ok yes : Bool) (result : State) : Prop :=
  let raw := image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := registers flags
  Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
  ∃ ptr address array fresh s t value w z first site v method q x y final,
    HashEntry flags sig hash signature key ptr address array fresh s t ∧
    ReachedEncoding flags sig hash signature key ptr address array fresh
      s t value w z first site v ∧
    MethodHash flags tx i coin hash signature.data key.data ptr address array
      first site v method q ∧
    SigningReturn tx i hash signature.data method q x ∧
    CheckerResumed hash signature.data key.data ptr address array first.regs v.regs
      (Script.Sighash.legacy (Spend.keyHashCode hash signature.data) tx i method.toUInt32) x ∧
    ReplyHistory encode compact signature.data key.data x y ok ∧
    MethodResult flags hash signature.data key.data ptr address array s first v y empty ok final ∧
    CompletedItem flags hash signature.data key.data ptr address s final empty ok yes result

/-- The final registers and error word carry the checked public result. -/
theorem ReturnedSigning.observe (run : ReturnedSigning encode compact flags tx i input coin
    hash signature key ok yes result) :
    result.pc = registers flags 1 ∧ GetOp.Restored (registers flags) result.regs ∧
    result.regs 10 = (if yes then 1 else 0) ∧
    (readLE result.mem 0x4000 4).truncate 32 = (pushStatus ok yes).truncate 32 := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, done⟩ := run
  exact done.observe

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
