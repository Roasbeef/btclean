import BtcLean.Impl.ISA.X86.VerifyZeroKeyEncodingOutcome

/-!
  # Every matching empty key reaches its encoding verdict

  The route starts at the installed VerifyScript entry and
  includes the comparison that accepted the empty key.

  Checked claims:
  * Each admitted comparison path reaches the selected endpoint.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.CheckSig

set_option maxRecDepth 65536

variable {hash signature : List UInt8} {array : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

variable {input : TxIn} {coin : Coin} {left token : Script.Token}

open BtcLean.Secp256k1

/-- The encoding verdict keeps the original comparison, reached
request and selected machine endpoint on a single execution. -/
def ZeroKeyEncodingRoute [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature : List UInt8) (s target u result : State) : Prop :=
  ∃ first, ZeroKeyEncodingRequest flags hash signature s target u first ∧
    ZeroKeyEncodingOutcome flags hash signature s first result

/-- All admitted matching comparisons reach the outcome selected
by the original consensus flags and measured signature bytes. -/
theorem reachZeroKeyEncoding (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val token op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 [] = hash) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ZeroKeyThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash token.data fun s target u =>
        ∃ result, ZeroKeyEncodingRoute flags hash token.data s target u result := by
  intro supplied
  apply (reachZeroKeyPush m empty flags seq pk size same).extend
  intro s call result target invoked out u _ _ _ reached
  obtain ⟨buffer, last, pushed⟩ := reached
  obtain ⟨_, _, _, _, _, limit, _⟩ := seq
  obtain ⟨first, request⟩ := pushed.encoding size limit
  obtain ⟨endAt, path⟩ := request.resolve size
  exact ⟨endAt, first, request, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
