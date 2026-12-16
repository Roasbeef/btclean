import BtcLean.Impl.ISA.X86.VerifyUnlockFindPublished

/-!
  # The matched caller after FindAndDelete returns

  The signature and key come from the same unlocking transaction
  input and the commitment from the supplied coin. The signature
  includes its hash-type byte. Its equality with the 20-byte
  commitment remains a genuine case split.

  Checked claims:
  * Both deletion outcomes return to EvalChecksig at +552.
  * The concrete reader and copy path returns the independent result.
  * A witness exists for the preceding service choices.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For the matched two-push key-hash spend, every admitted previous
response continues through the real deletion RET. The updated inline
script and deletion count agree with the independent Script functions. -/
theorem reachFindReturn {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ data last s t done out,
        AtFindReturn hash signature.data key.data ptr address array data target u
          last s t done out) := by
  apply (reachFindScan seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨data, last, s, t, scan⟩
  exact ⟨data, last, s, t, scan.finish size (seq.bounds signature (by simp)).2⟩

/-- The same input pair admits a concrete response witness through
the checked RET with the actual commitment and signature. -/
theorem existsFindReturn {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u data last s t done out,
      AtFindReturn hash signature.data key.data ptr address array data target u
        last s t done out := by
  obtain ⟨array, ptr, address, _, target, u, path⟩ := (reachFindReturn seq pk size same).witness
  exact ⟨array, ptr, address, target, u, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
